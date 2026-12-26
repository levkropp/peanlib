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
  peanis_table% "v n3
s 0
v n0
+ 1 2
v n4
s 4
v n1
* 5 6
s 7
= 3 8
bot
imp 9 10
all 11
imp 12 10
v n2
* 2 8
+ 15 0
= 14 16
imp 17 10
all 18
imp 19 10
imp 20 10
imp 13 21
imp 22 10
s 14
+ 24 2
v n6
= 25 26
imp 27 10
all 28
imp 29 10
s 6
+ 31 2
v n7
* 24 33
s 34
= 32 35
imp 36 10
all 37
imp 38 10
v n8
* 2 35
+ 41 6
= 40 42
imp 43 10
all 44
imp 45 10
imp 46 10
imp 39 47
imp 48 10
* 24 0
s 50
= 32 51
imp 52 10
all 53
imp 54 10
* 2 51
+ 56 6
= 4 57
imp 58 10
all 59
imp 60 10
imp 61 10
imp 55 62
imp 63 10
imp 49 64
imp 30 65
all 66
all 67
imp 68 10
imp 23 69
imp 70 10
imp 71 10
all 72
imp 73 10
imp 74 10
all 75
imp 76 10
all 77
all 78
all 79
all 80
z
s 82
s 83
+ 84 2
= 85 6
imp 86 10
all 87
imp 88 10
* 6 2
= 90 14
imp 91 10
all 92
imp 93 10
= 2 83
imp 95 10
= 2 6
imp 96 97
imp 94 98
all 99
imp 100 10
imp 89 101
imp 102 10
s 26
+ 104 2
= 105 40
imp 106 10
all 107
imp 108 10
+ 5 2
= 110 40
imp 111 10
all 112
imp 113 10
* 40 33
+ 115 26
s 116
+ 117 2
v n5
* 40 119
+ 120 4
= 118 121
imp 122 10
all 123
imp 124 10
= 14 82
imp 125 126
+ 121 2
= 128 116
imp 129 10
all 130
imp 131 10
v n11
* 133 40
+ 134 33
+ 135 0
v n10
* 133 137
v n9
+ 138 139
= 136 140
* 83 6
s 142
= 85 143
imp 144 10
all 145
imp 146 10
* 2 143
+ 148 83
= 14 149
imp 150 10
all 151
imp 152 10
imp 153 10
imp 147 154
imp 155 10
v n16
v n15
* 157 158
v n14
+ 159 160
= 25 161
imp 162 10
all 163
imp 164 10
* 24 6
s 166
+ 167 2
s 24
* 169 0
s 170
= 168 171
imp 172 10
all 173
imp 174 10
* 2 171
+ 176 166
= 4 177
imp 178 10
all 179
imp 180 10
imp 181 10
imp 175 182
imp 183 10
imp 64 184
imp 165 185
all 186
all 187
s 119
+ 189 2
v n13
* 160 191
v n12
+ 192 193
s 194
* 195 6
s 196
= 190 197
imp 198 10
all 199
imp 200 10
* 2 197
+ 202 119
= 14 203
imp 204 10
all 205
imp 206 10
imp 207 10
imp 201 208
imp 209 10
imp 210 10
imp 188 211
imp 212 10
imp 213 10
imp 156 214
imp 215 10
imp 216 10
all 217
imp 218 10
imp 219 10
all 220
imp 221 10
* 157 191
+ 223 193
= 25 224
imp 225 10
all 226
imp 227 10
imp 228 185
all 229
all 230
* 160 133
+ 232 137
s 233
* 234 6
s 235
= 110 236
imp 237 10
all 238
imp 239 10
* 2 236
+ 241 4
= 14 242
imp 243 10
all 244
imp 245 10
imp 246 10
imp 240 247
imp 248 10
imp 249 10
imp 231 250
imp 251 10
imp 252 10
imp 156 253
imp 254 10
imp 255 10
all 256
imp 257 10
imp 258 10
all 259
imp 260 10
= 25 40
imp 262 10
all 263
imp 264 10
imp 265 185
all 266
all 267
* 104 6
s 269
= 3 270
imp 271 10
all 272
imp 273 10
* 2 270
+ 275 0
= 14 276
imp 277 10
all 278
imp 279 10
imp 280 10
imp 274 281
imp 282 10
imp 283 10
imp 268 284
imp 285 10
imp 286 10
imp 156 287
imp 288 10
imp 289 10
all 290
imp 291 10
imp 292 10
all 293
imp 294 10
* 90 26
= 296 14
imp 297 10
imp 295 298
imp 299 10
imp 300 10
imp 261 301
imp 302 10
imp 303 10
imp 222 304
imp 305 10
imp 306 10
imp 141 307
imp 308 10
imp 309 10
all 310
imp 311 10
imp 312 10
all 313
imp 314 10
imp 315 10
all 316
imp 317 10
imp 318 10
all 319
imp 320 10
imp 132 321
imp 322 10
imp 127 323
imp 324 10
= 105 4
imp 326 10
all 327
imp 328 10
= 6 82
imp 329 330
+ 4 2
= 332 26
imp 333 10
all 334
imp 335 10
+ 33 0
= 337 139
= 25 160
imp 339 10
all 340
imp 341 10
imp 342 185
all 343
all 344
s 193
* 346 6
s 347
= 190 348
imp 349 10
all 350
imp 351 10
* 2 348
+ 353 119
= 14 354
imp 355 10
all 356
imp 357 10
imp 358 10
imp 352 359
imp 360 10
imp 361 10
imp 345 362
imp 363 10
imp 364 10
imp 156 365
imp 366 10
imp 367 10
all 368
imp 369 10
imp 370 10
all 371
imp 372 10
= 25 193
imp 374 10
all 375
imp 376 10
imp 377 185
all 378
all 379
s 137
* 381 6
s 382
= 110 383
imp 384 10
all 385
imp 386 10
* 2 383
+ 388 4
= 14 389
imp 390 10
all 391
imp 392 10
imp 393 10
imp 387 394
imp 395 10
imp 396 10
imp 380 397
imp 398 10
imp 399 10
imp 156 400
imp 401 10
imp 402 10
all 403
imp 404 10
imp 405 10
all 406
imp 407 10
* 90 119
= 409 14
imp 410 10
imp 295 411
imp 412 10
imp 413 10
imp 408 414
imp 415 10
imp 416 10
imp 373 417
imp 418 10
imp 419 10
imp 338 420
imp 421 10
imp 422 10
all 423
imp 424 10
imp 425 10
all 426
imp 427 10
imp 428 10
all 429
imp 430 10
imp 431 10
all 432
imp 433 10
imp 336 434
imp 435 10
imp 331 436
imp 437 10
s 33
+ 439 2
= 440 119
imp 441 10
all 442
imp 443 10
= 2 82
imp 444 445
+ 119 2
= 447 33
imp 448 10
all 449
imp 450 10
+ 40 0
= 452 137
= 25 158
imp 454 10
all 455
imp 456 10
imp 457 185
all 458
all 459
s 191
* 461 6
s 462
= 190 463
imp 464 10
all 465
imp 466 10
* 2 463
+ 468 119
= 14 469
imp 470 10
all 471
imp 472 10
imp 473 10
imp 467 474
imp 475 10
imp 476 10
imp 460 477
imp 478 10
imp 479 10
imp 156 480
imp 481 10
imp 482 10
all 483
imp 484 10
imp 485 10
all 486
imp 487 10
= 25 191
imp 489 10
all 490
imp 491 10
imp 492 185
all 493
all 494
s 133
* 496 6
s 497
= 110 498
imp 499 10
all 500
imp 501 10
* 2 498
+ 503 4
= 14 504
imp 505 10
all 506
imp 507 10
imp 508 10
imp 502 509
imp 510 10
imp 511 10
imp 495 512
imp 513 10
imp 514 10
imp 156 515
imp 516 10
imp 517 10
all 518
imp 519 10
imp 520 10
all 521
imp 522 10
* 90 4
= 524 14
imp 525 10
imp 295 526
imp 527 10
imp 528 10
imp 523 529
imp 530 10
imp 531 10
imp 488 532
imp 533 10
imp 534 10
imp 453 535
imp 536 10
imp 537 10
all 538
imp 539 10
imp 540 10
all 541
imp 542 10
imp 543 10
all 544
imp 545 10
imp 546 10
all 547
imp 548 10
imp 451 549
imp 550 10
imp 446 551
imp 552 10
* 139 6
+ 4 554
* 0 14
* 139 2
+ 556 557
= 555 558
imp 559 10
all 560
imp 561 10
imp 562 10
all 563
imp 564 10
imp 553 565
imp 438 566
imp 325 567
imp 114 568
imp 109 569
all 570
all 571
all 572
all 573
all 574
all 575
all 576
imp 103 577
all 578
imp 579 10
imp 81 580
imp 581 10"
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
+ 51 1
= 246 6
imp 247 89
all 248
imp 249 89
all 250
= 246 17
imp 252 89
all 253
imp 254 89
= 246 5
imp 256 89
all 257
imp 258 89
= 246 69
imp 260 89
all 261
imp 262 89
imp 259 263
imp 255 264
all 265
all 266
* 127 1
= 268 17
imp 269 89
all 270
imp 271 89
= 268 69
imp 273 89
all 274
imp 275 89
imp 272 276
all 277
all 278
all 279
imp 188 123
all 281
all 282
= 25 69
imp 284 89
all 285
imp 286 89
imp 259 287
all 288
all 289
= 8 127
imp 291 89
all 292
imp 293 89
= 59 17
imp 295 89
all 296
imp 297 89
imp 294 298
imp 259 299
all 300
imp 136 89
imp 301 302
imp 303 89
imp 304 89
imp 259 305
imp 306 89
imp 307 89
all 308
imp 309 89
all 310
all 311
s 127
= 7 313
imp 314 89
all 315
imp 316 89
* 313 1
+ 318 5
= 319 17
imp 320 89
all 321
imp 322 89
imp 323 89
imp 317 324
imp 325 89
imp 326 89
all 327
imp 328 89
all 329
all 330
* 183 127
s 332
= 7 333
imp 334 89
all 335
imp 336 89
* 333 1
+ 338 5
= 339 142
imp 340 89
all 341
imp 342 89
imp 343 89
imp 337 344
imp 345 89
* 1 333
+ 347 5
= 142 348
imp 349 89
all 350
imp 351 89
imp 352 89
imp 337 353
imp 354 89
imp 346 355
all 356
all 357
all 358
all 359
imp 355 89
all 361
imp 362 89
all 363
all 364
all 365
imp 259 212
all 367
* 5 5
* 5 369
s 370
= 58 371
imp 372 89
all 373
imp 374 89
imp 259 375
all 376
* 127 17
* 378 59
* 163 70
= 379 380
all 381
all 382
all 383
all 384
= 246 142
imp 386 89
all 387
imp 388 89
= 8 142
imp 390 89
all 391
imp 392 89
v n5
= 59 394
imp 395 89
all 396
imp 397 89
imp 393 398
imp 259 399
all 400
= 25 127
imp 402 89
all 403
imp 404 89
= 7 17
imp 406 89
all 407
imp 408 89
* 183 394
s 410
* 411 5
* 313 394
s 413
* 414 1
s 415
= 412 416
imp 417 89
all 418
imp 419 89
imp 420 89
all 421
imp 422 89
imp 409 423
imp 405 424
imp 401 425
imp 389 426
all 427
all 428
all 429
all 430
s 70
* 5 432
+ 433 1
* 17 434
s 435
s 69
* 437 432
= 436 438
all 439
all 440
all 441
= 59 127
imp 443 89
all 444
imp 445 89
imp 219 446
imp 259 447
all 448
= 7 127
imp 450 89
all 451
imp 452 89
* 6 142
s 454
* 455 1
* 313 142
s 457
* 458 17
s 459
= 456 460
imp 461 89
all 462
imp 463 89
imp 453 464
all 465
imp 466 89
all 467
imp 468 89
imp 449 469
imp 255 470
all 471
all 472
s 318
+ 378 5
* 474 475
+ 17 476
* 1 475
+ 478 17
* 479 313
+ 480 5
= 477 481
all 482
all 483
all 484
all 485
= 184 458
imp 487 89
all 488
imp 489 89
* 1 458
+ 491 17
= 394 492
imp 493 89
all 494
imp 495 89
imp 496 89
imp 490 497
imp 498 89
* 458 1
= 500 5
imp 501 89
all 502
imp 503 89
+ 394 5
= 505 492
imp 506 89
all 507
imp 508 89
imp 509 89
imp 490 510
imp 511 89
imp 504 512
imp 499 513
all 514
all 515
all 516
all 517
all 518
= 246 127
imp 520 89
all 521
imp 522 89
= 59 142
imp 524 89
all 525
imp 526 89
imp 294 527
imp 259 528
all 529
= 5 492
imp 531 89
all 532
imp 533 89
imp 534 89
imp 490 535
imp 536 89
= 184 394
imp 538 89
all 539
imp 540 89
v n6
* 183 542
s 543
= 7 544
imp 545 89
all 546
imp 547 89
v n7
* 1 544
+ 550 5
= 549 551
imp 552 89
all 553
imp 554 89
imp 555 89
imp 548 556
imp 557 89
= 127 551
imp 559 89
all 560
imp 561 89
imp 562 89
imp 548 563
imp 564 89
imp 558 565
imp 541 566
all 567
all 568
imp 569 89
imp 537 570
imp 571 89
imp 572 89
all 573
imp 574 89
imp 294 575
imp 530 576
imp 523 577
all 578
all 579
all 580
all 581
imp 355 393
all 583
all 584
all 585
all 586
imp 215 409
all 588
all 589
s 142
+ 591 1
s 394
= 592 593
imp 594 89
all 595
imp 596 89
* 591 5
+ 598 127
= 599 394
* 591 1
+ 601 17
= 602 394
imp 603 219
imp 600 604
imp 597 605
all 606
all 607
all 608
all 609
all 610
all 611
= 184 313
imp 613 89
all 614
imp 615 89
+ 318 17
= 617 142
imp 618 89
all 619
imp 620 89
imp 621 89
imp 616 622
imp 623 89
= 319 142
imp 625 89
all 626
imp 627 89
imp 628 89
imp 317 629
imp 630 89
imp 631 119
imp 624 632
all 633
all 634
all 635
all 636
imp 355 346
all 638
all 639
all 640
all 641
= 7 458
imp 643 89
all 644
imp 645 89
+ 491 5
= 394 647
imp 648 89
all 649
imp 650 89
imp 651 89
imp 646 652
imp 653 89
imp 654 119
imp 499 655
all 656
all 657
all 658
all 659
all 660
= 143 5
imp 662 89
all 663
imp 664 89
* 183 142
s 666
= 7 667
imp 668 89
all 669
imp 670 89
* 1 667
+ 672 5
= 127 673
imp 674 89
all 675
imp 676 89
imp 677 89
imp 671 678
imp 679 89
imp 558 680
imp 541 681
all 682
all 683
imp 684 89
all 685
imp 686 89
imp 665 687
imp 301 688
imp 259 689
all 690
all 691
all 692
all 693
+ 313 1
s 598
= 695 696
imp 697 89
all 698
imp 699 89
* 1 696
+ 701 127
= 17 702
imp 703 89
all 704
imp 705 89
imp 706 89
imp 700 707
imp 708 89
= 184 542
imp 710 89
all 711
imp 712 89
* 183 549
s 714
= 7 715
imp 716 89
all 717
imp 718 89
v n8
* 1 715
+ 721 5
= 720 722
imp 723 89
all 724
imp 725 89
imp 726 89
imp 719 727
imp 728 89
imp 729 355
imp 713 730
all 731
all 732
imp 733 89
imp 709 734
imp 735 89
imp 736 89
all 737
imp 738 89
imp 739 89
all 740
imp 741 89
all 742
all 743
all 744
all 745
= 695 17
imp 747 89
all 748
imp 749 89
imp 750 206
+ 394 127
= 752 542
s 51
+ 754 1
* 51 5
s 756
= 755 757
imp 758 89
all 759
imp 760 89
* 1 757
+ 762 51
= 17 763
imp 764 89
all 765
imp 766 89
imp 767 89
imp 761 768
imp 769 89
v n11
= 184 771
imp 772 89
all 773
imp 774 89
* 183 5
s 776
+ 777 1
s 183
* 779 127
s 780
= 778 781
imp 782 89
all 783
imp 784 89
* 1 781
+ 786 776
= 142 787
imp 788 89
all 789
imp 790 89
imp 791 89
imp 785 792
imp 793 89
imp 355 794
imp 775 795
all 796
all 797
+ 593 1
v n9
s 800
* 801 5
s 802
= 799 803
imp 804 89
all 805
imp 806 89
* 1 803
+ 808 394
= 17 809
imp 810 89
all 811
imp 812 89
imp 813 89
imp 807 814
imp 815 89
imp 816 89
imp 798 817
imp 818 89
imp 819 89
imp 770 820
imp 821 89
imp 822 89
all 823
imp 824 89
imp 825 89
all 826
imp 827 89
v n10
= 184 829
imp 830 89
all 831
imp 832 89
imp 833 795
all 834
all 835
s 720
* 837 5
s 838
= 592 839
imp 840 89
all 841
imp 842 89
* 1 839
+ 844 142
= 17 845
imp 846 89
all 847
imp 848 89
imp 849 89
imp 843 850
imp 851 89
imp 852 89
imp 836 853
imp 854 89
imp 855 89
imp 770 856
imp 857 89
imp 858 89
all 859
imp 860 89
imp 861 89
all 862
imp 863 89
= 184 720
imp 865 89
all 866
imp 867 89
imp 868 795
all 869
all 870
s 542
* 872 5
s 873
= 695 874
imp 875 89
all 876
imp 877 89
* 1 874
+ 879 127
= 17 880
imp 881 89
all 882
imp 883 89
imp 884 89
imp 878 885
imp 886 89
imp 887 89
imp 871 888
imp 889 89
imp 890 89
imp 770 891
imp 892 89
imp 893 89
all 894
imp 895 89
imp 896 89
all 897
imp 898 89
* 59 142
= 900 17
imp 901 89
imp 899 902
imp 903 89
imp 904 89
imp 864 905
imp 906 89
imp 907 89
imp 828 908
imp 909 89
imp 910 89
imp 753 911
imp 912 89
imp 913 89
all 914
imp 915 89
imp 916 89
all 917
imp 918 89
imp 919 89
all 920
imp 921 89
imp 922 89
all 923
imp 924 89
imp 405 925
imp 926 89
imp 751 927
imp 928 89
imp 929 206
imp 750 930
all 931
all 932
all 933
+ 17 163
+ 17 268
= 935 936
imp 937 89
all 938
imp 939 89
imp 940 89
all 941
imp 942 89
all 943
all 944
imp 201 89
imp 946 219
all 947
all 948
= 184 0
imp 950 89
all 951
imp 952 89
imp 953 795
all 954
all 955
imp 770 89
imp 956 957
imp 958 89
imp 959 89
imp 770 960
imp 961 89
imp 962 89
all 963
imp 964 89
imp 965 89
all 966
imp 967 89
* 183 720
s 969
= 7 970
imp 971 89
all 972
imp 973 89
* 1 970
+ 975 5
= 800 976
imp 977 89
all 978
imp 979 89
imp 980 89
imp 974 981
imp 982 89
imp 983 558
imp 541 984
all 985
all 986
= 184 127
imp 988 89
all 989
imp 990 89
= 394 673
imp 992 89
all 993
imp 994 89
imp 995 89
imp 671 996
imp 997 89
imp 998 558
imp 991 999
imp 987 1000
all 1001
all 1002
all 1003
all 1004
all 1005
all 1006
all 1007
imp 713 795
all 1009
all 1010
imp 709 89
imp 1011 1012
imp 1013 89
imp 1014 89
imp 770 1015
imp 1016 89
imp 1017 89
all 1018
imp 1019 89
imp 1020 89
all 1021
imp 1022 89
= 184 872
imp 1024 89
all 1025
imp 1026 89
imp 1027 795
all 1028
all 1029
* 591 127
s 1031
+ 1032 1
s 591
* 1034 5
s 1035
= 1033 1036
imp 1037 89
all 1038
imp 1039 89
* 1 1036
+ 1041 1031
= 17 1042
imp 1043 89
all 1044
imp 1045 89
imp 1046 89
imp 1040 1047
imp 1048 89
imp 1049 89
imp 1030 1050
imp 1051 89
imp 1052 89
imp 770 1053
imp 1054 89
imp 1055 89
all 1056
imp 1057 89
imp 1058 89
all 1059
imp 1060 89
imp 1023 1061
all 1062
all 1063
imp 1023 89
all 1065
imp 1066 89
all 1067
= 695 757
imp 1069 89
all 1070
imp 1071 89
+ 762 127
= 17 1073
imp 1074 89
all 1075
imp 1076 89
imp 1077 89
imp 1072 1078
imp 1079 89
imp 1080 89
imp 956 1081
imp 1082 89
imp 1083 89
imp 770 1084
imp 1085 89
imp 1086 89
all 1087
imp 1088 89
imp 1089 89
all 1090
imp 1091 89
= 1 51
imp 1092 1093
all 1094
= 695 1036
imp 1096 89
all 1097
imp 1098 89
+ 1041 127
= 17 1100
imp 1101 89
all 1102
imp 1103 89
imp 1104 89
imp 1099 1105
imp 1106 89
imp 1107 89
imp 1030 1108
imp 1109 89
imp 1110 89
imp 770 1111
imp 1112 89
imp 1113 89
all 1114
imp 1115 89
imp 1116 89
all 1117
imp 1118 89
= 184 549
imp 1120 89
all 1121
imp 1122 89
imp 1123 795
all 1124
all 1125
* 593 5
s 1127
= 695 1128
imp 1129 89
all 1130
imp 1131 89
* 1 1128
+ 1133 127
= 17 1134
imp 1135 89
all 1136
imp 1137 89
imp 1138 89
imp 1132 1139
imp 1140 89
imp 1141 89
imp 1126 1142
imp 1143 89
imp 1144 89
imp 770 1145
imp 1146 89
imp 1147 89
all 1148
imp 1149 89
imp 1150 89
all 1151
imp 1152 89
* 183 1
= 5 1154
imp 1155 89
imp 1153 1156
imp 1157 89
imp 1158 89
all 1159
imp 1160 89
imp 1119 1161
all 1162
all 1163
imp 1023 259
all 1165
all 1166
= 592 1128
imp 1168 89
all 1169
imp 1170 89
+ 1133 142
= 17 1172
imp 1173 89
all 1174
imp 1175 89
imp 1176 89
imp 1171 1177
imp 1178 89
imp 1179 89
imp 1126 1180
imp 1181 89
imp 1182 89
imp 770 1183
imp 1184 89
imp 1185 89
all 1186
imp 1187 89
imp 1188 89
all 1189
imp 1190 89
imp 1153 119
imp 1191 1192
all 1193
all 1194
all 1195
s 549
+ 1197 1
= 1198 542
imp 1199 89
all 1200
imp 1201 89
= 142 0
imp 1202 1203
+ 542 1
= 1205 549
imp 1206 89
all 1207
imp 1208 89
+ 800 127
= 1210 829
v n15
= 184 1212
imp 1213 89
all 1214
imp 1215 89
imp 1216 795
all 1217
all 1218
v n13
s 1220
* 1221 5
s 1222
= 799 1223
imp 1224 89
all 1225
imp 1226 89
* 1 1223
+ 1228 394
= 17 1229
imp 1230 89
all 1231
imp 1232 89
imp 1233 89
imp 1227 1234
imp 1235 89
imp 1236 89
imp 1219 1237
imp 1238 89
imp 1239 89
imp 770 1240
imp 1241 89
imp 1242 89
all 1243
imp 1244 89
imp 1245 89
all 1246
imp 1247 89
v n14
= 184 1249
imp 1250 89
all 1251
imp 1252 89
imp 1253 795
all 1254
all 1255
v n12
s 1257
* 1258 5
s 1259
= 592 1260
imp 1261 89
all 1262
imp 1263 89
* 1 1260
+ 1265 142
= 17 1266
imp 1267 89
all 1268
imp 1269 89
imp 1270 89
imp 1264 1271
imp 1272 89
imp 1273 89
imp 1256 1274
imp 1275 89
imp 1276 89
imp 770 1277
imp 1278 89
imp 1279 89
all 1280
imp 1281 89
imp 1282 89
all 1283
imp 1284 89
* 59 720
= 1286 17
imp 1287 89
imp 899 1288
imp 1289 89
imp 1290 89
imp 1285 1291
imp 1292 89
imp 1293 89
imp 1248 1294
imp 1295 89
imp 1296 89
imp 1211 1297
imp 1298 89
imp 1299 89
all 1300
imp 1301 89
imp 1302 89
all 1303
imp 1304 89
imp 1305 89
all 1306
imp 1307 89
imp 1308 89
all 1309
imp 1310 89
imp 1209 1311
imp 1312 89
imp 1204 1313
imp 1314 89
imp 899 901
imp 864 1316
imp 828 1317
imp 753 1318
imp 1315 1319
all 1320
all 1321
all 1322
all 1323
all 1324
all 1325
all 1326
= 592 127
imp 1328 89
all 1329
imp 1330 89
= 5 0
imp 1331 1332
= 128 142
imp 1334 89
all 1335
imp 1336 89
+ 542 127
= 1338 549
= 184 1257
imp 1340 89
all 1341
imp 1342 89
imp 1343 795
all 1344
all 1345
s 829
* 1347 5
s 1348
= 799 1349
imp 1350 89
all 1351
imp 1352 89
* 1 1349
+ 1354 394
= 17 1355
imp 1356 89
all 1357
imp 1358 89
imp 1359 89
imp 1353 1360
imp 1361 89
imp 1362 89
imp 1346 1363
imp 1364 89
imp 1365 89
imp 770 1366
imp 1367 89
imp 1368 89
all 1369
imp 1370 89
imp 1371 89
all 1372
imp 1373 89
= 592 803
imp 1375 89
all 1376
imp 1377 89
+ 808 142
= 17 1379
imp 1380 89
all 1381
imp 1382 89
imp 1383 89
imp 1378 1384
imp 1385 89
imp 1386 89
imp 798 1387
imp 1388 89
imp 1389 89
imp 770 1390
imp 1391 89
imp 1392 89
all 1393
imp 1394 89
imp 1395 89
all 1396
imp 1397 89
* 59 394
= 1399 17
imp 1400 89
imp 899 1401
imp 1402 89
imp 1403 89
imp 1398 1404
imp 1405 89
imp 1406 89
imp 1374 1407
imp 1408 89
imp 1409 89
imp 1339 1410
imp 1411 89
imp 1412 89
all 1413
imp 1414 89
imp 1415 89
all 1416
imp 1417 89
imp 1418 89
all 1419
imp 1420 89
imp 1421 89
all 1422
imp 1423 89
imp 1337 1424
imp 1425 89
imp 1333 1426
imp 1427 89
imp 1331 206
imp 1398 905
imp 1430 89
imp 1431 89
imp 1374 1432
imp 1433 89
imp 1434 89
imp 1339 1435
imp 1436 89
imp 1437 89
all 1438
imp 1439 89
imp 1440 89
all 1441
imp 1442 89
imp 1443 89
all 1444
imp 1445 89
imp 1446 89
all 1447
imp 1448 89
imp 1337 1449
imp 1450 89
imp 1429 1451
imp 1452 89
imp 1453 119
imp 1428 1454
all 1455
all 1456
all 1457
all 1458
imp 901 1315
imp 899 1460
imp 864 1461
imp 828 1462
imp 753 1463
all 1464
all 1465
all 1466
all 1467
all 1468
all 1469
all 1470
= 7 0
imp 1472 89
all 1473
imp 1474 89
= 51 0
imp 1475 1476
+ 0 127
= 1478 142
= 184 800
imp 1480 89
all 1481
imp 1482 89
imp 1483 795
all 1484
all 1485
* 1197 5
s 1487
= 799 1488
imp 1489 89
all 1490
imp 1491 89
* 1 1488
+ 1493 394
= 17 1494
imp 1495 89
all 1496
imp 1497 89
imp 1498 89
imp 1492 1499
imp 1500 89
imp 1501 89
imp 1486 1502
imp 1503 89
imp 1504 89
imp 770 1505
imp 1506 89
imp 1507 89
all 1508
imp 1509 89
imp 1510 89
all 1511
imp 1512 89
= 592 757
imp 1514 89
all 1515
imp 1516 89
+ 762 142
= 17 1518
imp 1519 89
all 1520
imp 1521 89
imp 1522 89
imp 1517 1523
imp 1524 89
imp 1525 89
imp 956 1526
imp 1527 89
imp 1528 89
imp 770 1529
imp 1530 89
imp 1531 89
all 1532
imp 1533 89
imp 1534 89
all 1535
imp 1536 89
* 59 51
= 1538 17
imp 1539 89
imp 899 1540
imp 1541 89
imp 1542 89
imp 1537 1543
imp 1544 89
imp 1545 89
imp 1513 1546
imp 1547 89
imp 1548 89
imp 1479 1549
imp 1550 89
imp 1551 89
all 1552
imp 1553 89
imp 1554 89
all 1555
imp 1556 89
imp 1557 89
all 1558
imp 1559 89
imp 1560 89
all 1561
imp 1562 89
imp 112 1563
imp 1564 89
imp 1477 1565
imp 1566 89
all 1567
+ 872 1
= 1569 549
imp 1570 89
all 1571
imp 1572 89
= 592 549
imp 1574 89
all 1575
imp 1576 89
* 549 0
+ 1578 542
s 1579
+ 1580 1
* 549 394
+ 1582 142
= 1581 1583
imp 1584 89
all 1585
imp 1586 89
= 17 0
imp 1587 1588
+ 1583 1
= 1590 1579
imp 1591 89
all 1592
imp 1593 89
* 829 720
+ 1595 549
+ 1596 127
* 829 0
+ 1598 800
= 1597 1599
* 1212 0
+ 1601 1249
= 184 1602
imp 1603 89
all 1604
imp 1605 89
imp 1606 795
all 1607
all 1608
* 1220 0
+ 1610 1257
s 1611
* 1612 5
s 1613
= 799 1614
imp 1615 89
all 1616
imp 1617 89
* 1 1614
+ 1619 394
= 17 1620
imp 1621 89
all 1622
imp 1623 89
imp 1624 89
imp 1618 1625
imp 1626 89
imp 1627 89
imp 1609 1628
imp 1629 89
imp 1630 89
imp 770 1631
imp 1632 89
imp 1633 89
all 1634
imp 1635 89
imp 1636 89
all 1637
imp 1638 89
* 1212 1220
+ 1640 1257
= 184 1641
imp 1642 89
all 1643
imp 1644 89
imp 1645 795
all 1646
all 1647
* 1220 771
+ 1649 829
s 1650
* 1651 5
s 1652
= 592 1653
imp 1654 89
all 1655
imp 1656 89
* 1 1653
+ 1658 142
= 17 1659
imp 1660 89
all 1661
imp 1662 89
imp 1663 89
imp 1657 1664
imp 1665 89
imp 1666 89
imp 1648 1667
imp 1668 89
imp 1669 89
imp 770 1670
imp 1671 89
imp 1672 89
all 1673
imp 1674 89
imp 1675 89
all 1676
imp 1677 89
* 59 542
= 1679 17
imp 1680 89
imp 899 1681
imp 1682 89
imp 1683 89
imp 1678 1684
imp 1685 89
imp 1686 89
imp 1639 1687
imp 1688 89
imp 1689 89
imp 1600 1690
imp 1691 89
imp 1692 89
all 1693
imp 1694 89
imp 1695 89
all 1696
imp 1697 89
imp 1698 89
all 1699
imp 1700 89
imp 1701 89
all 1702
imp 1703 89
imp 1594 1704
imp 1705 89
imp 1589 1706
imp 1707 89
= 1569 142
imp 1709 89
all 1710
imp 1711 89
imp 1712 1332
= 143 542
imp 1714 89
all 1715
imp 1716 89
+ 549 127
= 1718 800
= 799 1260
imp 1720 89
all 1721
imp 1722 89
+ 1265 394
= 17 1724
imp 1725 89
all 1726
imp 1727 89
imp 1728 89
imp 1723 1729
imp 1730 89
imp 1731 89
imp 1256 1732
imp 1733 89
imp 1734 89
imp 770 1735
imp 1736 89
imp 1737 89
all 1738
imp 1739 89
imp 1740 89
all 1741
imp 1742 89
= 592 1349
imp 1744 89
all 1745
imp 1746 89
+ 1354 142
= 17 1748
imp 1749 89
all 1750
imp 1751 89
imp 1752 89
imp 1747 1753
imp 1754 89
imp 1755 89
imp 1346 1756
imp 1757 89
imp 1758 89
imp 770 1759
imp 1760 89
imp 1761 89
all 1762
imp 1763 89
imp 1764 89
all 1765
imp 1766 89
imp 1767 1404
imp 1768 89
imp 1769 89
imp 1743 1770
imp 1771 89
imp 1772 89
imp 1719 1773
imp 1774 89
imp 1775 89
all 1776
imp 1777 89
imp 1778 89
all 1779
imp 1780 89
imp 1781 89
all 1782
imp 1783 89
imp 1784 89
all 1785
imp 1786 89
imp 1717 1787
imp 1788 89
imp 1713 1789
imp 1790 89
= 246 394
imp 1792 89
all 1793
imp 1794 89
imp 1795 206
+ 394 1
= 1797 0
imp 1798 89
all 1799
imp 1800 89
+ 720 127
= 1802 0
= 799 757
imp 1804 89
all 1805
imp 1806 89
+ 762 394
= 17 1808
imp 1809 89
all 1810
imp 1811 89
imp 1812 89
imp 1807 1813
imp 1814 89
imp 1815 89
imp 956 1816
imp 1817 89
imp 1818 89
imp 770 1819
imp 1820 89
imp 1821 89
all 1822
imp 1823 89
imp 1824 89
all 1825
imp 1826 89
= 184 1220
imp 1828 89
all 1829
imp 1830 89
imp 1831 795
all 1832
all 1833
s 771
* 1835 5
s 1836
= 592 1837
imp 1838 89
all 1839
imp 1840 89
* 1 1837
+ 1842 142
= 17 1843
imp 1844 89
all 1845
imp 1846 89
imp 1847 89
imp 1841 1848
imp 1849 89
imp 1850 89
imp 1834 1851
imp 1852 89
imp 1853 89
imp 770 1854
imp 1855 89
imp 1856 89
all 1857
imp 1858 89
imp 1859 89
all 1860
imp 1861 89
imp 1862 905
imp 1863 89
imp 1864 89
imp 1827 1865
imp 1866 89
imp 1867 89
imp 1803 1868
imp 1869 89
imp 1870 89
all 1871
imp 1872 89
imp 1873 89
all 1874
imp 1875 89
imp 1876 89
all 1877
imp 1878 89
imp 1879 89
all 1880
imp 1881 89
imp 1801 1882
imp 1883 89
imp 1796 1884
imp 1885 89
* 720 5
+ 142 1887
* 720 1
+ 378 1889
= 1888 1890
imp 1891 89
all 1892
imp 1893 89
imp 1894 89
all 1895
imp 1896 89
imp 1886 1897
imp 1791 1898
imp 1708 1899
imp 1577 1900
imp 1573 1901
all 1902
all 1903
all 1904
all 1905
all 1906
all 1907
all 1908
= 0 0
imp 201 1910
+ 142 127
= 1912 394
= 799 839
imp 1914 89
all 1915
imp 1916 89
+ 844 394
= 17 1918
imp 1919 89
all 1920
imp 1921 89
imp 1922 89
imp 1917 1923
imp 1924 89
imp 1925 89
imp 836 1926
imp 1927 89
imp 1928 89
imp 770 1929
imp 1930 89
imp 1931 89
all 1932
imp 1933 89
imp 1934 89
all 1935
imp 1936 89
= 592 1488
imp 1938 89
all 1939
imp 1940 89
+ 1493 142
= 17 1942
imp 1943 89
all 1944
imp 1945 89
imp 1946 89
imp 1941 1947
imp 1948 89
imp 1949 89
imp 1486 1950
imp 1951 89
imp 1952 89
imp 770 1953
imp 1954 89
imp 1955 89
all 1956
imp 1957 89
imp 1958 89
all 1959
imp 1960 89
* 59 0
= 1962 17
imp 1963 89
imp 899 1964
imp 1965 89
imp 1966 89
imp 1961 1967
imp 1968 89
imp 1969 89
imp 1937 1970
imp 1971 89
imp 1972 89
imp 1913 1973
imp 1974 89
imp 1975 89
all 1976
imp 1977 89
imp 1978 89
all 1979
imp 1980 89
imp 1981 89
all 1982
imp 1983 89
imp 1984 89
all 1985
imp 1986 89
imp 219 1987
imp 1988 89
imp 1911 1989
imp 1990 89
imp 201 1991
all 1992
all 1993
+ 313 17
= 1995 142
= 799 142
imp 1997 89
all 1998
imp 1999 89
imp 2000 1332
= 143 394
imp 2002 89
all 2003
imp 2004 89
= 1718 720
= 799 1837
imp 2007 89
all 2008
imp 2009 89
+ 1842 394
= 17 2011
imp 2012 89
all 2013
imp 2014 89
imp 2015 89
imp 2010 2016
imp 2017 89
imp 2018 89
imp 1834 2019
imp 2020 89
imp 2021 89
imp 770 2022
imp 2023 89
imp 2024 89
all 2025
imp 2026 89
imp 2027 89
all 2028
imp 2029 89
imp 2030 1770
imp 2031 89
imp 2032 89
imp 2006 2033
imp 2034 89
imp 2035 89
all 2036
imp 2037 89
imp 2038 89
all 2039
imp 2040 89
imp 2041 89
all 2042
imp 2043 89
imp 2044 89
all 2045
imp 2046 89
imp 2005 2047
imp 2048 89
imp 2001 2049
imp 2050 89
= 799 591
imp 2052 89
all 2053
imp 2054 89
imp 2055 206
= 592 394
imp 2057 89
all 2058
imp 2059 89
+ 1197 127
= 2061 720
= 184 1258
imp 2063 89
all 2064
imp 2065 89
imp 2066 795
all 2067
all 2068
s 1347
* 2070 5
s 2071
= 592 2072
imp 2073 89
all 2074
imp 2075 89
* 1 2072
+ 2077 142
= 17 2078
imp 2079 89
all 2080
imp 2081 89
imp 2082 89
imp 2076 2083
imp 2084 89
imp 2085 89
imp 2069 2086
imp 2087 89
imp 2088 89
imp 770 2089
imp 2090 89
imp 2091 89
all 2092
imp 2093 89
imp 2094 89
all 2095
imp 2096 89
imp 2097 905
imp 2098 89
imp 2099 89
imp 2030 2100
imp 2101 89
imp 2102 89
imp 2062 2103
imp 2104 89
imp 2105 89
all 2106
imp 2107 89
imp 2108 89
all 2109
imp 2110 89
imp 2111 89
all 2112
imp 2113 89
imp 2114 89
all 2115
imp 2116 89
imp 2060 2117
imp 2118 89
imp 2056 2119
imp 2120 89
s 593
+ 2122 1
= 2123 591
imp 2124 89
all 2125
imp 2126 89
imp 2127 231
= 2061 837
= 184 1221
imp 2130 89
all 2131
imp 2132 89
imp 2133 795
all 2134
all 2135
s 1835
* 2137 5
s 2138
= 799 2139
imp 2140 89
all 2141
imp 2142 89
* 1 2139
+ 2144 394
= 17 2145
imp 2146 89
all 2147
imp 2148 89
imp 2149 89
imp 2143 2150
imp 2151 89
imp 2152 89
imp 2136 2153
imp 2154 89
imp 2155 89
imp 770 2156
imp 2157 89
imp 2158 89
all 2159
imp 2160 89
imp 2161 89
all 2162
imp 2163 89
+ 394 142
* 59 2165
= 2166 17
imp 2167 89
imp 899 2168
imp 2169 89
imp 2170 89
imp 2097 2171
imp 2172 89
imp 2173 89
imp 2164 2174
imp 2175 89
imp 2176 89
imp 2129 2177
imp 2178 89
imp 2179 89
all 2180
imp 2181 89
imp 2182 89
all 2183
imp 2184 89
imp 2185 89
all 2186
imp 2187 89
imp 2188 89
all 2189
imp 2190 89
imp 597 2191
imp 2192 89
imp 2128 2193
imp 2194 89
imp 2121 2195
imp 2051 2196
imp 1996 2197
all 2198
all 2199
all 2200
all 2201
all 2202
imp 195 1476
= 1912 142
imp 1961 1543
imp 2206 89
imp 2207 89
imp 1513 2208
imp 2209 89
imp 2210 89
imp 2205 2211
imp 2212 89
imp 2213 89
all 2214
imp 2215 89
imp 2216 89
all 2217
imp 2218 89
imp 2219 89
all 2220
imp 2221 89
imp 2222 89
all 2223
imp 2224 89
imp 107 2225
imp 2226 89
imp 2204 2227
imp 2228 89
all 2229
= 592 313
imp 2231 89
all 2232
imp 2233 89
imp 2234 206
= 695 142
imp 2236 89
all 2237
imp 2238 89
+ 872 127
= 2240 549
= 184 1835
imp 2242 89
all 2243
imp 2244 89
imp 2245 795
all 2246
all 2247
s 801
* 2249 5
s 2250
= 592 2251
imp 2252 89
all 2253
imp 2254 89
* 1 2251
+ 2256 142
= 17 2257
imp 2258 89
all 2259
imp 2260 89
imp 2261 89
imp 2255 2262
imp 2263 89
imp 2264 89
imp 2248 2265
imp 2266 89
imp 2267 89
imp 770 2268
imp 2269 89
imp 2270 89
all 2271
imp 2272 89
imp 2273 89
all 2274
imp 2275 89
imp 2276 905
imp 2277 89
imp 2278 89
imp 1374 2279
imp 2280 89
imp 2281 89
imp 2241 2282
imp 2283 89
imp 2284 89
all 2285
imp 2286 89
imp 2287 89
all 2288
imp 2289 89
imp 2290 89
all 2291
imp 2292 89
imp 2293 89
all 2294
imp 2295 89
imp 2239 2296
imp 2297 89
imp 2235 2298
imp 2299 89
+ 1034 1
= 2301 313
imp 2302 89
all 2303
imp 2304 89
imp 2305 231
= 695 591
imp 2307 89
all 2308
imp 2309 89
= 2240 1197
= 799 2072
imp 2312 89
all 2313
imp 2314 89
+ 2077 394
= 17 2316
imp 2317 89
all 2318
imp 2319 89
imp 2320 89
imp 2315 2321
imp 2322 89
imp 2323 89
imp 2069 2324
imp 2325 89
imp 2326 89
imp 770 2327
imp 2328 89
imp 2329 89
all 2330
imp 2331 89
imp 2332 89
all 2333
imp 2334 89
imp 2276 2171
imp 2336 89
imp 2337 89
imp 2335 2338
imp 2339 89
imp 2340 89
imp 2311 2341
imp 2342 89
imp 2343 89
all 2344
imp 2345 89
imp 2346 89
all 2347
imp 2348 89
imp 2349 89
all 2350
imp 2351 89
imp 2352 89
all 2353
imp 2354 89
imp 2310 2355
imp 2356 89
imp 2306 2357
imp 2358 89
imp 2300 2359
imp 1428 2360
all 2361
all 2362
all 2363
all 2364
imp 929 89
all 2366
imp 2367 89
all 2368
all 2369
* 394 5
+ 142 2371
* 394 1
+ 127 2373
= 2372 2374
imp 2375 89
all 2376
imp 2377 89
imp 2378 89
all 2379
imp 2380 89
+ 127 2371
+ 17 2373
= 2382 2383
imp 2384 89
all 2385
imp 2386 89
imp 2387 89
all 2388
imp 2389 89
= 2372 2383
imp 2391 89
all 2392
imp 2393 89
imp 2394 89
all 2395
imp 2396 89
imp 2390 2397
imp 2381 2398
all 2399
all 2400
all 2401
all 2402
imp 2127 1588
imp 2097 1684
imp 2405 89
imp 2406 89
imp 2164 2407
imp 2408 89
imp 2409 89
imp 2129 2410
imp 2411 89
imp 2412 89
all 2413
imp 2414 89
imp 2415 89
all 2416
imp 2417 89
imp 2418 89
all 2419
imp 2420 89
imp 2421 89
all 2422
imp 2423 89
imp 597 2424
imp 2425 89
imp 2404 2426
imp 2427 89
= 17 8
imp 2121 2429
imp 2051 2430
imp 2428 2431
all 2432
all 2433
all 2434
all 2435
all 2436
+ 148 2371
+ 127 17
+ 2439 2373
= 2438 2440
imp 2441 89
all 2442
imp 2443 89
imp 2444 89
all 2445
imp 2446 89
imp 2381 2447
all 2448
all 2449
all 2450
all 2451
+ 17 142
+ 2453 2371
+ 17 127
+ 2455 2373
= 2454 2456
imp 2457 89
all 2458
imp 2459 89
imp 2460 89
all 2461
imp 2462 89
imp 2381 2463
all 2464
all 2465
all 2466
all 2467
* 542 5
+ 394 2469
* 542 1
+ 142 2471
= 2470 2472
imp 2473 89
all 2474
imp 2475 89
imp 2476 89
all 2477
imp 2478 89
+ 127 2469
+ 17 2471
= 2480 2481
imp 2482 89
all 2483
imp 2484 89
imp 2485 89
all 2486
imp 2487 89
+ 752 2469
+ 148 2471
= 2489 2490
imp 2491 89
all 2492
imp 2493 89
imp 2494 89
all 2495
imp 2496 89
imp 2488 2497
imp 2479 2498
all 2499
all 2500
all 2501
all 2502
all 2503
+ 161 2371
+ 378 2373
= 2505 2506
imp 2507 89
all 2508
imp 2509 89
imp 2510 89
all 2511
imp 2512 89
imp 2381 2513
all 2514
all 2515
all 2516
all 2517
= 70 5
imp 2519 89
all 2520
imp 2521 89
+ 0 268
= 935 2523
imp 2524 89
all 2525
imp 2526 89
imp 2527 89
all 2528
imp 2529 89
imp 2522 2530
all 2531
all 2532
imp 405 216
imp 132 206
imp 2535 89
imp 2534 2536
imp 2537 89
imp 2538 89
all 2539
imp 2540 89
all 2541
all 2542
imp 231 89
all 2544
imp 2545 89
imp 2546 206
all 2547
imp 298 298
imp 102 2549
all 2550
imp 2551 89
imp 92 2552
imp 2553 89
imp 2554 89
imp 102 2555
imp 2556 89
all 2557
+ 69 1
= 2559 127
imp 2560 89
imp 453 2561
imp 2562 89
imp 2563 89
all 2564
imp 2565 89
imp 2566 89
all 2567
imp 2568 89
imp 259 2569
all 2570
all 2571
= 1 127
imp 1588 2573
+ 268 5
= 2575 142
imp 2576 89
all 2577
imp 2578 89
imp 2579 89
imp 453 2580
imp 2581 89
imp 523 2582
imp 2583 89
imp 2574 2584
imp 2585 89
imp 2563 2586
all 2587
all 2588
all 2589
all 2590
= 1 17
imp 1332 2592
+ 70 5
= 2594 127
imp 2595 89
all 2596
imp 2597 89
imp 2598 89
imp 409 2599
imp 2600 89
imp 255 2601
imp 2602 89
imp 2593 2603
imp 2604 89
imp 2605 89
all 2606
imp 2607 89
all 2608
all 2609
imp 446 298
imp 527 2611
all 2612
imp 2613 89
imp 298 2614
imp 2615 89
imp 2616 89
imp 446 2617
imp 2618 89
imp 527 298
imp 446 2620
all 2621
imp 2622 89
imp 446 2623
imp 2624 89
imp 2625 89
imp 298 2626
imp 2627 89
imp 2619 2628
all 2629
all 2630
all 2631
= 268 18
imp 2633 89
all 2634
imp 2635 89
= 268 5
imp 2637 89
all 2638
imp 2639 89
imp 2636 2640
imp 272 2641
all 2642
all 2643
all 2644
imp 2636 272
imp 2640 2646
all 2647
all 2648
all 2649
imp 2530 2522
all 2651
all 2652
* 142 5
+ 127 2654
* 142 1
+ 17 2656
= 2655 2657
imp 2658 89
all 2659
imp 2660 89
imp 2661 89
all 2662
imp 2663 89
+ 17 2654
+ 127 2656
= 2665 2666
imp 2667 89
all 2668
imp 2669 89
imp 2670 89
all 2671
imp 2672 89
imp 2664 2673
all 2674
all 2675
all 2676
= 2656 127
imp 2678 89
all 2679
imp 2680 89
imp 2664 2390
imp 2681 2682
all 2683
all 2684
all 2685
all 2686
imp 398 298
imp 527 2688
all 2689
imp 2690 89
imp 527 2691
imp 2692 89
imp 2693 89
imp 446 2694
imp 2695 89
imp 446 2688
all 2697
imp 2698 89
imp 527 2699
imp 2700 89
imp 2701 89
imp 298 2702
imp 2703 89
imp 2696 2704
imp 2381 2705
all 2706
all 2707
all 2708
all 2709
imp 1588 1332
= 7 142
imp 2712 89
all 2713
imp 2714 89
+ 378 1
= 2716 142
imp 2717 89
imp 2715 2718
imp 2719 89
imp 2720 89
all 2721
imp 2722 89
imp 523 2723
imp 2724 89
imp 2711 2725
imp 2726 89
imp 2563 2727
all 2728
all 2729
all 2730
all 2731
imp 1332 206
imp 255 2566
imp 2734 89
imp 2733 2735
imp 2736 89
imp 2737 89
all 2738
imp 2739 89
all 2740
all 2741
= 695 394
imp 2743 89
all 2744
imp 2745 89
* 142 127
+ 2747 17
= 2748 394
imp 2749 89
imp 2746 2750
imp 2751 89
= 7 394
imp 2753 89
all 2754
imp 2755 89
+ 2654 1
= 2757 394
imp 2758 89
imp 2756 2759
imp 2760 89
= 127 5
= 17 1
imp 2763 89
imp 2762 2764
imp 2765 89
imp 2761 2766
imp 2752 2767
all 2768
all 2769
all 2770
all 2771
all 2772
all 2773
imp 2586 2563
imp 2727 2775
imp 523 2776
all 2777
all 2778
all 2779
all 2780
imp 2586 2560
imp 2727 2782
all 2783
all 2784
all 2785
all 2786
+ 142 268
= 935 2788
imp 2789 89
all 2790
imp 2791 89
imp 2792 89
all 2793
imp 2794 89
imp 2605 2795
all 2796
all 2797
all 2798
= 127 0
= 5 17
imp 2800 2801
= 184 142
imp 2803 89
all 2804
imp 2805 89
+ 2656 17
= 2807 127
imp 2808 89
all 2809
imp 2810 89
imp 2811 89
imp 2806 2812
imp 2813 89
imp 389 2814
imp 2815 89
imp 2802 2816
imp 2817 89
imp 398 2620
all 2819
imp 2820 89
imp 446 2821
imp 2822 89
imp 2823 89
imp 527 2824
imp 2825 89
imp 2704 2826
imp 2818 2827
all 2828
all 2829
all 2830
all 2831
imp 2619 89
all 2833
imp 2834 89
imp 405 2835
all 2836
all 2837
all 2838
all 2835
all 2840
imp 2522 2640
imp 272 2842
all 2843
all 2844
all 2845
* 378 1
= 2847 163
imp 2848 89
all 2849
imp 2850 89
imp 2522 2851
all 2852
all 2853
all 2854
imp 1588 89
imp 2851 2522
imp 2856 2857
all 2858
all 2859
all 2860
= 268 394
imp 2862 89
all 2863
imp 2864 89
= 268 142
imp 2866 89
all 2867
imp 2868 89
= 59 542
imp 2870 89
all 2871
imp 2872 89
imp 398 527
imp 2873 2874
all 2875
imp 2876 89
imp 2869 2877
imp 2878 89
imp 2879 89
imp 2865 2880
imp 2881 89
* 17 394
= 59 2883
imp 2884 89
all 2885
imp 2886 89
* 17 142
= 59 2888
imp 2889 89
all 2890
imp 2891 89
* 17 127
= 59 2893
imp 2894 89
all 2895
imp 2896 89
imp 2892 2897
imp 2887 2898
imp 2882 2899
all 2900
all 2901
all 2902
all 2903
all 2904
imp 119 2522
all 2906
all 2907
imp 298 1093
imp 446 2909
all 2910
= 55 17
imp 2912 89
all 2913
imp 2914 89
= 59 51
imp 2916 89
all 2917
imp 2918 89
imp 298 2919
imp 446 2920
all 2921
imp 2922 89
imp 97 2923
imp 2924 89
imp 2925 89
imp 2915 2926
imp 2927 89
imp 2911 2928
all 2929
all 2930
imp 446 1093
imp 298 2932
all 2933
= 59 378
imp 2935 89
all 2936
imp 2937 89
imp 2938 446
imp 446 2938
imp 2940 89
imp 2939 2941
imp 2942 89
imp 2934 2943
all 2944
all 2945
all 2946
imp 207 123
imp 2522 2948
all 2949
all 2950
= 48 5
imp 2952 89
all 2953
imp 2954 89
imp 2955 206
all 2956
imp 298 119
imp 2522 2958
all 2959
all 2960
imp 2919 1093
all 2962
= 755 5
imp 2964 89
all 2965
imp 2966 89
imp 1093 89
= 1 5
imp 2968 2969
imp 298 2970
all 2971
imp 2972 89
imp 2967 2973
imp 2974 89
imp 2919 89
imp 2975 2976
all 2977
imp 527 1093
imp 298 2979
all 2980
imp 2938 298
imp 298 2938
imp 2983 89
imp 2982 2984
imp 2985 89
imp 2981 2986
all 2987
all 2988
all 2989
imp 2640 132
imp 1023 2991
all 2992
all 2993
imp 2975 2994
all 2995
imp 1023 2522
imp 255 2997
all 2998
all 2999
+ 720 542
= 184 3001
imp 3002 89
all 3003
imp 3004 89
imp 3005 795
all 3006
all 3007
+ 542 142
s 3009
* 3010 5
s 3011
= 695 3012
imp 3013 89
all 3014
imp 3015 89
* 1 3012
+ 3017 127
= 17 3018
imp 3019 89
all 3020
imp 3021 89
imp 3022 89
imp 3016 3023
imp 3024 89
imp 3025 89
imp 3008 3026
imp 3027 89
imp 3028 89
imp 770 3029
imp 3030 89
imp 3031 89
all 3032
imp 3033 89
imp 3034 89
all 3035
imp 3036 89
imp 3037 2640
all 3038
all 3039
imp 1023 3040
all 3041
all 3042
= 592 874
imp 3044 89
all 3045
imp 3046 89
+ 879 142
= 17 3048
imp 3049 89
all 3050
imp 3051 89
imp 3052 89
imp 3047 3053
imp 3054 89
imp 3055 89
imp 871 3056
imp 3057 89
imp 3058 89
imp 770 3059
imp 3060 89
imp 3061 89
all 3062
imp 3063 89
imp 3064 89
all 3065
imp 3066 89
imp 1153 2522
imp 3067 3068
all 3069
all 3070
imp 123 3071
all 3072
all 3073
imp 1023 2640
all 3075
imp 123 3076
imp 255 3077
all 3078
all 3079
= 755 394
imp 3081 89
all 3082
imp 3083 89
= 1 394
imp 2968 3085
imp 2873 3086
all 3087
imp 3088 89
imp 3084 3089
imp 3090 89
= 1797 17
imp 3092 89
all 3093
imp 3094 89
= 2439 5
imp 2806 206
= 143 17
imp 3098 89
all 3099
imp 3100 89
= 1718 394
imp 1767 905
imp 3103 89
imp 3104 89
imp 1937 3105
imp 3106 89
imp 3107 89
imp 3102 3108
imp 3109 89
imp 3110 89
all 3111
imp 3112 89
imp 3113 89
all 3114
imp 3115 89
imp 3116 89
all 3117
imp 3118 89
imp 3119 89
all 3120
imp 3121 89
imp 3101 3122
imp 3123 89
imp 3097 3124
imp 3125 89
= 2373 5
imp 3127 89
all 3128
imp 3129 89
imp 3126 3130
imp 3096 3131
imp 3095 3132
imp 2746 3133
imp 2060 3134
imp 3091 3135
all 3136
all 3137
all 3138
all 3139
all 3140
= 755 127
imp 3142 89
all 3143
imp 3144 89
imp 2968 2573
imp 527 3146
all 3147
imp 3148 89
imp 3145 3149
imp 3150 89
imp 132 120
imp 405 206
imp 3153 89
imp 3152 3154
imp 3155 89
imp 3156 2715
all 3157
imp 991 206
= 1338 394
imp 1937 1432
imp 3161 89
imp 3162 89
imp 3160 3163
imp 3164 89
imp 3165 89
all 3166
imp 3167 89
imp 3168 89
all 3169
imp 3170 89
imp 3171 89
all 3172
imp 3173 89
imp 3174 89
all 3175
imp 3176 89
imp 132 3177
imp 3178 89
imp 3159 3179
imp 3180 89
= 2656 5
imp 3182 89
all 3183
imp 3184 89
imp 3181 3185
all 3186
imp 136 3187
imp 3158 3188
imp 991 3189
imp 3151 3190
all 3191
all 3192
all 3193
= 755 17
imp 3195 89
all 3196
imp 3197 89
imp 2968 2592
imp 446 3199
all 3200
imp 3201 89
imp 3198 3202
imp 3203 89
imp 929 2640
all 3205
imp 409 3206
imp 207 3207
imp 3204 3208
all 3209
all 3210
= 755 549
imp 3212 89
all 3213
imp 3214 89
= 59 720
imp 3216 89
all 3217
imp 3218 89
= 1 549
imp 2968 3220
imp 3219 3221
all 3222
imp 3223 89
imp 3215 3224
imp 3225 89
= 1569 1220
imp 3227 89
all 3228
imp 3229 89
= 592 1220
imp 3231 89
all 3232
imp 3233 89
* 1220 1257
+ 3235 542
s 3236
+ 3237 1
* 1220 394
+ 3239 142
= 3238 3240
imp 3241 89
all 3242
imp 3243 89
imp 3244 1588
+ 3240 1
= 3246 3236
imp 3247 89
all 3248
imp 3249 89
v n16
* 3251 720
+ 3252 549
+ 3253 127
* 3251 1212
+ 3255 800
= 3254 3256
v n21
v n20
* 3258 3259
+ 3260 1249
= 184 3261
imp 3262 89
all 3263
imp 3264 89
imp 3265 795
all 3266
all 3267
v n19
v n18
* 3269 3270
+ 3271 1257
s 3272
* 3273 5
s 3274
= 799 3275
imp 3276 89
all 3277
imp 3278 89
* 1 3275
+ 3280 394
= 17 3281
imp 3282 89
all 3283
imp 3284 89
imp 3285 89
imp 3279 3286
imp 3287 89
imp 3288 89
imp 3268 3289
imp 3290 89
imp 3291 89
imp 770 3292
imp 3293 89
imp 3294 89
all 3295
imp 3296 89
imp 3297 89
all 3298
imp 3299 89
* 3258 1220
+ 3301 1257
= 184 3302
imp 3303 89
all 3304
imp 3305 89
imp 3306 795
all 3307
all 3308
* 3269 771
+ 3310 829
s 3311
* 3312 5
s 3313
= 592 3314
imp 3315 89
all 3316
imp 3317 89
* 1 3314
+ 3319 142
= 17 3320
imp 3321 89
all 3322
imp 3323 89
imp 3324 89
imp 3318 3325
imp 3326 89
imp 3327 89
imp 3309 3328
imp 3329 89
imp 3330 89
imp 770 3331
imp 3332 89
imp 3333 89
all 3334
imp 3335 89
imp 3336 89
all 3337
imp 3338 89
imp 3339 1684
imp 3340 89
imp 3341 89
imp 3300 3342
imp 3343 89
imp 3344 89
imp 3257 3345
imp 3346 89
imp 3347 89
all 3348
imp 3349 89
imp 3350 89
all 3351
imp 3352 89
imp 3353 89
all 3354
imp 3355 89
imp 3356 89
all 3357
imp 3358 89
imp 3250 3359
imp 3360 89
imp 3245 3361
imp 3362 89
+ 1258 1
= 3364 394
imp 3365 89
all 3366
imp 3367 89
imp 3368 206
= 1797 1257
imp 3370 89
all 3371
imp 3372 89
= 1802 1212
= 184 3259
imp 3375 89
all 3376
imp 3377 89
imp 3378 795
all 3379
all 3380
s 3270
* 3382 5
s 3383
= 799 3384
imp 3385 89
all 3386
imp 3387 89
* 1 3384
+ 3389 394
= 17 3390
imp 3391 89
all 3392
imp 3393 89
imp 3394 89
imp 3388 3395
imp 3396 89
imp 3397 89
imp 3381 3398
imp 3399 89
imp 3400 89
imp 770 3401
imp 3402 89
imp 3403 89
all 3404
imp 3405 89
imp 3406 89
all 3407
imp 3408 89
imp 3409 1865
imp 3410 89
imp 3411 89
imp 3374 3412
imp 3413 89
imp 3414 89
all 3415
imp 3416 89
imp 3417 89
all 3418
imp 3419 89
imp 3420 89
all 3421
imp 3422 89
imp 3423 89
all 3424
imp 3425 89
imp 3373 3426
imp 3427 89
imp 3369 3428
imp 3429 89
* 1249 5
+ 142 3431
* 1249 1
+ 378 3433
= 3432 3434
imp 3435 89
all 3436
imp 3437 89
imp 3438 89
all 3439
imp 3440 89
imp 3430 3441
imp 1791 3442
imp 3363 3443
imp 3234 3444
imp 3230 3445
all 3446
all 3447
all 3448
all 3449
all 3450
all 3451
= 246 549
imp 3453 89
all 3454
imp 3455 89
= 2301 549
imp 3457 89
all 3458
imp 3459 89
* 549 872
+ 3461 0
s 3462
+ 3463 1
+ 1582 591
= 3464 3465
imp 3466 89
all 3467
imp 3468 89
imp 3469 1588
+ 3465 1
= 3471 3462
imp 3472 89
all 3473
imp 3474 89
+ 1595 1197
+ 3476 127
* 829 801
+ 3478 0
= 3477 3479
s 1249
* 1212 3481
+ 3482 0
= 184 3483
imp 3484 89
all 3485
imp 3486 89
imp 3487 795
all 3488
all 3489
* 1220 1258
+ 3491 0
s 3492
* 3493 5
s 3494
= 799 3495
imp 3496 89
all 3497
imp 3498 89
* 1 3495
+ 3500 394
= 17 3501
imp 3502 89
all 3503
imp 3504 89
imp 3505 89
imp 3499 3506
imp 3507 89
imp 3508 89
imp 3490 3509
imp 3510 89
imp 3511 89
imp 770 3512
imp 3513 89
imp 3514 89
all 3515
imp 3516 89
imp 3517 89
all 3518
imp 3519 89
+ 1640 1258
= 184 3521
imp 3522 89
all 3523
imp 3524 89
imp 3525 795
all 3526
all 3527
+ 1649 1347
s 3529
* 3530 5
s 3531
= 592 3532
imp 3533 89
all 3534
imp 3535 89
* 1 3532
+ 3537 142
= 17 3538
imp 3539 89
all 3540
imp 3541 89
imp 3542 89
imp 3536 3543
imp 3544 89
imp 3545 89
imp 3528 3546
imp 3547 89
imp 3548 89
imp 770 3549
imp 3550 89
imp 3551 89
all 3552
imp 3553 89
imp 3554 89
all 3555
imp 3556 89
imp 3557 1684
imp 3558 89
imp 3559 89
imp 3520 3560
imp 3561 89
imp 3562 89
imp 3480 3563
imp 3564 89
imp 3565 89
all 3566
imp 3567 89
imp 3568 89
all 3569
imp 3570 89
imp 3571 89
all 3572
imp 3573 89
imp 3574 89
all 3575
imp 3576 89
imp 3475 3577
imp 3578 89
imp 3470 3579
imp 3580 89
= 246 591
imp 3582 89
all 3583
imp 3584 89
imp 3585 1332
= 592 0
imp 3587 89
all 3588
imp 3589 89
= 2061 0
imp 2097 1404
imp 3592 89
imp 3593 89
imp 1827 3594
imp 3595 89
imp 3596 89
imp 3591 3597
imp 3598 89
imp 3599 89
all 3600
imp 3601 89
imp 3602 89
all 3603
imp 3604 89
imp 3605 89
all 3606
imp 3607 89
imp 3608 89
all 3609
imp 3610 89
imp 3590 3611
imp 3612 89
imp 3586 3613
imp 3614 89
s 872
+ 3616 1
= 3617 394
imp 3618 89
all 3619
imp 3620 89
imp 3621 206
= 1797 872
imp 3623 89
all 3624
imp 3625 89
= 1802 801
= 184 3481
imp 3628 89
all 3629
imp 3630 89
imp 3631 795
all 3632
all 3633
s 1258
* 3635 5
s 3636
= 799 3637
imp 3638 89
all 3639
imp 3640 89
* 1 3637
+ 3642 394
= 17 3643
imp 3644 89
all 3645
imp 3646 89
imp 3647 89
imp 3641 3648
imp 3649 89
imp 3650 89
imp 3634 3651
imp 3652 89
imp 3653 89
imp 770 3654
imp 3655 89
imp 3656 89
all 3657
imp 3658 89
imp 3659 89
all 3660
imp 3661 89
imp 3662 1865
imp 3663 89
imp 3664 89
imp 3627 3665
imp 3666 89
imp 3667 89
all 3668
imp 3669 89
imp 3670 89
all 3671
imp 3672 89
imp 3673 89
all 3674
imp 3675 89
imp 3676 89
all 3677
imp 3678 89
imp 3626 3679
imp 3680 89
imp 3622 3681
imp 3682 89
imp 3683 1897
imp 3615 3684
imp 3581 3685
imp 3460 3686
imp 3456 3687
imp 3452 3688
imp 3226 3689
all 3690
all 3691
all 3692
all 3693
all 3694
all 3695
all 3696
= 720 2165
* 549 542
+ 378 59
= 3699 3700
* 771 5
+ 549 3702
* 394 142
* 771 1
+ 3704 3705
= 3703 3706
imp 3707 89
all 3708
imp 3709 89
imp 3710 89
all 3711
imp 3712 89
+ 542 3702
+ 378 3705
= 3714 3715
imp 3716 89
all 3717
imp 3718 89
imp 3719 89
all 3720
imp 3721 89
+ 829 3702
* 800 720
+ 3724 3705
= 3723 3725
imp 3726 89
all 3727
imp 3728 89
imp 3729 89
all 3730
imp 3731 89
imp 3722 3732
imp 3713 3733
imp 3701 3734
imp 3698 3735
all 3736
all 3737
all 3738
all 3739
all 3740
all 3741
all 3742
all 3743
all 3744
all 3745
= 755 542
imp 3747 89
all 3748
imp 3749 89
= 59 549
imp 3751 89
all 3752
imp 3753 89
= 1 542
imp 2968 3755
imp 3754 3756
all 3757
imp 3758 89
imp 3750 3759
imp 3760 89
= 1569 1257
imp 3762 89
all 3763
imp 3764 89
= 592 1257
imp 3766 89
all 3767
imp 3768 89
* 1257 771
+ 3770 542
s 3771
+ 3772 1
* 1257 394
+ 3774 142
= 3773 3775
imp 3776 89
all 3777
imp 3778 89
imp 3779 1588
+ 3775 1
= 3781 3771
imp 3782 89
all 3783
imp 3784 89
* 1212 720
+ 3786 549
+ 3787 127
* 1212 1249
+ 3789 800
= 3788 3790
* 3259 3269
+ 3792 1249
= 184 3793
imp 3794 89
all 3795
imp 3796 89
imp 3797 795
all 3798
all 3799
v n17
* 3270 3801
+ 3802 1257
s 3803
* 3804 5
s 3805
= 799 3806
imp 3807 89
all 3808
imp 3809 89
* 1 3806
+ 3811 394
= 17 3812
imp 3813 89
all 3814
imp 3815 89
imp 3816 89
imp 3810 3817
imp 3818 89
imp 3819 89
imp 3800 3820
imp 3821 89
imp 3822 89
imp 770 3823
imp 3824 89
imp 3825 89
all 3826
imp 3827 89
imp 3828 89
all 3829
imp 3830 89
* 3259 1220
+ 3832 1257
= 184 3833
imp 3834 89
all 3835
imp 3836 89
imp 3837 795
all 3838
all 3839
* 3270 771
+ 3841 829
s 3842
* 3843 5
s 3844
= 592 3845
imp 3846 89
all 3847
imp 3848 89
* 1 3845
+ 3850 142
= 17 3851
imp 3852 89
all 3853
imp 3854 89
imp 3855 89
imp 3849 3856
imp 3857 89
imp 3858 89
imp 3840 3859
imp 3860 89
imp 3861 89
imp 770 3862
imp 3863 89
imp 3864 89
all 3865
imp 3866 89
imp 3867 89
all 3868
imp 3869 89
imp 3870 1684
imp 3871 89
imp 3872 89
imp 3831 3873
imp 3874 89
imp 3875 89
imp 3791 3876
imp 3877 89
imp 3878 89
all 3879
imp 3880 89
imp 3881 89
all 3882
imp 3883 89
imp 3884 89
all 3885
imp 3886 89
imp 3887 89
all 3888
imp 3889 89
imp 3785 3890
imp 3891 89
imp 3780 3892
imp 3893 89
+ 1835 1
= 3895 394
imp 3896 89
all 3897
imp 3898 89
imp 3899 206
= 1797 771
imp 3901 89
all 3902
imp 3903 89
= 1802 1249
= 184 3269
imp 3906 89
all 3907
imp 3908 89
imp 3909 795
all 3910
all 3911
s 3801
* 3913 5
s 3914
= 799 3915
imp 3916 89
all 3917
imp 3918 89
* 1 3915
+ 3920 394
= 17 3921
imp 3922 89
all 3923
imp 3924 89
imp 3925 89
imp 3919 3926
imp 3927 89
imp 3928 89
imp 3912 3929
imp 3930 89
imp 3931 89
imp 770 3932
imp 3933 89
imp 3934 89
all 3935
imp 3936 89
imp 3937 89
all 3938
imp 3939 89
imp 3940 1865
imp 3941 89
imp 3942 89
imp 3905 3943
imp 3944 89
imp 3945 89
all 3946
imp 3947 89
imp 3948 89
all 3949
imp 3950 89
imp 3951 89
all 3952
imp 3953 89
imp 3954 89
all 3955
imp 3956 89
imp 3904 3957
imp 3958 89
imp 3900 3959
imp 3960 89
* 1220 5
+ 142 3962
* 1220 1
+ 378 3964
= 3963 3965
imp 3966 89
all 3967
imp 3968 89
imp 3969 89
all 3970
imp 3971 89
imp 3961 3972
imp 1791 3973
imp 3894 3974
imp 3769 3975
imp 3765 3976
all 3977
all 3978
all 3979
all 3980
all 3981
all 3982
= 246 542
imp 3984 89
all 3985
imp 3986 89
* 542 593
+ 3988 0
s 3989
+ 3990 1
* 542 591
+ 3992 0
= 3991 3993
imp 3994 89
all 3995
imp 3996 89
imp 3997 1588
+ 3993 1
= 3999 3989
imp 4000 89
all 4001
imp 4002 89
* 800 1197
+ 4004 0
+ 4005 127
* 800 837
+ 4007 0
= 4006 4008
* 1249 1221
+ 4010 0
= 184 4011
imp 4012 89
all 4013
imp 4014 89
imp 4015 795
all 4016
all 4017
* 1257 1835
+ 4019 0
s 4020
* 4021 5
s 4022
= 799 4023
imp 4024 89
all 4025
imp 4026 89
* 1 4023
+ 4028 394
= 17 4029
imp 4030 89
all 4031
imp 4032 89
imp 4033 89
imp 4027 4034
imp 4035 89
imp 4036 89
imp 4018 4037
imp 4038 89
imp 4039 89
imp 770 4040
imp 4041 89
imp 4042 89
all 4043
imp 4044 89
imp 4045 89
all 4046
imp 4047 89
* 1249 1258
+ 4049 0
= 184 4050
imp 4051 89
all 4052
imp 4053 89
imp 4054 795
all 4055
all 4056
* 1257 1347
+ 4058 0
s 4059
* 4060 5
s 4061
= 592 4062
imp 4063 89
all 4064
imp 4065 89
* 1 4062
+ 4067 142
= 17 4068
imp 4069 89
all 4070
imp 4071 89
imp 4072 89
imp 4066 4073
imp 4074 89
imp 4075 89
imp 4057 4076
imp 4077 89
imp 4078 89
imp 770 4079
imp 4080 89
imp 4081 89
all 4082
imp 4083 89
imp 4084 89
all 4085
imp 4086 89
imp 4087 1684
imp 4088 89
imp 4089 89
imp 4048 4090
imp 4091 89
imp 4092 89
imp 4009 4093
imp 4094 89
imp 4095 89
all 4096
imp 4097 89
imp 4098 89
all 4099
imp 4100 89
imp 4101 89
all 4102
imp 4103 89
imp 4104 89
all 4105
imp 4106 89
imp 4003 4107
imp 4108 89
imp 3998 4109
imp 4110 89
= 246 0
imp 4112 89
all 4113
imp 4114 89
imp 4115 1332
= 2 0
imp 4117 89
all 4118
imp 4119 89
= 1478 0
imp 1537 1404
imp 4122 89
imp 4123 89
imp 1827 4124
imp 4125 89
imp 4126 89
imp 4121 4127
imp 4128 89
imp 4129 89
all 4130
imp 4131 89
imp 4132 89
all 4133
imp 4134 89
imp 4135 89
all 4136
imp 4137 89
imp 4138 89
all 4139
imp 4140 89
imp 4120 4141
imp 4142 89
imp 4116 4143
imp 4144 89
imp 2127 206
imp 2164 2100
imp 4147 89
imp 4148 89
imp 2129 4149
imp 4150 89
imp 4151 89
all 4152
imp 4153 89
imp 4154 89
all 4155
imp 4156 89
imp 4157 89
all 4158
imp 4159 89
imp 4160 89
all 4161
imp 4162 89
imp 597 4163
imp 4164 89
imp 4146 4165
imp 4166 89
* 549 5
+ 142 4168
* 549 1
+ 378 4170
= 4169 4171
imp 4172 89
all 4173
imp 4174 89
imp 4175 89
all 4176
imp 4177 89
imp 4167 4178
imp 4145 4179
imp 4111 4180
imp 3987 4181
imp 3987 4182
imp 3983 4183
imp 3761 4184
all 4185
all 4186
all 4187
all 4188
all 4189
all 4190
* 542 394
+ 4192 142
s 4193
+ 4194 1
* 542 0
+ 4196 0
= 4195 4197
imp 4198 89
all 4199
imp 4200 89
imp 4201 1588
+ 4197 1
= 4203 4193
imp 4204 89
all 4205
imp 4206 89
* 800 0
+ 4208 0
+ 4209 127
+ 3724 549
= 4210 4211
* 1249 1220
+ 4213 1257
= 184 4214
imp 4215 89
all 4216
imp 4217 89
imp 4218 795
all 4219
all 4220
+ 3770 829
s 4222
* 4223 5
s 4224
= 799 4225
imp 4226 89
all 4227
imp 4228 89
* 1 4225
+ 4230 394
= 17 4231
imp 4232 89
all 4233
imp 4234 89
imp 4235 89
imp 4229 4236
imp 4237 89
imp 4238 89
imp 4221 4239
imp 4240 89
imp 4241 89
imp 770 4242
imp 4243 89
imp 4244 89
all 4245
imp 4246 89
imp 4247 89
all 4248
imp 4249 89
* 1249 0
+ 4251 0
= 184 4252
imp 4253 89
all 4254
imp 4255 89
imp 4256 795
all 4257
all 4258
* 1257 0
+ 4260 0
s 4261
* 4262 5
s 4263
= 592 4264
imp 4265 89
all 4266
imp 4267 89
* 1 4264
+ 4269 142
= 17 4270
imp 4271 89
all 4272
imp 4273 89
imp 4274 89
imp 4268 4275
imp 4276 89
imp 4277 89
imp 4259 4278
imp 4279 89
imp 4280 89
imp 770 4281
imp 4282 89
imp 4283 89
all 4284
imp 4285 89
imp 4286 89
all 4287
imp 4288 89
imp 4289 1684
imp 4290 89
imp 4291 89
imp 4250 4292
imp 4293 89
imp 4294 89
imp 4212 4295
imp 4296 89
imp 4297 89
all 4298
imp 4299 89
imp 4300 89
all 4301
imp 4302 89
imp 4303 89
all 4304
imp 4305 89
imp 4306 89
all 4307
imp 4308 89
imp 4207 4309
imp 4310 89
imp 4202 4311
imp 4312 89
imp 3590 1332
= 2 142
imp 4315 89
all 4316
imp 4317 89
= 1478 549
imp 1374 4124
imp 4320 89
imp 4321 89
imp 4319 4322
imp 4323 89
imp 4324 89
all 4325
imp 4326 89
imp 4327 89
all 4328
imp 4329 89
imp 4330 89
all 4331
imp 4332 89
imp 4333 89
all 4334
imp 4335 89
imp 4318 4336
imp 4337 89
imp 4314 4338
imp 4339 89
= 799 0
imp 4341 89
all 4342
imp 4343 89
imp 4344 206
= 2 394
imp 4346 89
all 4347
imp 4348 89
= 1478 720
imp 1537 905
imp 4351 89
imp 4352 89
imp 2030 4353
imp 4354 89
imp 4355 89
imp 4350 4356
imp 4357 89
imp 4358 89
all 4359
imp 4360 89
imp 4361 89
all 4362
imp 4363 89
imp 4364 89
all 4365
imp 4366 89
imp 4367 89
all 4368
imp 4369 89
imp 4349 4370
imp 4371 89
imp 4345 4372
imp 4373 89
imp 4374 4178
imp 4340 4375
imp 4313 4376
all 4377
all 4378
all 4379
all 4380
all 4381
all 4382
= 1569 720
imp 4384 89
all 4385
imp 4386 89
= 592 720
imp 4388 89
all 4389
imp 4390 89
* 720 549
+ 4392 542
s 4393
+ 4394 1
* 720 394
+ 4396 142
= 4395 4397
imp 4398 89
all 4399
imp 4400 89
imp 4401 1588
+ 4397 1
= 4403 4393
imp 4404 89
all 4405
imp 4406 89
* 771 720
+ 4408 549
+ 4409 127
* 771 829
+ 4411 800
= 4410 4412
+ 3255 1249
= 184 4414
imp 4415 89
all 4416
imp 4417 89
imp 4418 795
all 4419
all 4420
s 4214
* 4422 5
s 4423
= 799 4424
imp 4425 89
all 4426
imp 4427 89
* 1 4424
+ 4429 394
= 17 4430
imp 4431 89
all 4432
imp 4433 89
imp 4434 89
imp 4428 4435
imp 4436 89
imp 4437 89
imp 4421 4438
imp 4439 89
imp 4440 89
imp 770 4441
imp 4442 89
imp 4443 89
all 4444
imp 4445 89
imp 4446 89
all 4447
imp 4448 89
* 3251 1220
+ 4450 1257
= 184 4451
imp 4452 89
all 4453
imp 4454 89
imp 4455 795
all 4456
all 4457
* 1249 771
+ 4459 829
s 4460
* 4461 5
s 4462
= 592 4463
imp 4464 89
all 4465
imp 4466 89
* 1 4463
+ 4468 142
= 17 4469
imp 4470 89
all 4471
imp 4472 89
imp 4473 89
imp 4467 4474
imp 4475 89
imp 4476 89
imp 4458 4477
imp 4478 89
imp 4479 89
imp 770 4480
imp 4481 89
imp 4482 89
all 4483
imp 4484 89
imp 4485 89
all 4486
imp 4487 89
imp 4488 1684
imp 4489 89
imp 4490 89
imp 4449 4491
imp 4492 89
imp 4493 89
imp 4413 4494
imp 4495 89
imp 4496 89
all 4497
imp 4498 89
imp 4499 89
all 4500
imp 4501 89
imp 4502 89
all 4503
imp 4504 89
imp 4505 89
all 4506
imp 4507 89
imp 4407 4508
imp 4509 89
imp 4402 4510
imp 4511 89
= 1198 394
imp 4513 89
all 4514
imp 4515 89
imp 4516 206
= 1797 549
imp 4518 89
all 4519
imp 4520 89
= 1802 829
imp 1248 1865
imp 4523 89
imp 4524 89
imp 4522 4525
imp 4526 89
imp 4527 89
all 4528
imp 4529 89
imp 4530 89
all 4531
imp 4532 89
imp 4533 89
all 4534
imp 4535 89
imp 4536 89
all 4537
imp 4538 89
imp 4521 4539
imp 4540 89
imp 4517 4541
imp 4542 89
* 800 5
+ 142 4544
* 800 1
+ 378 4546
= 4545 4547
imp 4548 89
all 4549
imp 4550 89
imp 4551 89
all 4552
imp 4553 89
imp 4543 4554
imp 1791 4555
imp 4512 4556
imp 4391 4557
imp 4387 4558
all 4559
all 4560
all 4561
all 4562
all 4563
all 4564
= 3464 1583
imp 4566 89
all 4567
imp 4568 89
imp 4569 1588
= 1590 3462
imp 4571 89
all 4572
imp 4573 89
= 1597 3479
imp 3520 1687
imp 4576 89
imp 4577 89
imp 4575 4578
imp 4579 89
imp 4580 89
all 4581
imp 4582 89
imp 4583 89
all 4584
imp 4585 89
imp 4586 89
all 4587
imp 4588 89
imp 4589 89
all 4590
imp 4591 89
imp 4574 4592
imp 4593 89
imp 4570 4594
imp 4595 89
imp 389 1332
= 143 0
imp 4598 89
all 4599
imp 4600 89
= 1718 0
imp 1827 1770
imp 4603 89
imp 4604 89
imp 4602 4605
imp 4606 89
imp 4607 89
all 4608
imp 4609 89
imp 4610 89
all 4611
imp 4612 89
imp 4613 89
all 4614
imp 4615 89
imp 4616 89
all 4617
imp 4618 89
imp 4601 4619
imp 4620 89
imp 4597 4621
imp 4622 89
imp 4623 3684
imp 4596 4624
imp 1577 4625
imp 3456 4626
all 4627
all 4628
all 4629
all 4630
all 4631
imp 4565 4632
imp 3204 4633
all 4634
all 4635
= 3895 1220
imp 4637 89
all 4638
imp 4639 89
+ 3235 771
s 4641
+ 4642 1
= 4643 3240
imp 4644 89
all 4645
imp 4646 89
imp 4647 1588
= 3246 4641
imp 4649 89
all 4650
imp 4651 89
= 3254 4414
+ 3260 3269
= 184 4654
imp 4655 89
all 4656
imp 4657 89
imp 4658 795
all 4659
all 4660
+ 3271 3801
s 4662
* 4663 5
s 4664
= 799 4665
imp 4666 89
all 4667
imp 4668 89
* 1 4665
+ 4670 394
= 17 4671
imp 4672 89
all 4673
imp 4674 89
imp 4675 89
imp 4669 4676
imp 4677 89
imp 4678 89
imp 4661 4679
imp 4680 89
imp 4681 89
imp 770 4682
imp 4683 89
imp 4684 89
all 4685
imp 4686 89
imp 4687 89
all 4688
imp 4689 89
imp 4690 3342
imp 4691 89
imp 4692 89
imp 4653 4693
imp 4694 89
imp 4695 89
all 4696
imp 4697 89
imp 4698 89
all 4699
imp 4700 89
imp 4701 89
all 4702
imp 4703 89
imp 4704 89
all 4705
imp 4706 89
imp 4652 4707
imp 4708 89
imp 4648 4709
imp 4710 89
= 3895 142
imp 4712 89
all 4713
imp 4714 89
imp 4715 1332
= 143 771
imp 4717 89
all 4718
imp 4719 89
= 1718 1249
imp 3940 1770
imp 4722 89
imp 4723 89
imp 4721 4724
imp 4725 89
imp 4726 89
all 4727
imp 4728 89
imp 4729 89
all 4730
imp 4731 89
imp 4732 89
all 4733
imp 4734 89
imp 4735 89
all 4736
imp 4737 89
imp 4720 4738
imp 4739 89
imp 4716 4740
imp 4741 89
imp 4742 3442
imp 4711 4743
imp 3234 4744
imp 4640 4745
all 4746
all 4747
all 4748
all 4749
all 4750
= 3617 720
imp 4752 89
all 4753
imp 4754 89
= 2301 720
imp 4756 89
all 4757
imp 4758 89
+ 4392 872
s 4760
+ 4761 1
+ 4396 591
= 4762 4763
imp 4764 89
all 4765
imp 4766 89
imp 4767 1588
+ 4763 1
= 4769 4760
imp 4770 89
all 4771
imp 4772 89
+ 4408 1197
+ 4774 127
+ 4411 801
= 4775 4776
+ 3255 3481
= 184 4778
imp 4779 89
all 4780
imp 4781 89
imp 4782 795
all 4783
all 4784
+ 4213 1258
s 4786
* 4787 5
s 4788
= 799 4789
imp 4790 89
all 4791
imp 4792 89
* 1 4789
+ 4794 394
= 17 4795
imp 4796 89
all 4797
imp 4798 89
imp 4799 89
imp 4793 4800
imp 4801 89
imp 4802 89
imp 4785 4803
imp 4804 89
imp 4805 89
imp 770 4806
imp 4807 89
imp 4808 89
all 4809
imp 4810 89
imp 4811 89
all 4812
imp 4813 89
+ 4450 1258
= 184 4815
imp 4816 89
all 4817
imp 4818 89
imp 4819 795
all 4820
all 4821
+ 4459 1347
s 4823
* 4824 5
s 4825
= 592 4826
imp 4827 89
all 4828
imp 4829 89
* 1 4826
+ 4831 142
= 17 4832
imp 4833 89
all 4834
imp 4835 89
imp 4836 89
imp 4830 4837
imp 4838 89
imp 4839 89
imp 4822 4840
imp 4841 89
imp 4842 89
imp 770 4843
imp 4844 89
imp 4845 89
all 4846
imp 4847 89
imp 4848 89
all 4849
imp 4850 89
imp 4851 1684
imp 4852 89
imp 4853 89
imp 4814 4854
imp 4855 89
imp 4856 89
imp 4777 4857
imp 4858 89
imp 4859 89
all 4860
imp 4861 89
imp 4862 89
all 4863
imp 4864 89
imp 4865 89
all 4866
imp 4867 89
imp 4868 89
all 4869
imp 4870 89
imp 4773 4871
imp 4872 89
imp 4768 4873
imp 4874 89
= 3617 591
imp 4876 89
all 4877
imp 4878 89
imp 4879 1332
= 592 872
imp 4881 89
all 4882
imp 4883 89
= 2061 801
imp 3662 3594
imp 4886 89
imp 4887 89
imp 4885 4888
imp 4889 89
imp 4890 89
all 4891
imp 4892 89
imp 4893 89
all 4894
imp 4895 89
imp 4896 89
all 4897
imp 4898 89
imp 4899 89
all 4900
imp 4901 89
imp 4884 4902
imp 4903 89
imp 4880 4904
imp 4905 89
imp 4906 4555
imp 4875 4907
imp 4759 4908
imp 4755 4909
imp 4751 4910
all 4911
all 4912
all 4913
all 4914
all 4915
all 4916
all 4917
all 4918
+ 1347 1
= 4920 1257
imp 4921 89
all 4922
imp 4923 89
+ 4223 1
= 4925 3775
imp 4926 89
all 4927
imp 4928 89
imp 4929 1588
= 3781 4222
imp 4931 89
all 4932
imp 4933 89
+ 3789 1220
= 3788 4935
+ 3792 3270
= 184 4937
imp 4938 89
all 4939
imp 4940 89
imp 4941 795
all 4942
all 4943
+ 3802 3251
s 4945
* 4946 5
s 4947
= 799 4948
imp 4949 89
all 4950
imp 4951 89
* 1 4948
+ 4953 394
= 17 4954
imp 4955 89
all 4956
imp 4957 89
imp 4958 89
imp 4952 4959
imp 4960 89
imp 4961 89
imp 4944 4962
imp 4963 89
imp 4964 89
imp 770 4965
imp 4966 89
imp 4967 89
all 4968
imp 4969 89
imp 4970 89
all 4971
imp 4972 89
imp 4973 3873
imp 4974 89
imp 4975 89
imp 4936 4976
imp 4977 89
imp 4978 89
all 4979
imp 4980 89
imp 4981 89
all 4982
imp 4983 89
imp 4984 89
all 4985
imp 4986 89
imp 4987 89
all 4988
imp 4989 89
imp 4934 4990
imp 4991 89
imp 4930 4992
imp 4993 89
= 4920 142
imp 4995 89
all 4996
imp 4997 89
imp 4998 1332
= 143 829
imp 5000 89
all 5001
imp 5002 89
= 1718 1220
= 184 3270
imp 5005 89
all 5006
imp 5007 89
imp 5008 795
all 5009
all 5010
s 3251
* 5012 5
s 5013
= 799 5014
imp 5015 89
all 5016
imp 5017 89
* 1 5014
+ 5019 394
= 17 5020
imp 5021 89
all 5022
imp 5023 89
imp 5024 89
imp 5018 5025
imp 5026 89
imp 5027 89
imp 5011 5028
imp 5029 89
imp 5030 89
imp 770 5031
imp 5032 89
imp 5033 89
all 5034
imp 5035 89
imp 5036 89
all 5037
imp 5038 89
imp 5039 1770
imp 5040 89
imp 5041 89
imp 5004 5042
imp 5043 89
imp 5044 89
all 5045
imp 5046 89
imp 5047 89
all 5048
imp 5049 89
imp 5050 89
all 5051
imp 5052 89
imp 5053 89
all 5054
imp 5055 89
imp 5003 5056
imp 5057 89
imp 4999 5058
imp 5059 89
imp 5060 3973
imp 4994 5061
imp 3769 5062
imp 4924 5063
all 5064
all 5065
all 5066
all 5067
all 5068
= 2123 549
imp 5070 89
all 5071
imp 5072 89
+ 3699 593
s 5074
+ 5075 1
* 549 591
+ 5077 0
= 5076 5078
imp 5079 89
all 5080
imp 5081 89
imp 5082 1588
+ 5078 1
= 5084 5074
imp 5085 89
all 5086
imp 5087 89
* 829 1197
+ 5089 0
+ 5090 127
* 829 800
+ 5092 837
= 5091 5093
+ 3789 1221
= 184 5095
imp 5096 89
all 5097
imp 5098 89
imp 5099 795
all 5100
all 5101
+ 3235 1835
s 5103
* 5104 5
s 5105
= 799 5106
imp 5107 89
all 5108
imp 5109 89
* 1 5106
+ 5111 394
= 17 5112
imp 5113 89
all 5114
imp 5115 89
imp 5116 89
imp 5110 5117
imp 5118 89
imp 5119 89
imp 5102 5120
imp 5121 89
imp 5122 89
imp 770 5123
imp 5124 89
imp 5125 89
all 5126
imp 5127 89
imp 5128 89
all 5129
imp 5130 89
* 1212 1258
+ 5132 0
= 184 5133
imp 5134 89
all 5135
imp 5136 89
imp 5137 795
all 5138
all 5139
* 1220 1347
+ 5141 0
s 5142
* 5143 5
s 5144
= 592 5145
imp 5146 89
all 5147
imp 5148 89
* 1 5145
+ 5150 142
= 17 5151
imp 5152 89
all 5153
imp 5154 89
imp 5155 89
imp 5149 5156
imp 5157 89
imp 5158 89
imp 5140 5159
imp 5160 89
imp 5161 89
imp 770 5162
imp 5163 89
imp 5164 89
all 5165
imp 5166 89
imp 5167 89
all 5168
imp 5169 89
imp 5170 1684
imp 5171 89
imp 5172 89
imp 5131 5173
imp 5174 89
imp 5175 89
imp 5094 5176
imp 5177 89
imp 5178 89
all 5179
imp 5180 89
imp 5181 89
all 5182
imp 5183 89
imp 5184 89
all 5185
imp 5186 89
imp 5187 89
all 5188
imp 5189 89
imp 5088 5190
imp 5191 89
imp 5083 5192
imp 5193 89
= 2123 0
imp 5195 89
all 5196
imp 5197 89
imp 5198 1332
= 2 593
imp 5200 89
all 5201
imp 5202 89
= 1478 837
imp 2164 4124
imp 5205 89
imp 5206 89
imp 5204 5207
imp 5208 89
imp 5209 89
all 5210
imp 5211 89
imp 5212 89
all 5213
imp 5214 89
imp 5215 89
all 5216
imp 5217 89
imp 5218 89
all 5219
imp 5220 89
imp 5203 5221
imp 5222 89
imp 5199 5223
imp 5224 89
= 1569 591
imp 5226 89
all 5227
imp 5228 89
imp 5229 206
= 592 542
imp 5231 89
all 5232
imp 5233 89
= 2061 800
imp 1743 2100
imp 5236 89
imp 5237 89
imp 5235 5238
imp 5239 89
imp 5240 89
all 5241
imp 5242 89
imp 5243 89
all 5244
imp 5245 89
imp 5246 89
all 5247
imp 5248 89
imp 5249 89
all 5250
imp 5251 89
imp 5234 5252
imp 5253 89
imp 5230 5254
imp 5255 89
imp 5256 1897
imp 5225 5257
imp 5194 5258
imp 3456 5259
imp 5073 5260
imp 5069 5261
imp 3226 5262
all 5263
all 5264
all 5265
all 5266
all 5267
all 5268
all 5269
= 4762 4397
imp 5271 89
all 5272
imp 5273 89
imp 5274 1588
= 4403 4760
imp 5276 89
all 5277
imp 5278 89
= 4410 4776
imp 4814 4491
imp 5281 89
imp 5282 89
imp 5280 5283
imp 5284 89
imp 5285 89
all 5286
imp 5287 89
imp 5288 89
all 5289
imp 5290 89
imp 5291 89
all 5292
imp 5293 89
imp 5294 89
all 5295
imp 5296 89
imp 5279 5297
imp 5298 89
imp 5275 5299
imp 5300 89
= 3617 142
imp 5302 89
all 5303
imp 5304 89
imp 5305 1332
= 143 872
imp 5307 89
all 5308
imp 5309 89
= 1718 801
imp 3662 1770
imp 5312 89
imp 5313 89
imp 5311 5314
imp 5315 89
imp 5316 89
all 5317
imp 5318 89
imp 5319 89
all 5320
imp 5321 89
imp 5322 89
all 5323
imp 5324 89
imp 5325 89
all 5326
imp 5327 89
imp 5310 5328
imp 5329 89
imp 5306 5330
imp 5331 89
imp 5332 4555
imp 5301 5333
imp 4391 5334
imp 4755 5335
all 5336
all 5337
all 5338
all 5339
all 5340
imp 4564 5341
imp 3151 5342
all 5343
all 5344
all 5345
all 4565
imp 2975 5347
all 5348
hyp
mp 746 5350 5350
mp 5349 5351 5350
intro 5352
intro 5353
* 720 1197
+ 5355 542
s 5356
+ 5357 1
= 5358 4397
imp 5359 89
all 5360
imp 5361 89
imp 5362 1588
= 4403 5356
imp 5364 89
all 5365
imp 5366 89
* 771 1347
+ 5368 800
= 4410 5369
s 1212
* 3251 5371
+ 5372 1249
= 184 5373
imp 5374 89
all 5375
imp 5376 89
imp 5377 795
all 5378
all 5379
+ 4010 1257
s 5381
* 5382 5
s 5383
= 799 5384
imp 5385 89
all 5386
imp 5387 89
* 1 5384
+ 5389 394
= 17 5390
imp 5391 89
all 5392
imp 5393 89
imp 5394 89
imp 5388 5395
imp 5396 89
imp 5397 89
imp 5380 5398
imp 5399 89
imp 5400 89
imp 770 5401
imp 5402 89
imp 5403 89
all 5404
imp 5405 89
imp 5406 89
all 5407
imp 5408 89
imp 5409 4491
imp 5410 89
imp 5411 89
imp 5370 5412
imp 5413 89
imp 5414 89
all 5415
imp 5416 89
imp 5417 89
all 5418
imp 5419 89
imp 5420 89
all 5421
imp 5422 89
imp 5423 89
all 5424
imp 5425 89
imp 5367 5426
imp 5427 89
imp 5363 5428
imp 5429 89
s 1197
+ 5431 1
= 5432 394
imp 5433 89
all 5434
imp 5435 89
imp 5436 206
= 1797 1197
imp 5438 89
all 5439
imp 5440 89
= 1802 1347
= 184 5371
imp 5443 89
all 5444
imp 5445 89
imp 5446 795
all 5447
all 5448
s 1221
* 5450 5
s 5451
= 799 5452
imp 5453 89
all 5454
imp 5455 89
* 1 5452
+ 5457 394
= 17 5458
imp 5459 89
all 5460
imp 5461 89
imp 5462 89
imp 5456 5463
imp 5464 89
imp 5465 89
imp 5449 5466
imp 5467 89
imp 5468 89
imp 770 5469
imp 5470 89
imp 5471 89
all 5472
imp 5473 89
imp 5474 89
all 5475
imp 5476 89
imp 5477 1865
imp 5478 89
imp 5479 89
imp 5442 5480
imp 5481 89
imp 5482 89
all 5483
imp 5484 89
imp 5485 89
all 5486
imp 5487 89
imp 5488 89
all 5489
imp 5490 89
imp 5491 89
all 5492
imp 5493 89
imp 5441 5494
imp 5495 89
imp 5437 5496
imp 5497 89
imp 5498 4554
imp 1791 5499
imp 5430 5500
imp 4391 5501
imp 4387 5502
all 5503
all 5504
all 5505
all 5506
all 5507
all 5508
imp 4565 5509
all 5510
ind 4565
= 1198 720
imp 5513 89
all 5514
imp 5515 89
= 799 720
imp 5517 89
all 5518
imp 5519 89
* 720 0
+ 5521 549
s 5522
+ 5523 1
* 720 542
+ 5525 394
= 5524 5526
imp 5527 89
all 5528
imp 5529 89
imp 5530 2800
+ 5526 1
= 5532 5522
imp 5533 89
all 5534
imp 5535 89
* 771 800
+ 5537 720
+ 5538 127
* 771 0
+ 5540 829
= 5539 5541
* 3251 0
+ 5543 1212
= 184 5544
imp 5545 89
all 5546
imp 5547 89
imp 5548 795
all 5549
all 5550
+ 4251 1220
s 5552
* 5553 5
s 5554
= 799 5555
imp 5556 89
all 5557
imp 5558 89
* 1 5555
+ 5560 394
= 17 5561
imp 5562 89
all 5563
imp 5564 89
imp 5565 89
imp 5559 5566
imp 5567 89
imp 5568 89
imp 5551 5569
imp 5570 89
imp 5571 89
imp 770 5572
imp 5573 89
imp 5574 89
all 5575
imp 5576 89
imp 5577 89
all 5578
imp 5579 89
* 3251 1249
+ 5581 1220
= 184 5582
imp 5583 89
all 5584
imp 5585 89
imp 5586 795
all 5587
all 5588
* 1249 1257
+ 5590 771
s 5591
* 5592 5
s 5593
= 592 5594
imp 5595 89
all 5596
imp 5597 89
* 1 5594
+ 5599 142
= 17 5600
imp 5601 89
all 5602
imp 5603 89
imp 5604 89
imp 5598 5605
imp 5606 89
imp 5607 89
imp 5589 5608
imp 5609 89
imp 5610 89
imp 770 5611
imp 5612 89
imp 5613 89
all 5614
imp 5615 89
imp 5616 89
all 5617
imp 5618 89
* 59 549
= 5620 17
imp 5621 89
imp 899 5622
imp 5623 89
imp 5624 89
imp 5619 5625
imp 5626 89
imp 5627 89
imp 5580 5628
imp 5629 89
imp 5630 89
imp 5542 5631
imp 5632 89
imp 5633 89
all 5634
imp 5635 89
imp 5636 89
all 5637
imp 5638 89
imp 5639 89
all 5640
imp 5641 89
imp 5642 89
all 5643
imp 5644 89
imp 5536 5645
imp 5646 89
imp 5531 5647
imp 5648 89
imp 4516 1588
imp 1862 1684
imp 5651 89
imp 5652 89
imp 1248 5653
imp 5654 89
imp 5655 89
imp 4522 5656
imp 5657 89
imp 5658 89
all 5659
imp 5660 89
imp 5661 89
all 5662
imp 5663 89
imp 5664 89
all 5665
imp 5666 89
imp 5667 89
all 5668
imp 5669 89
imp 4521 5670
imp 5671 89
imp 5650 5672
imp 5673 89
imp 3987 206
= 1205 0
imp 5676 89
all 5677
imp 5678 89
= 1210 0
imp 1285 905
imp 5681 89
imp 5682 89
imp 1827 5683
imp 5684 89
imp 5685 89
imp 5680 5686
imp 5687 89
imp 5688 89
all 5689
imp 5690 89
imp 5691 89
all 5692
imp 5693 89
imp 5694 89
all 5695
imp 5696 89
imp 5697 89
all 5698
imp 5699 89
imp 5679 5700
imp 5701 89
imp 5675 5702
imp 5703 89
+ 394 4544
+ 161 4546
= 5705 5706
imp 5707 89
all 5708
imp 5709 89
imp 5710 89
all 5711
imp 5712 89
imp 5704 5713
imp 5674 5714
imp 5649 5715
imp 5520 5716
imp 5516 5717
+ 837 1
= 5719 800
imp 5720 89
all 5721
imp 5722 89
= 1569 800
imp 5724 89
all 5725
imp 5726 89
+ 4208 720
s 5728
+ 5729 1
* 800 549
+ 5731 542
= 5730 5732
imp 5733 89
all 5734
imp 5735 89
imp 5736 1203
+ 5732 1
= 5738 5728
imp 5739 89
all 5740
imp 5741 89
* 1257 829
+ 5743 800
+ 5744 127
+ 4260 771
= 5745 5746
* 3801 0
+ 5748 3251
= 184 5749
imp 5750 89
all 5751
imp 5752 89
imp 5753 795
all 5754
all 5755
s 1602
* 5757 5
s 5758
= 799 5759
imp 5760 89
all 5761
imp 5762 89
* 1 5759
+ 5764 394
= 17 5765
imp 5766 89
all 5767
imp 5768 89
imp 5769 89
imp 5763 5770
imp 5771 89
imp 5772 89
imp 5756 5773
imp 5774 89
imp 5775 89
imp 770 5776
imp 5777 89
imp 5778 89
all 5779
imp 5780 89
imp 5781 89
all 5782
imp 5783 89
* 3801 1212
+ 5785 1249
= 184 5786
imp 5787 89
all 5788
imp 5789 89
imp 5790 795
all 5791
all 5792
s 1641
* 5794 5
s 5795
= 592 5796
imp 5797 89
all 5798
imp 5799 89
* 1 5796
+ 5801 142
= 17 5802
imp 5803 89
all 5804
imp 5805 89
imp 5806 89
imp 5800 5807
imp 5808 89
imp 5809 89
imp 5793 5810
imp 5811 89
imp 5812 89
imp 770 5813
imp 5814 89
imp 5815 89
all 5816
imp 5817 89
imp 5818 89
all 5819
imp 5820 89
imp 5821 1291
imp 5822 89
imp 5823 89
imp 5784 5824
imp 5825 89
imp 5826 89
imp 5747 5827
imp 5828 89
imp 5829 89
all 5830
imp 5831 89
imp 5832 89
all 5833
imp 5834 89
imp 5835 89
all 5836
imp 5837 89
imp 5838 89
all 5839
imp 5840 89
imp 5742 5841
imp 5842 89
imp 5737 5843
imp 5844 89
= 5719 542
imp 5846 89
all 5847
imp 5848 89
imp 5849 1332
= 1205 720
imp 5851 89
all 5852
imp 5853 89
= 1210 771
= 184 3251
imp 5856 89
all 5857
imp 5858 89
imp 5859 795
all 5860
all 5861
* 3481 5
s 5863
= 799 5864
imp 5865 89
all 5866
imp 5867 89
* 1 5864
+ 5869 394
= 17 5870
imp 5871 89
all 5872
imp 5873 89
imp 5874 89
imp 5868 5875
imp 5876 89
imp 5877 89
imp 5862 5878
imp 5879 89
imp 5880 89
imp 770 5881
imp 5882 89
imp 5883 89
all 5884
imp 5885 89
imp 5886 89
all 5887
imp 5888 89
imp 1285 1404
imp 5890 89
imp 5891 89
imp 5889 5892
imp 5893 89
imp 5894 89
imp 5855 5895
imp 5896 89
imp 5897 89
all 5898
imp 5899 89
imp 5900 89
all 5901
imp 5902 89
imp 5903 89
all 5904
imp 5905 89
imp 5906 89
all 5907
imp 5908 89
imp 5854 5909
imp 5910 89
imp 5850 5911
imp 5912 89
imp 3456 206
+ 549 1
= 5915 0
imp 5916 89
all 5917
imp 5918 89
+ 829 127
= 5920 0
= 592 1223
imp 5922 89
all 5923
imp 5924 89
+ 1228 142
= 17 5926
imp 5927 89
all 5928
imp 5929 89
imp 5930 89
imp 5925 5931
imp 5932 89
imp 5933 89
imp 1219 5934
imp 5935 89
imp 5936 89
imp 770 5937
imp 5938 89
imp 5939 89
all 5940
imp 5941 89
imp 5942 89
all 5943
imp 5944 89
imp 5945 905
imp 5946 89
imp 5947 89
imp 1827 5948
imp 5949 89
imp 5950 89
imp 5921 5951
imp 5952 89
imp 5953 89
all 5954
imp 5955 89
imp 5956 89
all 5957
imp 5958 89
imp 5959 89
all 5960
imp 5961 89
imp 5962 89
all 5963
imp 5964 89
imp 5919 5965
imp 5966 89
imp 5914 5967
imp 5968 89
* 829 5
+ 542 5970
* 829 1
+ 378 5972
= 5971 5973
imp 5974 89
all 5975
imp 5976 89
imp 5977 89
all 5978
imp 5979 89
imp 5969 5980
imp 5913 5981
imp 5845 5982
imp 5727 5983
imp 5723 5984
all 5985
+ 801 1
= 5987 829
imp 5988 89
all 5989
imp 5990 89
= 1198 829
imp 5992 89
all 5993
imp 5994 89
s 1599
+ 5996 1
= 5997 1596
imp 5998 89
all 5999
imp 6000 89
imp 6001 1588
+ 1596 1
= 6003 1599
imp 6004 89
all 6005
imp 6006 89
+ 1650 127
= 6008 1611
* 3270 0
+ 6010 3801
= 184 6011
imp 6012 89
all 6013
imp 6014 89
imp 6015 795
all 6016
all 6017
s 5544
* 6019 5
s 6020
= 799 6021
imp 6022 89
all 6023
imp 6024 89
* 1 6021
+ 6026 394
= 17 6027
imp 6028 89
all 6029
imp 6030 89
imp 6031 89
imp 6025 6032
imp 6033 89
imp 6034 89
imp 6018 6035
imp 6036 89
imp 6037 89
imp 770 6038
imp 6039 89
imp 6040 89
all 6041
imp 6042 89
imp 6043 89
all 6044
imp 6045 89
* 3270 3251
+ 6047 1212
= 184 6048
imp 6049 89
all 6050
imp 6051 89
imp 6052 795
all 6053
all 6054
s 5582
* 6056 5
s 6057
= 592 6058
imp 6059 89
all 6060
imp 6061 89
* 1 6058
+ 6063 142
= 17 6064
imp 6065 89
all 6066
imp 6067 89
imp 6068 89
imp 6062 6069
imp 6070 89
imp 6071 89
imp 6055 6072
imp 6073 89
imp 6074 89
imp 770 6075
imp 6076 89
imp 6077 89
all 6078
imp 6079 89
imp 6080 89
all 6081
imp 6082 89
imp 6083 1684
imp 6084 89
imp 6085 89
imp 6046 6086
imp 6087 89
imp 6088 89
imp 6009 6089
imp 6090 89
imp 6091 89
all 6092
imp 6093 89
imp 6094 89
all 6095
imp 6096 89
imp 6097 89
all 6098
imp 6099 89
imp 6100 89
all 6101
imp 6102 89
imp 6007 6103
imp 6104 89
imp 6002 6105
imp 6106 89
= 5987 549
imp 6108 89
all 6109
imp 6110 89
imp 6111 1332
= 5915 800
imp 6113 89
all 6114
imp 6115 89
= 5920 1257
= 184 3801
imp 6118 89
all 6119
imp 6120 89
imp 6121 795
all 6122
all 6123
* 5371 5
s 6125
= 799 6126
imp 6127 89
all 6128
imp 6129 89
* 1 6126
+ 6131 394
= 17 6132
imp 6133 89
all 6134
imp 6135 89
imp 6136 89
imp 6130 6137
imp 6138 89
imp 6139 89
imp 6124 6140
imp 6141 89
imp 6142 89
imp 770 6143
imp 6144 89
imp 6145 89
all 6146
imp 6147 89
imp 6148 89
all 6149
imp 6150 89
imp 5945 1404
imp 6152 89
imp 6153 89
imp 6151 6154
imp 6155 89
imp 6156 89
imp 6117 6157
imp 6158 89
imp 6159 89
all 6160
imp 6161 89
imp 6162 89
all 6163
imp 6164 89
imp 6165 89
all 6166
imp 6167 89
imp 6168 89
all 6169
imp 6170 89
imp 6116 6171
imp 6172 89
imp 6112 6173
imp 6174 89
= 246 720
imp 6176 89
all 6177
imp 6178 89
imp 6179 206
+ 720 1
= 6181 0
imp 6182 89
all 6183
imp 6184 89
+ 771 127
= 6186 0
= 592 5864
imp 6188 89
all 6189
imp 6190 89
+ 5869 142
= 17 6192
imp 6193 89
all 6194
imp 6195 89
imp 6196 89
imp 6191 6197
imp 6198 89
imp 6199 89
imp 5862 6200
imp 6201 89
imp 6202 89
imp 770 6203
imp 6204 89
imp 6205 89
all 6206
imp 6207 89
imp 6208 89
all 6209
imp 6210 89
imp 6211 905
imp 6212 89
imp 6213 89
imp 1827 6214
imp 6215 89
imp 6216 89
imp 6187 6217
imp 6218 89
imp 6219 89
all 6220
imp 6221 89
imp 6222 89
all 6223
imp 6224 89
imp 6225 89
all 6226
imp 6227 89
imp 6228 89
all 6229
imp 6230 89
imp 6185 6231
imp 6232 89
imp 6180 6233
imp 6234 89
+ 142 3702
= 6236 3715
imp 6237 89
all 6238
imp 6239 89
imp 6240 89
all 6241
imp 6242 89
imp 6235 6243
imp 6175 6244
imp 6107 6245
imp 5995 6246
imp 5991 6247
all 6248
all 6249
= 4920 771
imp 6251 89
all 6252
imp 6253 89
= 592 771
imp 6255 89
all 6256
imp 6257 89
s 5541
+ 6259 1
+ 5537 142
= 6260 6261
imp 6262 89
all 6263
imp 6264 89
imp 6265 1588
+ 6261 1
= 6267 5541
imp 6268 89
all 6269
imp 6270 89
+ 5590 549
+ 6272 127
= 6273 5552
* 3269 0
+ 6275 3270
= 184 6276
imp 6277 89
all 6278
imp 6279 89
imp 6280 795
all 6281
all 6282
s 5749
* 6284 5
s 6285
= 799 6286
imp 6287 89
all 6288
imp 6289 89
* 1 6286
+ 6291 394
= 17 6292
imp 6293 89
all 6294
imp 6295 89
imp 6296 89
imp 6290 6297
imp 6298 89
imp 6299 89
imp 6283 6300
imp 6301 89
imp 6302 89
imp 770 6303
imp 6304 89
imp 6305 89
all 6306
imp 6307 89
imp 6308 89
all 6309
imp 6310 89
* 3269 3801
+ 6312 1257
= 184 6313
imp 6314 89
all 6315
imp 6316 89
imp 6317 795
all 6318
all 6319
+ 5785 829
s 6321
* 6322 5
s 6323
= 592 6324
imp 6325 89
all 6326
imp 6327 89
* 1 6324
+ 6329 142
= 17 6330
imp 6331 89
all 6332
imp 6333 89
imp 6334 89
imp 6328 6335
imp 6336 89
imp 6337 89
imp 6320 6338
imp 6339 89
imp 6340 89
imp 770 6341
imp 6342 89
imp 6343 89
all 6344
imp 6345 89
imp 6346 89
all 6347
imp 6348 89
imp 6349 1684
imp 6350 89
imp 6351 89
imp 6311 6352
imp 6353 89
imp 6354 89
imp 6274 6355
imp 6356 89
imp 6357 89
all 6358
imp 6359 89
imp 6360 89
all 6361
imp 6362 89
imp 6363 89
all 6364
imp 6365 89
imp 6366 89
all 6367
imp 6368 89
imp 6271 6369
imp 6370 89
imp 6266 6371
imp 6372 89
= 246 800
imp 6374 89
all 6375
imp 6376 89
imp 6377 206
+ 800 1
= 6379 0
imp 6380 89
all 6381
imp 6382 89
+ 1257 127
= 6384 0
= 592 6126
imp 6386 89
all 6387
imp 6388 89
+ 6131 142
= 17 6390
imp 6391 89
all 6392
imp 6393 89
imp 6394 89
imp 6389 6395
imp 6396 89
imp 6397 89
imp 6124 6398
imp 6399 89
imp 6400 89
imp 770 6401
imp 6402 89
imp 6403 89
all 6404
imp 6405 89
imp 6406 89
all 6407
imp 6408 89
imp 6409 905
imp 6410 89
imp 6411 89
imp 1827 6412
imp 6413 89
imp 6414 89
imp 6385 6415
imp 6416 89
imp 6417 89
all 6418
imp 6419 89
imp 6420 89
all 6421
imp 6422 89
imp 6423 89
all 6424
imp 6425 89
imp 6426 89
all 6427
imp 6428 89
imp 6383 6429
imp 6430 89
imp 6378 6431
imp 6432 89
* 1257 5
+ 142 6434
* 1257 1
+ 378 6436
= 6435 6437
imp 6438 89
all 6439
imp 6440 89
imp 6441 89
all 6442
imp 6443 89
imp 6433 6444
imp 5060 6445
imp 6373 6446
imp 6258 6447
imp 6254 6448
all 6449
all 6450
all 6451
= 3895 1257
imp 6453 89
all 6454
imp 6455 89
s 5746
+ 6457 1
= 6458 3775
imp 6459 89
all 6460
imp 6461 89
imp 6462 1588
= 3781 5746
imp 6464 89
all 6465
imp 6466 89
= 3788 1602
* 3259 0
+ 6469 3269
= 184 6470
imp 6471 89
all 6472
imp 6473 89
imp 6474 795
all 6475
all 6476
s 6011
* 6478 5
s 6479
= 799 6480
imp 6481 89
all 6482
imp 6483 89
* 1 6480
+ 6485 394
= 17 6486
imp 6487 89
all 6488
imp 6489 89
imp 6490 89
imp 6484 6491
imp 6492 89
imp 6493 89
imp 6477 6494
imp 6495 89
imp 6496 89
imp 770 6497
imp 6498 89
imp 6499 89
all 6500
imp 6501 89
imp 6502 89
all 6503
imp 6504 89
imp 6505 3873
imp 6506 89
imp 6507 89
imp 6468 6508
imp 6509 89
imp 6510 89
all 6511
imp 6512 89
imp 6513 89
all 6514
imp 6515 89
imp 6516 89
all 6517
imp 6518 89
imp 6519 89
all 6520
imp 6521 89
imp 6467 6522
imp 6523 89
imp 6463 6524
imp 6525 89
imp 1886 3972
imp 4742 6527
imp 6526 6528
imp 3769 6529
imp 6456 6530
all 6531
all 6532
all 6533
all 6534
+ 1610 542
s 6536
+ 6537 1
= 6538 3240
imp 6539 89
all 6540
imp 6541 89
imp 6542 1588
= 3246 6536
imp 6544 89
all 6545
imp 6546 89
+ 5543 800
= 3254 6548
* 3258 0
+ 6550 1249
= 184 6551
imp 6552 89
all 6553
imp 6554 89
imp 6555 795
all 6556
all 6557
+ 6275 1257
s 6559
* 6560 5
s 6561
= 799 6562
imp 6563 89
all 6564
imp 6565 89
* 1 6562
+ 6567 394
= 17 6568
imp 6569 89
all 6570
imp 6571 89
imp 6572 89
imp 6566 6573
imp 6574 89
imp 6575 89
imp 6558 6576
imp 6577 89
imp 6578 89
imp 770 6579
imp 6580 89
imp 6581 89
all 6582
imp 6583 89
imp 6584 89
all 6585
imp 6586 89
imp 6587 3342
imp 6588 89
imp 6589 89
imp 6549 6590
imp 6591 89
imp 6592 89
all 6593
imp 6594 89
imp 6595 89
all 6596
imp 6597 89
imp 6598 89
all 6599
imp 6600 89
imp 6601 89
all 6602
imp 6603 89
imp 6547 6604
imp 6605 89
imp 6543 6606
imp 6607 89
imp 1886 3441
imp 1791 6609
imp 6608 6610
imp 3234 6611
imp 3230 6612
all 6613
all 6614
all 6615
all 6616
all 6617
spec 1908 542 5350
spec 6618 394 6619
spec 6535 142 6620
spec 6452 127 6621
spec 6250 17 6622
spec 5986 5 6623
spec 5718 1 6624
mp 1573 6625 5350
mp 1577 6626 5350
mp 1708 6627 5350
mp 1791 6628 5350
mp 1886 6629 5350
intro 6630
intro 6631
intro 6632
intro 6633
intro 6634
gen 6635
gen 6636
gen 6637
gen 6638
gen 6639
gen 6640
mp 1908 5512 6641
+ 5355 872
s 6643
+ 6644 1
= 6645 4397
imp 6646 89
all 6647
imp 6648 89
imp 6649 1588
= 4403 6643
imp 6651 89
all 6652
imp 6653 89
+ 5368 801
= 4410 6655
+ 5372 3481
= 184 6657
imp 6658 89
all 6659
imp 6660 89
imp 6661 795
all 6662
all 6663
+ 4010 1258
s 6665
* 6666 5
s 6667
= 799 6668
imp 6669 89
all 6670
imp 6671 89
* 1 6668
+ 6673 394
= 17 6674
imp 6675 89
all 6676
imp 6677 89
imp 6678 89
imp 6672 6679
imp 6680 89
imp 6681 89
imp 6664 6682
imp 6683 89
imp 6684 89
imp 770 6685
imp 6686 89
imp 6687 89
all 6688
imp 6689 89
imp 6690 89
all 6691
imp 6692 89
imp 6693 4491
imp 6694 89
imp 6695 89
imp 6656 6696
imp 6697 89
imp 6698 89
all 6699
imp 6700 89
imp 6701 89
all 6702
imp 6703 89
imp 6704 89
all 6705
imp 6706 89
imp 6707 89
all 6708
imp 6709 89
imp 6654 6710
imp 6711 89
imp 6650 6712
imp 6713 89
imp 5332 5499
imp 6714 6715
imp 4391 6716
imp 4755 6717
all 6718
all 6719
all 6720
all 6721
all 6722
imp 5508 6723
all 6724
ind 5508
= 592 800
imp 6727 89
all 6728
imp 6729 89
s 5732
+ 6731 1
* 800 394
+ 6733 142
= 6732 6734
imp 6735 89
all 6736
imp 6737 89
imp 6738 1588
+ 6734 1
= 6740 5732
imp 6741 89
all 6742
imp 6743 89
* 1257 720
+ 6745 549
+ 6746 127
= 6747 5744
= 799 5796
imp 6749 89
all 6750
imp 6751 89
+ 5801 394
= 17 6753
imp 6754 89
all 6755
imp 6756 89
imp 6757 89
imp 6752 6758
imp 6759 89
imp 6760 89
imp 5793 6761
imp 6762 89
imp 6763 89
imp 770 6764
imp 6765 89
imp 6766 89
all 6767
imp 6768 89
imp 6769 89
all 6770
imp 6771 89
* 3801 1220
+ 6773 1257
= 184 6774
imp 6775 89
all 6776
imp 6777 89
imp 6778 795
all 6779
all 6780
* 1212 771
+ 6782 829
s 6783
* 6784 5
s 6785
= 592 6786
imp 6787 89
all 6788
imp 6789 89
* 1 6786
+ 6791 142
= 17 6792
imp 6793 89
all 6794
imp 6795 89
imp 6796 89
imp 6790 6797
imp 6798 89
imp 6799 89
imp 6781 6800
imp 6801 89
imp 6802 89
imp 770 6803
imp 6804 89
imp 6805 89
all 6806
imp 6807 89
imp 6808 89
all 6809
imp 6810 89
imp 6811 1684
imp 6812 89
imp 6813 89
imp 6772 6814
imp 6815 89
imp 6816 89
imp 6748 6817
imp 6818 89
imp 6819 89
all 6820
imp 6821 89
imp 6822 89
all 6823
imp 6824 89
imp 6825 89
all 6826
imp 6827 89
imp 6828 89
all 6829
imp 6830 89
imp 6744 6831
imp 6832 89
imp 6739 6833
imp 6834 89
+ 142 5970
= 6836 5973
imp 6837 89
all 6838
imp 6839 89
imp 6840 89
all 6841
imp 6842 89
imp 4543 6843
imp 1791 6844
imp 6835 6845
imp 6730 6846
imp 5727 6847
all 6848
all 6849
all 6850
all 6851
all 6852
all 6853
* 720 872
+ 6855 0
s 6856
+ 6857 1
= 6858 4397
imp 6859 89
all 6860
imp 6861 89
imp 6862 1588
= 4403 6856
imp 6864 89
all 6865
imp 6866 89
* 771 801
+ 6868 0
= 4410 6869
* 3251 3481
+ 6871 0
= 184 6872
imp 6873 89
all 6874
imp 6875 89
imp 6876 795
all 6877
all 6878
s 4050
* 6880 5
s 6881
= 799 6882
imp 6883 89
all 6884
imp 6885 89
* 1 6882
+ 6887 394
= 17 6888
imp 6889 89
all 6890
imp 6891 89
imp 6892 89
imp 6886 6893
imp 6894 89
imp 6895 89
imp 6879 6896
imp 6897 89
imp 6898 89
imp 770 6899
imp 6900 89
imp 6901 89
all 6902
imp 6903 89
imp 6904 89
all 6905
imp 6906 89
imp 6907 4491
imp 6908 89
imp 6909 89
imp 6870 6910
imp 6911 89
imp 6912 89
all 6913
imp 6914 89
imp 6915 89
all 6916
imp 6917 89
imp 6918 89
all 6919
imp 6920 89
imp 6921 89
all 6922
imp 6923 89
imp 6867 6924
imp 6925 89
imp 6863 6926
imp 6927 89
imp 3683 4554
imp 4623 6929
imp 6928 6930
imp 4391 6931
imp 6179 6932
all 6933
all 6934
all 6935
all 6936
all 6937
imp 6854 6938
imp 3151 6939
spec 4635 5 5350
spec 6940 1 6941
mp 3204 6942 5350
mp 4565 6943 5350
mp 4632 6726 6944
= 755 142
imp 6946 89
all 6947
imp 6948 89
= 1 142
imp 2968 6950
imp 398 6951
all 6952
imp 6953 89
imp 6949 6954
imp 6955 89
+ 4007 542
s 6957
+ 6958 1
= 6959 6734
imp 6960 89
all 6961
imp 6962 89
imp 6963 1588
= 6740 6957
imp 6965 89
all 6966
imp 6967 89
+ 4019 800
= 6747 6969
* 3801 5012
+ 6971 1249
= 184 6972
imp 6973 89
all 6974
imp 6975 89
imp 6976 795
all 6977
all 6978
+ 3482 1257
s 6980
* 6981 5
s 6982
= 799 6983
imp 6984 89
all 6985
imp 6986 89
* 1 6983
+ 6988 394
= 17 6989
imp 6990 89
all 6991
imp 6992 89
imp 6993 89
imp 6987 6994
imp 6995 89
imp 6996 89
imp 6979 6997
imp 6998 89
imp 6999 89
imp 770 7000
imp 7001 89
imp 7002 89
all 7003
imp 7004 89
imp 7005 89
all 7006
imp 7007 89
imp 7008 6814
imp 7009 89
imp 7010 89
imp 6970 7011
imp 7012 89
imp 7013 89
all 7014
imp 7015 89
imp 7016 89
all 7017
imp 7018 89
imp 7019 89
all 7020
imp 7021 89
imp 7022 89
all 7023
imp 7024 89
imp 6968 7025
imp 7026 89
imp 6964 7027
imp 7028 89
s 837
+ 7030 1
= 7031 394
imp 7032 89
all 7033
imp 7034 89
imp 7035 206
= 1797 837
imp 7037 89
all 7038
imp 7039 89
= 1802 1835
= 184 5012
imp 7042 89
all 7043
imp 7044 89
imp 7045 795
all 7046
all 7047
s 3481
* 7049 5
s 7050
= 799 7051
imp 7052 89
all 7053
imp 7054 89
* 1 7051
+ 7056 394
= 17 7057
imp 7058 89
all 7059
imp 7060 89
imp 7061 89
imp 7055 7062
imp 7063 89
imp 7064 89
imp 7048 7065
imp 7066 89
imp 7067 89
imp 770 7068
imp 7069 89
imp 7070 89
all 7071
imp 7072 89
imp 7073 89
all 7074
imp 7075 89
imp 7076 1865
imp 7077 89
imp 7078 89
imp 7041 7079
imp 7080 89
imp 7081 89
all 7082
imp 7083 89
imp 7084 89
all 7085
imp 7086 89
imp 7087 89
all 7088
imp 7089 89
imp 7090 89
all 7091
imp 7092 89
imp 7040 7093
imp 7094 89
imp 7036 7095
imp 7096 89
imp 7097 6843
imp 1791 7098
imp 7029 7099
imp 6730 7100
imp 5727 7101
all 7102
all 7103
all 7104
all 7105
all 7106
= 3617 800
imp 7108 89
all 7109
imp 7110 89
+ 4007 872
s 7112
+ 7113 1
= 7114 6734
imp 7115 89
all 7116
imp 7117 89
imp 7118 1588
= 6740 7112
imp 7120 89
all 7121
imp 7122 89
+ 4019 801
= 6747 7124
+ 6971 3481
= 184 7126
imp 7127 89
all 7128
imp 7129 89
imp 7130 795
all 7131
all 7132
+ 3482 1258
s 7134
* 7135 5
s 7136
= 799 7137
imp 7138 89
all 7139
imp 7140 89
* 1 7137
+ 7142 394
= 17 7143
imp 7144 89
all 7145
imp 7146 89
imp 7147 89
imp 7141 7148
imp 7149 89
imp 7150 89
imp 7133 7151
imp 7152 89
imp 7153 89
imp 770 7154
imp 7155 89
imp 7156 89
all 7157
imp 7158 89
imp 7159 89
all 7160
imp 7161 89
imp 7162 6814
imp 7163 89
imp 7164 89
imp 7125 7165
imp 7166 89
imp 7167 89
all 7168
imp 7169 89
imp 7170 89
all 7171
imp 7172 89
imp 7173 89
all 7174
imp 7175 89
imp 7176 89
all 7177
imp 7178 89
imp 7123 7179
imp 7180 89
imp 7119 7181
imp 7182 89
imp 5332 7098
imp 7183 7184
imp 6730 7185
imp 7111 7186
all 7187
all 7188
all 7189
all 7190
all 7191
imp 7107 7192
imp 6956 7193
= 1569 829
imp 7195 89
all 7196
imp 7197 89
= 592 829
imp 7199 89
all 7200
imp 7201 89
* 829 549
+ 7203 542
s 7204
+ 7205 1
* 829 394
+ 7207 142
= 7206 7208
imp 7209 89
all 7210
imp 7211 89
imp 7212 1588
+ 7208 1
= 7214 7204
imp 7215 89
all 7216
imp 7217 89
* 1220 720
+ 7219 549
+ 7220 127
* 1220 829
+ 7222 800
= 7221 7223
* 3270 1212
+ 7225 1249
= 184 7226
imp 7227 89
all 7228
imp 7229 89
imp 7230 795
all 7231
all 7232
s 4451
* 7234 5
s 7235
= 799 7236
imp 7237 89
all 7238
imp 7239 89
* 1 7236
+ 7241 394
= 17 7242
imp 7243 89
all 7244
imp 7245 89
imp 7246 89
imp 7240 7247
imp 7248 89
imp 7249 89
imp 7233 7250
imp 7251 89
imp 7252 89
imp 770 7253
imp 7254 89
imp 7255 89
all 7256
imp 7257 89
imp 7258 89
all 7259
imp 7260 89
* 3270 1220
+ 7262 1257
= 184 7263
imp 7264 89
all 7265
imp 7266 89
imp 7267 795
all 7268
all 7269
* 3251 771
+ 7271 829
s 7272
* 7273 5
s 7274
= 592 7275
imp 7276 89
all 7277
imp 7278 89
* 1 7275
+ 7280 142
= 17 7281
imp 7282 89
all 7283
imp 7284 89
imp 7285 89
imp 7279 7286
imp 7287 89
imp 7288 89
imp 7270 7289
imp 7290 89
imp 7291 89
imp 770 7292
imp 7293 89
imp 7294 89
all 7295
imp 7296 89
imp 7297 89
all 7298
imp 7299 89
imp 7300 1684
imp 7301 89
imp 7302 89
imp 7261 7303
imp 7304 89
imp 7305 89
imp 7224 7306
imp 7307 89
imp 7308 89
all 7309
imp 7310 89
imp 7311 89
all 7312
imp 7313 89
imp 7314 89
all 7315
imp 7316 89
imp 7317 89
all 7318
imp 7319 89
imp 7218 7320
imp 7321 89
imp 7213 7322
imp 7323 89
imp 4543 6243
imp 1791 7325
imp 7324 7326
imp 7202 7327
imp 7198 7328
all 7329
all 7330
all 7331
all 7332
all 7333
= 3617 829
imp 7335 89
all 7336
imp 7337 89
+ 7203 872
s 7339
+ 7340 1
= 7341 7208
imp 7342 89
all 7343
imp 7344 89
imp 7345 1588
= 7214 7339
imp 7347 89
all 7348
imp 7349 89
+ 7222 801
= 7221 7351
+ 7225 3481
= 184 7353
imp 7354 89
all 7355
imp 7356 89
imp 7357 795
all 7358
all 7359
s 4815
* 7361 5
s 7362
= 799 7363
imp 7364 89
all 7365
imp 7366 89
* 1 7363
+ 7368 394
= 17 7369
imp 7370 89
all 7371
imp 7372 89
imp 7373 89
imp 7367 7374
imp 7375 89
imp 7376 89
imp 7360 7377
imp 7378 89
imp 7379 89
imp 770 7380
imp 7381 89
imp 7382 89
all 7383
imp 7384 89
imp 7385 89
all 7386
imp 7387 89
imp 7388 7303
imp 7389 89
imp 7390 89
imp 7352 7391
imp 7392 89
imp 7393 89
all 7394
imp 7395 89
imp 7396 89
all 7397
imp 7398 89
imp 7399 89
all 7400
imp 7401 89
imp 7402 89
all 7403
imp 7404 89
imp 7350 7405
imp 7406 89
imp 7346 7407
imp 7408 89
imp 5332 7325
imp 7409 7410
imp 7202 7411
imp 7338 7412
all 7413
all 7414
all 7415
all 7416
all 7417
imp 7334 7418
imp 3091 7419
all 7420
spec 5345 17 5350
spec 7421 6 7422
spec 7194 1 7423
mp 3151 7424 5350
mp 5508 7425 5350
intro 7426
gen 7427
mp 6725 6945 7428
intro 7429
gen 7430
mp 5511 6642 7431
intro 7432
gen 7433
mp 5349 5354 7434
intro 7435
imp 2800 89
= 142 208
imp 7438 89
all 7439
spec 213 127 5350
mp 7437 7441 5350
+ 394 5970
+ 2747 5972
= 7443 7444
imp 7445 89
all 7446
imp 7447 89
imp 7448 89
all 7449
imp 7450 89
= 5432 6
imp 7452 89
all 7453
imp 7454 89
imp 7455 1588
= 7 1197
imp 7457 89
all 7458
imp 7459 89
+ 591 127
= 7461 1347
= 184 801
imp 7463 89
all 7464
imp 7465 89
imp 7466 795
all 7467
all 7468
* 5431 5
s 7470
= 592 7471
imp 7472 89
all 7473
imp 7474 89
* 1 7471
+ 7476 142
= 17 7477
imp 7478 89
all 7479
imp 7480 89
imp 7481 89
imp 7475 7482
imp 7483 89
imp 7484 89
imp 7469 7485
imp 7486 89
imp 7487 89
imp 770 7488
imp 7489 89
imp 7490 89
all 7491
imp 7492 89
imp 7493 89
all 7494
imp 7495 89
imp 7496 1684
imp 7497 89
imp 7498 89
imp 5477 7499
imp 7500 89
imp 7501 89
imp 7462 7502
imp 7503 89
imp 7504 89
all 7505
imp 7506 89
imp 7507 89
all 7508
imp 7509 89
imp 7510 89
all 7511
imp 7512 89
imp 7513 89
all 7514
imp 7515 89
imp 7460 7516
imp 7517 89
imp 7456 7518
imp 7519 89
+ 3724 1197
s 7521
+ 7522 1
* 800 542
+ 7524 6
= 7523 7525
imp 7526 89
all 7527
imp 7528 89
imp 7529 2800
+ 7525 1
= 7531 7521
imp 7532 89
all 7533
imp 7534 89
* 1257 800
+ 7536 591
+ 7537 127
+ 3770 1347
= 7538 7539
* 3801 3251
+ 7541 5371
= 184 7542
imp 7543 89
all 7544
imp 7545 89
imp 7546 795
all 7547
all 7548
s 5095
* 7550 5
s 7551
= 799 7552
imp 7553 89
all 7554
imp 7555 89
* 1 7552
+ 7557 394
= 17 7558
imp 7559 89
all 7560
imp 7561 89
imp 7562 89
imp 7556 7563
imp 7564 89
imp 7565 89
imp 7549 7566
imp 7567 89
imp 7568 89
imp 770 7569
imp 7570 89
imp 7571 89
all 7572
imp 7573 89
imp 7574 89
all 7575
imp 7576 89
* 3801 1249
+ 7578 801
= 184 7579
imp 7580 89
all 7581
imp 7582 89
imp 7583 795
all 7584
all 7585
* 1212 1257
+ 7587 1197
s 7588
* 7589 5
s 7590
= 592 7591
imp 7592 89
all 7593
imp 7594 89
* 1 7591
+ 7596 142
= 17 7597
imp 7598 89
all 7599
imp 7600 89
imp 7601 89
imp 7595 7602
imp 7603 89
imp 7604 89
imp 7586 7605
imp 7606 89
imp 7607 89
imp 770 7608
imp 7609 89
imp 7610 89
all 7611
imp 7612 89
imp 7613 89
all 7614
imp 7615 89
imp 7616 5625
imp 7617 89
imp 7618 89
imp 7577 7619
imp 7620 89
imp 7621 89
imp 7540 7622
imp 7623 89
imp 7624 89
all 7625
imp 7626 89
imp 7627 89
all 7628
imp 7629 89
imp 7630 89
all 7631
imp 7632 89
imp 7633 89
all 7634
imp 7635 89
imp 7535 7636
imp 7637 89
imp 7530 7638
imp 7639 89
s 6
+ 7641 1
= 7642 800
imp 7643 89
all 7644
imp 7645 89
= 5432 800
imp 7647 89
all 7648
imp 7649 89
= 3364 1249
imp 7651 89
all 7652
imp 7653 89
= 592 1249
imp 7655 89
all 7656
imp 7657 89
+ 4422 1
* 1249 394
+ 7660 142
= 7659 7661
imp 7662 89
all 7663
imp 7664 89
imp 7665 1588
+ 7661 1
= 7667 4214
imp 7668 89
all 7669
imp 7670 89
* 3801 720
+ 7672 549
+ 7673 127
+ 7541 1212
= 7674 7675
v n22
* 7677 3258
+ 7678 3259
= 184 7679
imp 7680 89
all 7681
imp 7682 89
imp 7683 795
all 7684
all 7685
s 4937
* 7687 5
s 7688
= 799 7689
imp 7690 89
all 7691
imp 7692 89
* 1 7689
+ 7694 394
= 17 7695
imp 7696 89
all 7697
imp 7698 89
imp 7699 89
imp 7693 7700
imp 7701 89
imp 7702 89
imp 7686 7703
imp 7704 89
imp 7705 89
imp 770 7706
imp 7707 89
imp 7708 89
all 7709
imp 7710 89
imp 7711 89
all 7712
imp 7713 89
* 7677 1220
+ 7715 1257
= 184 7716
imp 7717 89
all 7718
imp 7719 89
imp 7720 795
all 7721
all 7722
* 3259 771
+ 7724 829
s 7725
* 7726 5
s 7727
= 592 7728
imp 7729 89
all 7730
imp 7731 89
* 1 7728
+ 7733 142
= 17 7734
imp 7735 89
all 7736
imp 7737 89
imp 7738 89
imp 7732 7739
imp 7740 89
imp 7741 89
imp 7723 7742
imp 7743 89
imp 7744 89
imp 770 7745
imp 7746 89
imp 7747 89
all 7748
imp 7749 89
imp 7750 89
all 7751
imp 7752 89
imp 7753 1684
imp 7754 89
imp 7755 89
imp 7714 7756
imp 7757 89
imp 7758 89
imp 7676 7759
imp 7760 89
imp 7761 89
all 7762
imp 7763 89
imp 7764 89
all 7765
imp 7766 89
imp 7767 89
all 7768
imp 7769 89
imp 7770 89
all 7771
imp 7772 89
imp 7671 7773
imp 7774 89
imp 7666 7775
imp 7776 89
= 3364 142
imp 7778 89
all 7779
imp 7780 89
imp 7781 1332
= 143 1257
imp 7783 89
all 7784
imp 7785 89
= 1718 1212
imp 3409 1770
imp 7788 89
imp 7789 89
imp 7787 7790
imp 7791 89
imp 7792 89
all 7793
imp 7794 89
imp 7795 89
all 7796
imp 7797 89
imp 7798 89
all 7799
imp 7800 89
imp 7801 89
all 7802
imp 7803 89
imp 7786 7804
imp 7805 89
imp 7782 7806
imp 7807 89
+ 1221 1
= 7809 394
imp 7810 89
all 7811
imp 7812 89
imp 7813 206
= 1797 1220
imp 7815 89
all 7816
imp 7817 89
= 1802 3251
= 184 3258
imp 7820 89
all 7821
imp 7822 89
imp 7823 795
all 7824
all 7825
s 3269
* 7827 5
s 7828
= 799 7829
imp 7830 89
all 7831
imp 7832 89
* 1 7829
+ 7834 394
= 17 7835
imp 7836 89
all 7837
imp 7838 89
imp 7839 89
imp 7833 7840
imp 7841 89
imp 7842 89
imp 7826 7843
imp 7844 89
imp 7845 89
imp 770 7846
imp 7847 89
imp 7848 89
all 7849
imp 7850 89
imp 7851 89
all 7852
imp 7853 89
imp 7854 1865
imp 7855 89
imp 7856 89
imp 7819 7857
imp 7858 89
imp 7859 89
all 7860
imp 7861 89
imp 7862 89
all 7863
imp 7864 89
imp 7865 89
all 7866
imp 7867 89
imp 7868 89
all 7869
imp 7870 89
imp 7818 7871
imp 7872 89
imp 7814 7873
imp 7874 89
* 1212 5
+ 142 7876
* 1212 1
+ 378 7878
= 7877 7879
imp 7880 89
all 7881
imp 7882 89
imp 7883 89
all 7884
imp 7885 89
imp 7875 7886
imp 7808 7887
imp 7777 7888
imp 7658 7889
imp 7654 7890
all 7891
all 7892
all 7893
all 7894
all 7895
= 7809 1212
imp 7897 89
all 7898
imp 7899 89
= 592 1212
imp 7901 89
all 7902
imp 7903 89
s 4935
+ 7905 1
* 1212 394
+ 7907 142
= 7906 7908
imp 7909 89
all 7910
imp 7911 89
imp 7912 1588
+ 7908 1
= 7914 4935
imp 7915 89
all 7916
imp 7917 89
* 3270 720
+ 7919 549
+ 7920 127
= 7921 4945
v n23
* 7923 7677
+ 7924 3258
= 184 7925
imp 7926 89
all 7927
imp 7928 89
imp 7929 795
all 7930
all 7931
s 4654
* 7933 5
s 7934
= 799 7935
imp 7936 89
all 7937
imp 7938 89
* 1 7935
+ 7940 394
= 17 7941
imp 7942 89
all 7943
imp 7944 89
imp 7945 89
imp 7939 7946
imp 7947 89
imp 7948 89
imp 7932 7949
imp 7950 89
imp 7951 89
imp 770 7952
imp 7953 89
imp 7954 89
all 7955
imp 7956 89
imp 7957 89
all 7958
imp 7959 89
* 7923 1220
+ 7961 1257
= 184 7962
imp 7963 89
all 7964
imp 7965 89
imp 7966 795
all 7967
all 7968
* 3258 771
+ 7970 829
s 7971
* 7972 5
s 7973
= 592 7974
imp 7975 89
all 7976
imp 7977 89
* 1 7974
+ 7979 142
= 17 7980
imp 7981 89
all 7982
imp 7983 89
imp 7984 89
imp 7978 7985
imp 7986 89
imp 7987 89
imp 7969 7988
imp 7989 89
imp 7990 89
imp 770 7991
imp 7992 89
imp 7993 89
all 7994
imp 7995 89
imp 7996 89
all 7997
imp 7998 89
imp 7999 1684
imp 8000 89
imp 8001 89
imp 7960 8002
imp 8003 89
imp 8004 89
imp 7922 8005
imp 8006 89
imp 8007 89
all 8008
imp 8009 89
imp 8010 89
all 8011
imp 8012 89
imp 8013 89
all 8014
imp 8015 89
imp 8016 89
all 8017
imp 8018 89
imp 7918 8019
imp 8020 89
imp 7913 8021
imp 8022 89
= 7809 142
imp 8024 89
all 8025
imp 8026 89
imp 8027 1332
= 143 1220
imp 8029 89
all 8030
imp 8031 89
= 1718 3251
imp 7854 1770
imp 8034 89
imp 8035 89
imp 8033 8036
imp 8037 89
imp 8038 89
all 8039
imp 8040 89
imp 8041 89
all 8042
imp 8043 89
imp 8044 89
all 8045
imp 8046 89
imp 8047 89
all 8048
imp 8049 89
imp 8032 8050
imp 8051 89
imp 8028 8052
imp 8053 89
+ 3481 1
= 8055 394
imp 8056 89
all 8057
imp 8058 89
imp 8059 206
= 1797 1249
imp 8061 89
all 8062
imp 8063 89
= 1802 3801
= 184 7677
imp 8066 89
all 8067
imp 8068 89
imp 8069 795
all 8070
all 8071
s 3259
* 8073 5
s 8074
= 799 8075
imp 8076 89
all 8077
imp 8078 89
* 1 8075
+ 8080 394
= 17 8081
imp 8082 89
all 8083
imp 8084 89
imp 8085 89
imp 8079 8086
imp 8087 89
imp 8088 89
imp 8072 8089
imp 8090 89
imp 8091 89
imp 770 8092
imp 8093 89
imp 8094 89
all 8095
imp 8096 89
imp 8097 89
all 8098
imp 8099 89
imp 8100 1865
imp 8101 89
imp 8102 89
imp 8065 8103
imp 8104 89
imp 8105 89
all 8106
imp 8107 89
imp 8108 89
all 8109
imp 8110 89
imp 8111 89
all 8112
imp 8113 89
imp 8114 89
all 8115
imp 8116 89
imp 8064 8117
imp 8118 89
imp 8060 8119
imp 8120 89
* 3251 5
+ 142 8122
* 3251 1
+ 378 8124
= 8123 8125
imp 8126 89
all 8127
imp 8128 89
imp 8129 89
all 8130
imp 8131 89
imp 8121 8132
imp 8054 8133
imp 8023 8134
imp 7904 8135
imp 7900 8136
all 8137
all 8138
all 8139
all 8140
all 8141
= 7031 829
imp 8143 89
all 8144
imp 8145 89
+ 779 1
= 8147 829
imp 8148 89
all 8149
imp 8150 89
s 5093
+ 8152 1
+ 7203 183
= 8153 8154
imp 8155 89
all 8156
imp 8157 89
imp 8158 1203
+ 8154 1
= 8160 5093
imp 8161 89
all 8162
imp 8163 89
+ 7222 593
+ 8165 127
= 8166 5103
+ 3802 5012
= 184 8168
imp 8169 89
all 8170
imp 8171 89
imp 8172 795
all 8173
all 8174
s 4778
* 8176 5
s 8177
= 799 8178
imp 8179 89
all 8180
imp 8181 89
* 1 8178
+ 8183 394
= 17 8184
imp 8185 89
all 8186
imp 8187 89
imp 8188 89
imp 8182 8189
imp 8190 89
imp 8191 89
imp 8175 8192
imp 8193 89
imp 8194 89
imp 770 8195
imp 8196 89
imp 8197 89
all 8198
imp 8199 89
imp 8200 89
all 8201
imp 8202 89
+ 7225 1347
= 184 8204
imp 8205 89
all 8206
imp 8207 89
imp 8208 795
all 8209
all 8210
+ 4450 837
s 8212
* 8213 5
s 8214
= 592 8215
imp 8216 89
all 8217
imp 8218 89
* 1 8215
+ 8220 142
= 17 8221
imp 8222 89
all 8223
imp 8224 89
imp 8225 89
imp 8219 8226
imp 8227 89
imp 8228 89
imp 8211 8229
imp 8230 89
imp 8231 89
imp 770 8232
imp 8233 89
imp 8234 89
all 8235
imp 8236 89
imp 8237 89
all 8238
imp 8239 89
imp 8240 1291
imp 8241 89
imp 8242 89
imp 8203 8243
imp 8244 89
imp 8245 89
imp 8167 8246
imp 8247 89
imp 8248 89
all 8249
imp 8250 89
imp 8251 89
all 8252
imp 8253 89
imp 8254 89
all 8255
imp 8256 89
imp 8257 89
all 8258
imp 8259 89
imp 8164 8260
imp 8261 89
imp 8159 8262
imp 8263 89
= 7031 183
imp 8265 89
all 8266
imp 8267 89
imp 8268 2800
= 184 837
imp 8270 89
all 8271
imp 8272 89
+ 593 127
= 8274 1835
= 184 1347
imp 8276 89
all 8277
imp 8278 89
imp 8279 795
all 8280
all 8281
* 7030 5
s 8283
= 592 8284
imp 8285 89
all 8286
imp 8287 89
* 1 8284
+ 8289 142
= 17 8290
imp 8291 89
all 8292
imp 8293 89
imp 8294 89
imp 8288 8295
imp 8296 89
imp 8297 89
imp 8282 8298
imp 8299 89
imp 8300 89
imp 770 8301
imp 8302 89
imp 8303 89
all 8304
imp 8305 89
imp 8306 89
all 8307
imp 8308 89
imp 8309 5625
imp 8310 89
imp 8311 89
imp 7076 8312
imp 8313 89
imp 8314 89
imp 8275 8315
imp 8316 89
imp 8317 89
all 8318
imp 8319 89
imp 8320 89
all 8321
imp 8322 89
imp 8323 89
all 8324
imp 8325 89
imp 8326 89
all 8327
imp 8328 89
imp 8273 8329
imp 8330 89
imp 8269 8331
imp 8332 89
imp 6111 206
imp 6151 5948
imp 8335 89
imp 8336 89
imp 6117 8337
imp 8338 89
imp 8339 89
all 8340
imp 8341 89
imp 8342 89
all 8343
imp 8344 89
imp 8345 89
all 8346
imp 8347 89
imp 8348 89
all 8349
imp 8350 89
imp 6116 8351
imp 8352 89
imp 8334 8353
imp 8354 89
* 394 17
+ 8356 3705
= 3714 8357
imp 8358 89
all 8359
imp 8360 89
imp 8361 89
all 8362
imp 8363 89
imp 8355 8364
imp 8333 8365
imp 8264 8366
imp 8151 8367
imp 8146 8368
imp 8142 8369
= 8055 3251
imp 8371 89
all 8372
imp 8373 89
= 592 3251
imp 8375 89
all 8376
imp 8377 89
s 4414
+ 8379 1
* 3251 394
+ 8381 142
= 8380 8382
imp 8383 89
all 8384
imp 8385 89
imp 8386 1588
+ 8382 1
= 8388 4414
imp 8389 89
all 8390
imp 8391 89
* 3269 720
+ 8393 549
+ 8394 127
= 8395 4662
v n24
* 8397 7923
+ 8398 7677
= 184 8399
imp 8400 89
all 8401
imp 8402 89
imp 8403 795
all 8404
all 8405
s 7679
* 8407 5
s 8408
= 799 8409
imp 8410 89
all 8411
imp 8412 89
* 1 8409
+ 8414 394
= 17 8415
imp 8416 89
all 8417
imp 8418 89
imp 8419 89
imp 8413 8420
imp 8421 89
imp 8422 89
imp 8406 8423
imp 8424 89
imp 8425 89
imp 770 8426
imp 8427 89
imp 8428 89
all 8429
imp 8430 89
imp 8431 89
all 8432
imp 8433 89
* 8397 1220
+ 8435 1257
= 184 8436
imp 8437 89
all 8438
imp 8439 89
imp 8440 795
all 8441
all 8442
* 7677 771
+ 8444 829
s 8445
* 8446 5
s 8447
= 592 8448
imp 8449 89
all 8450
imp 8451 89
* 1 8448
+ 8453 142
= 17 8454
imp 8455 89
all 8456
imp 8457 89
imp 8458 89
imp 8452 8459
imp 8460 89
imp 8461 89
imp 8443 8462
imp 8463 89
imp 8464 89
imp 770 8465
imp 8466 89
imp 8467 89
all 8468
imp 8469 89
imp 8470 89
all 8471
imp 8472 89
imp 8473 1684
imp 8474 89
imp 8475 89
imp 8434 8476
imp 8477 89
imp 8478 89
imp 8396 8479
imp 8480 89
imp 8481 89
all 8482
imp 8483 89
imp 8484 89
all 8485
imp 8486 89
imp 8487 89
all 8488
imp 8489 89
imp 8490 89
all 8491
imp 8492 89
imp 8392 8493
imp 8494 89
imp 8387 8495
imp 8496 89
= 8055 142
imp 8498 89
all 8499
imp 8500 89
imp 8501 1332
= 143 1249
imp 8503 89
all 8504
imp 8505 89
= 1718 3801
imp 8100 1770
imp 8508 89
imp 8509 89
imp 8507 8510
imp 8511 89
imp 8512 89
all 8513
imp 8514 89
imp 8515 89
all 8516
imp 8517 89
imp 8518 89
all 8519
imp 8520 89
imp 8521 89
all 8522
imp 8523 89
imp 8506 8524
imp 8525 89
imp 8502 8526
imp 8527 89
+ 5371 1
= 8529 394
imp 8530 89
all 8531
imp 8532 89
imp 8533 206
= 1797 1212
imp 8535 89
all 8536
imp 8537 89
= 1802 3270
= 184 7923
imp 8540 89
all 8541
imp 8542 89
imp 8543 795
all 8544
all 8545
s 3258
* 8547 5
s 8548
= 799 8549
imp 8550 89
all 8551
imp 8552 89
* 1 8549
+ 8554 394
= 17 8555
imp 8556 89
all 8557
imp 8558 89
imp 8559 89
imp 8553 8560
imp 8561 89
imp 8562 89
imp 8546 8563
imp 8564 89
imp 8565 89
imp 770 8566
imp 8567 89
imp 8568 89
all 8569
imp 8570 89
imp 8571 89
all 8572
imp 8573 89
imp 8574 1865
imp 8575 89
imp 8576 89
imp 8539 8577
imp 8578 89
imp 8579 89
all 8580
imp 8581 89
imp 8582 89
all 8583
imp 8584 89
imp 8585 89
all 8586
imp 8587 89
imp 8588 89
all 8589
imp 8590 89
imp 8538 8591
imp 8592 89
imp 8534 8593
imp 8594 89
* 3801 5
+ 142 8596
* 3801 1
+ 378 8598
= 8597 8599
imp 8600 89
all 8601
imp 8602 89
imp 8603 89
all 8604
imp 8605 89
imp 8595 8606
imp 8528 8607
imp 8497 8608
imp 8378 8609
imp 8374 8610
all 8611
all 8612
all 8613
all 8614
all 8615
+ 2249 1
= 8617 771
imp 8618 89
all 8619
imp 8620 89
s 313
+ 8622 1
= 8623 771
imp 8624 89
all 8625
imp 8626 89
s 4776
+ 8628 1
+ 4408 313
= 8629 8630
imp 8631 89
all 8632
imp 8633 89
= 394 0
imp 8634 8635
+ 8630 1
= 8637 4776
imp 8638 89
all 8639
imp 8640 89
+ 4459 872
+ 8642 127
= 8643 4786
+ 3271 3913
= 184 8645
imp 8646 89
all 8647
imp 8648 89
imp 8649 795
all 8650
all 8651
s 7542
* 8653 5
s 8654
= 799 8655
imp 8656 89
all 8657
imp 8658 89
* 1 8655
+ 8660 394
= 17 8661
imp 8662 89
all 8663
imp 8664 89
imp 8665 89
imp 8659 8666
imp 8667 89
imp 8668 89
imp 8652 8669
imp 8670 89
imp 8671 89
imp 770 8672
imp 8673 89
imp 8674 89
all 8675
imp 8676 89
imp 8677 89
all 8678
imp 8679 89
* 3269 3251
+ 8681 1835
= 184 8682
imp 8683 89
all 8684
imp 8685 89
imp 8686 795
all 8687
all 8688
s 7579
* 8690 5
s 8691
= 592 8692
imp 8693 89
all 8694
imp 8695 89
* 1 8692
+ 8697 142
= 17 8698
imp 8699 89
all 8700
imp 8701 89
imp 8702 89
imp 8696 8703
imp 8704 89
imp 8705 89
imp 8689 8706
imp 8707 89
imp 8708 89
imp 770 8709
imp 8710 89
imp 8711 89
all 8712
imp 8713 89
imp 8714 89
all 8715
imp 8716 89
* 59 800
= 8718 17
imp 8719 89
imp 899 8720
imp 8721 89
imp 8722 89
imp 8717 8723
imp 8724 89
imp 8725 89
imp 8680 8726
imp 8727 89
imp 8728 89
imp 8644 8729
imp 8730 89
imp 8731 89
all 8732
imp 8733 89
imp 8734 89
all 8735
imp 8736 89
imp 8737 89
all 8738
imp 8739 89
imp 8740 89
all 8741
imp 8742 89
imp 8641 8743
imp 8744 89
imp 8636 8745
imp 8746 89
= 8617 313
imp 8748 89
all 8749
imp 8750 89
imp 8751 1332
= 695 801
imp 8753 89
all 8754
imp 8755 89
= 2240 1258
= 184 3913
imp 8758 89
all 8759
imp 8760 89
imp 8761 795
all 8762
all 8763
s 5371
* 8765 5
s 8766
= 799 8767
imp 8768 89
all 8769
imp 8770 89
* 1 8767
+ 8772 394
= 17 8773
imp 8774 89
all 8775
imp 8776 89
imp 8777 89
imp 8771 8778
imp 8779 89
imp 8780 89
imp 8764 8781
imp 8782 89
imp 8783 89
imp 770 8784
imp 8785 89
imp 8786 89
all 8787
imp 8788 89
imp 8789 89
all 8790
imp 8791 89
imp 2276 1404
imp 8793 89
imp 8794 89
imp 8792 8795
imp 8796 89
imp 8797 89
imp 8757 8798
imp 8799 89
imp 8800 89
all 8801
imp 8802 89
imp 8803 89
all 8804
imp 8805 89
imp 8806 89
all 8807
imp 8808 89
imp 8809 89
all 8810
imp 8811 89
imp 8756 8812
imp 8813 89
imp 8752 8814
imp 8815 89
= 4920 720
imp 8817 89
all 8818
imp 8819 89
imp 8820 206
= 6181 829
imp 8822 89
all 8823
imp 8824 89
= 6186 1220
imp 5039 6214
imp 8827 89
imp 8828 89
imp 8826 8829
imp 8830 89
imp 8831 89
all 8832
imp 8833 89
imp 8834 89
all 8835
imp 8836 89
imp 8837 89
all 8838
imp 8839 89
imp 8840 89
all 8841
imp 8842 89
imp 8825 8843
imp 8844 89
imp 8821 8845
imp 8846 89
+ 549 6434
= 8848 6437
imp 8849 89
all 8850
imp 8851 89
imp 8852 89
all 8853
imp 8854 89
imp 8847 8855
imp 8816 8856
imp 8747 8857
imp 8627 8858
imp 8621 8859
imp 8616 8860
all 8861
= 8529 3801
imp 8863 89
all 8864
imp 8865 89
= 592 3801
imp 8867 89
all 8868
imp 8869 89
s 7675
+ 8871 1
* 3801 394
+ 8873 142
= 8872 8874
imp 8875 89
all 8876
imp 8877 89
imp 8878 1588
+ 8874 1
= 8880 7675
imp 8881 89
all 8882
imp 8883 89
* 3259 720
+ 8885 549
+ 8886 127
= 8887 4937
v n25
* 8889 8397
+ 8890 7923
= 184 8891
imp 8892 89
all 8893
imp 8894 89
imp 8895 795
all 8896
all 8897
s 7925
* 8899 5
s 8900
= 799 8901
imp 8902 89
all 8903
imp 8904 89
* 1 8901
+ 8906 394
= 17 8907
imp 8908 89
all 8909
imp 8910 89
imp 8911 89
imp 8905 8912
imp 8913 89
imp 8914 89
imp 8898 8915
imp 8916 89
imp 8917 89
imp 770 8918
imp 8919 89
imp 8920 89
all 8921
imp 8922 89
imp 8923 89
all 8924
imp 8925 89
* 8889 1220
+ 8927 1257
= 184 8928
imp 8929 89
all 8930
imp 8931 89
imp 8932 795
all 8933
all 8934
* 7923 771
+ 8936 829
s 8937
* 8938 5
s 8939
= 592 8940
imp 8941 89
all 8942
imp 8943 89
* 1 8940
+ 8945 142
= 17 8946
imp 8947 89
all 8948
imp 8949 89
imp 8950 89
imp 8944 8951
imp 8952 89
imp 8953 89
imp 8935 8954
imp 8955 89
imp 8956 89
imp 770 8957
imp 8958 89
imp 8959 89
all 8960
imp 8961 89
imp 8962 89
all 8963
imp 8964 89
imp 8965 1684
imp 8966 89
imp 8967 89
imp 8926 8968
imp 8969 89
imp 8970 89
imp 8888 8971
imp 8972 89
imp 8973 89
all 8974
imp 8975 89
imp 8976 89
all 8977
imp 8978 89
imp 8979 89
all 8980
imp 8981 89
imp 8982 89
all 8983
imp 8984 89
imp 8884 8985
imp 8986 89
imp 8879 8987
imp 8988 89
= 8529 142
imp 8990 89
all 8991
imp 8992 89
imp 8993 1332
= 143 1212
imp 8995 89
all 8996
imp 8997 89
= 1718 3270
imp 8574 1770
imp 9000 89
imp 9001 89
imp 8999 9002
imp 9003 89
imp 9004 89
all 9005
imp 9006 89
imp 9007 89
all 9008
imp 9009 89
imp 9010 89
all 9011
imp 9012 89
imp 9013 89
all 9014
imp 9015 89
imp 8998 9016
imp 9017 89
imp 8994 9018
imp 9019 89
+ 5012 1
= 9021 394
imp 9022 89
all 9023
imp 9024 89
imp 9025 206
= 1797 3251
imp 9027 89
all 9028
imp 9029 89
= 1802 3269
= 184 8397
imp 9032 89
all 9033
imp 9034 89
imp 9035 795
all 9036
all 9037
s 7677
* 9039 5
s 9040
= 799 9041
imp 9042 89
all 9043
imp 9044 89
* 1 9041
+ 9046 394
= 17 9047
imp 9048 89
all 9049
imp 9050 89
imp 9051 89
imp 9045 9052
imp 9053 89
imp 9054 89
imp 9038 9055
imp 9056 89
imp 9057 89
imp 770 9058
imp 9059 89
imp 9060 89
all 9061
imp 9062 89
imp 9063 89
all 9064
imp 9065 89
imp 9066 1865
imp 9067 89
imp 9068 89
imp 9031 9069
imp 9070 89
imp 9071 89
all 9072
imp 9073 89
imp 9074 89
all 9075
imp 9076 89
imp 9077 89
all 9078
imp 9079 89
imp 9080 89
all 9081
imp 9082 89
imp 9030 9083
imp 9084 89
imp 9026 9085
imp 9086 89
* 3270 5
+ 142 9088
* 3270 1
+ 378 9090
= 9089 9091
imp 9092 89
all 9093
imp 9094 89
imp 9095 89
all 9096
imp 9097 89
imp 9087 9098
imp 9020 9099
imp 8989 9100
imp 8870 9101
imp 8866 9102
all 9103
all 9104
all 9105
all 9106
all 9107
+ 2070 1
= 9109 1257
imp 9110 89
all 9111
imp 9112 89
= 2301 1257
imp 9114 89
all 9115
imp 9116 89
s 7539
+ 9118 1
= 9119 7537
imp 9120 89
all 9121
imp 9122 89
imp 9123 1588
+ 7537 1
= 9125 7539
imp 9126 89
all 9127
imp 9128 89
+ 7588 127
= 9130 5095
+ 3792 3382
= 184 9132
imp 9133 89
all 9134
imp 9135 89
imp 9136 795
all 9137
all 9138
s 8168
* 9140 5
s 9141
= 799 9142
imp 9143 89
all 9144
imp 9145 89
* 1 9142
+ 9147 394
= 17 9148
imp 9149 89
all 9150
imp 9151 89
imp 9152 89
imp 9146 9153
imp 9154 89
imp 9155 89
imp 9139 9156
imp 9157 89
imp 9158 89
imp 770 9159
imp 9160 89
imp 9161 89
all 9162
imp 9163 89
imp 9164 89
all 9165
imp 9166 89
* 3259 3801
+ 9168 1258
= 184 9169
imp 9170 89
all 9171
imp 9172 89
imp 9173 795
all 9174
all 9175
s 8204
* 9177 5
s 9178
= 592 9179
imp 9180 89
all 9181
imp 9182 89
* 1 9179
+ 9184 142
= 17 9185
imp 9186 89
all 9187
imp 9188 89
imp 9189 89
imp 9183 9190
imp 9191 89
imp 9192 89
imp 9176 9193
imp 9194 89
imp 9195 89
imp 770 9196
imp 9197 89
imp 9198 89
all 9199
imp 9200 89
imp 9201 89
all 9202
imp 9203 89
imp 9204 1684
imp 9205 89
imp 9206 89
imp 9167 9207
imp 9208 89
imp 9209 89
imp 9131 9210
imp 9211 89
imp 9212 89
all 9213
imp 9214 89
imp 9215 89
all 9216
imp 9217 89
imp 9218 89
all 9219
imp 9220 89
imp 9221 89
all 9222
imp 9223 89
imp 9129 9224
imp 9225 89
imp 9124 9226
imp 9227 89
= 9109 591
imp 9229 89
all 9230
imp 9231 89
imp 9232 1332
= 592 1347
imp 9234 89
all 9235
imp 9236 89
= 2061 1221
= 184 3382
imp 9239 89
all 9240
imp 9241 89
imp 9242 795
all 9243
all 9244
s 5012
* 9246 5
s 9247
= 799 9248
imp 9249 89
all 9250
imp 9251 89
* 1 9248
+ 9253 394
= 17 9254
imp 9255 89
all 9256
imp 9257 89
imp 9258 89
imp 9252 9259
imp 9260 89
imp 9261 89
imp 9245 9262
imp 9263 89
imp 9264 89
imp 770 9265
imp 9266 89
imp 9267 89
all 9268
imp 9269 89
imp 9270 89
all 9271
imp 9272 89
imp 9273 3594
imp 9274 89
imp 9275 89
imp 9238 9276
imp 9277 89
imp 9278 89
all 9279
imp 9280 89
imp 9281 89
all 9282
imp 9283 89
imp 9284 89
all 9285
imp 9286 89
imp 9287 89
all 9288
imp 9289 89
imp 9237 9290
imp 9291 89
imp 9233 9292
imp 9293 89
= 3895 800
imp 9295 89
all 9296
imp 9297 89
imp 9298 206
= 6379 771
imp 9300 89
all 9301
imp 9302 89
= 6384 1249
imp 3940 6412
imp 9305 89
imp 9306 89
imp 9304 9307
imp 9308 89
imp 9309 89
all 9310
imp 9311 89
imp 9312 89
all 9313
imp 9314 89
imp 9315 89
all 9316
imp 9317 89
imp 9318 89
all 9319
imp 9320 89
imp 9303 9321
imp 9322 89
imp 9299 9323
imp 9324 89
imp 9325 3972
imp 9294 9326
imp 9228 9327
imp 9117 9328
imp 9113 9329
imp 9108 9330
all 9331
all 9332
= 9021 3270
imp 9334 89
all 9335
imp 9336 89
= 592 3270
imp 9338 89
all 9339
imp 9340 89
+ 4946 1
* 3270 394
+ 9343 142
= 9342 9344
imp 9345 89
all 9346
imp 9347 89
imp 9348 1588
+ 9344 1
= 9350 4945
imp 9351 89
all 9352
imp 9353 89
* 3258 720
+ 9355 549
+ 9356 127
= 9357 4654
v n26
* 9359 8889
+ 9360 8397
= 184 9361
imp 9362 89
all 9363
imp 9364 89
imp 9365 795
all 9366
all 9367
s 8399
* 9369 5
s 9370
= 799 9371
imp 9372 89
all 9373
imp 9374 89
* 1 9371
+ 9376 394
= 17 9377
imp 9378 89
all 9379
imp 9380 89
imp 9381 89
imp 9375 9382
imp 9383 89
imp 9384 89
imp 9368 9385
imp 9386 89
imp 9387 89
imp 770 9388
imp 9389 89
imp 9390 89
all 9391
imp 9392 89
imp 9393 89
all 9394
imp 9395 89
* 9359 1220
+ 9397 1257
= 184 9398
imp 9399 89
all 9400
imp 9401 89
imp 9402 795
all 9403
all 9404
* 8397 771
+ 9406 829
s 9407
* 9408 5
s 9409
= 592 9410
imp 9411 89
all 9412
imp 9413 89
* 1 9410
+ 9415 142
= 17 9416
imp 9417 89
all 9418
imp 9419 89
imp 9420 89
imp 9414 9421
imp 9422 89
imp 9423 89
imp 9405 9424
imp 9425 89
imp 9426 89
imp 770 9427
imp 9428 89
imp 9429 89
all 9430
imp 9431 89
imp 9432 89
all 9433
imp 9434 89
imp 9435 1684
imp 9436 89
imp 9437 89
imp 9396 9438
imp 9439 89
imp 9440 89
imp 9358 9441
imp 9442 89
imp 9443 89
all 9444
imp 9445 89
imp 9446 89
all 9447
imp 9448 89
imp 9449 89
all 9450
imp 9451 89
imp 9452 89
all 9453
imp 9454 89
imp 9354 9455
imp 9456 89
imp 9349 9457
imp 9458 89
= 9021 142
imp 9460 89
all 9461
imp 9462 89
imp 9463 1332
= 143 3251
imp 9465 89
all 9466
imp 9467 89
= 1718 3269
imp 9066 1770
imp 9470 89
imp 9471 89
imp 9469 9472
imp 9473 89
imp 9474 89
all 9475
imp 9476 89
imp 9477 89
all 9478
imp 9479 89
imp 9480 89
all 9481
imp 9482 89
imp 9483 89
all 9484
imp 9485 89
imp 9468 9486
imp 9487 89
imp 9464 9488
imp 9489 89
+ 3913 1
= 9491 394
imp 9492 89
all 9493
imp 9494 89
imp 9495 206
= 1797 3801
imp 9497 89
all 9498
imp 9499 89
= 1802 3259
= 184 8889
imp 9502 89
all 9503
imp 9504 89
imp 9505 795
all 9506
all 9507
s 7923
* 9509 5
s 9510
= 799 9511
imp 9512 89
all 9513
imp 9514 89
* 1 9511
+ 9516 394
= 17 9517
imp 9518 89
all 9519
imp 9520 89
imp 9521 89
imp 9515 9522
imp 9523 89
imp 9524 89
imp 9508 9525
imp 9526 89
imp 9527 89
imp 770 9528
imp 9529 89
imp 9530 89
all 9531
imp 9532 89
imp 9533 89
all 9534
imp 9535 89
imp 9536 1865
imp 9537 89
imp 9538 89
imp 9501 9539
imp 9540 89
imp 9541 89
all 9542
imp 9543 89
imp 9544 89
all 9545
imp 9546 89
imp 9547 89
all 9548
imp 9549 89
imp 9550 89
all 9551
imp 9552 89
imp 9500 9553
imp 9554 89
imp 9496 9555
imp 9556 89
* 3269 5
+ 142 9558
* 3269 1
+ 378 9560
= 9559 9561
imp 9562 89
all 9563
imp 9564 89
imp 9565 89
all 9566
imp 9567 89
imp 9557 9568
imp 9490 9569
imp 9459 9570
imp 9341 9571
imp 9337 9572
all 9573
all 9574
all 9575
all 9576
all 9577
+ 2137 1
= 9579 1220
imp 9580 89
all 9581
imp 9582 89
= 2301 1220
imp 9584 89
all 9585
imp 9586 89
+ 5104 1
+ 7222 591
= 9588 9589
imp 9590 89
all 9591
imp 9592 89
imp 9593 1588
+ 9589 1
= 9595 5103
imp 9596 89
all 9597
imp 9598 89
+ 4450 1197
+ 9600 127
= 9601 4778
+ 3260 7827
= 184 9603
imp 9604 89
all 9605
imp 9606 89
imp 9607 795
all 9608
all 9609
s 8645
* 9611 5
s 9612
= 799 9613
imp 9614 89
all 9615
imp 9616 89
* 1 9613
+ 9618 394
= 17 9619
imp 9620 89
all 9621
imp 9622 89
imp 9623 89
imp 9617 9624
imp 9625 89
imp 9626 89
imp 9610 9627
imp 9628 89
imp 9629 89
imp 770 9630
imp 9631 89
imp 9632 89
all 9633
imp 9634 89
imp 9635 89
all 9636
imp 9637 89
* 3258 3270
+ 9639 1258
= 184 9640
imp 9641 89
all 9642
imp 9643 89
imp 9644 795
all 9645
all 9646
+ 8681 1347
s 9648
* 9649 5
s 9650
= 592 9651
imp 9652 89
all 9653
imp 9654 89
* 1 9651
+ 9656 142
= 17 9657
imp 9658 89
all 9659
imp 9660 89
imp 9661 89
imp 9655 9662
imp 9663 89
imp 9664 89
imp 9647 9665
imp 9666 89
imp 9667 89
imp 770 9668
imp 9669 89
imp 9670 89
all 9671
imp 9672 89
imp 9673 89
all 9674
imp 9675 89
imp 9676 1684
imp 9677 89
imp 9678 89
imp 9638 9679
imp 9680 89
imp 9681 89
imp 9602 9682
imp 9683 89
imp 9684 89
all 9685
imp 9686 89
imp 9687 89
all 9688
imp 9689 89
imp 9690 89
all 9691
imp 9692 89
imp 9693 89
all 9694
imp 9695 89
imp 9599 9696
imp 9697 89
imp 9594 9698
imp 9699 89
= 9579 591
imp 9701 89
all 9702
imp 9703 89
imp 9704 1332
= 592 1835
imp 9706 89
all 9707
imp 9708 89
= 2061 3481
= 184 7827
imp 9711 89
all 9712
imp 9713 89
imp 9714 795
all 9715
all 9716
s 3913
* 9718 5
s 9719
= 799 9720
imp 9721 89
all 9722
imp 9723 89
* 1 9720
+ 9725 394
= 17 9726
imp 9727 89
all 9728
imp 9729 89
imp 9730 89
imp 9724 9731
imp 9732 89
imp 9733 89
imp 9717 9734
imp 9735 89
imp 9736 89
imp 770 9737
imp 9738 89
imp 9739 89
all 9740
imp 9741 89
imp 9742 89
all 9743
imp 9744 89
imp 9745 3594
imp 9746 89
imp 9747 89
imp 9710 9748
imp 9749 89
imp 9750 89
all 9751
imp 9752 89
imp 9753 89
all 9754
imp 9755 89
imp 9756 89
all 9757
imp 9758 89
imp 9759 89
all 9760
imp 9761 89
imp 9709 9762
imp 9763 89
imp 9705 9764
imp 9765 89
= 3364 829
imp 9767 89
all 9768
imp 9769 89
imp 9770 206
+ 829 1
= 9772 1257
imp 9773 89
all 9774
imp 9775 89
+ 1220 127
= 9777 1212
= 592 5014
imp 9779 89
all 9780
imp 9781 89
+ 5019 142
= 17 9783
imp 9784 89
all 9785
imp 9786 89
imp 9787 89
imp 9782 9788
imp 9789 89
imp 9790 89
imp 5011 9791
imp 9792 89
imp 9793 89
imp 770 9794
imp 9795 89
imp 9796 89
all 9797
imp 9798 89
imp 9799 89
all 9800
imp 9801 89
imp 9802 905
imp 9803 89
imp 9804 89
imp 3409 9805
imp 9806 89
imp 9807 89
imp 9778 9808
imp 9809 89
imp 9810 89
all 9811
imp 9812 89
imp 9813 89
all 9814
imp 9815 89
imp 9816 89
all 9817
imp 9818 89
imp 9819 89
all 9820
imp 9821 89
imp 9776 9822
imp 9823 89
imp 9771 9824
imp 9825 89
imp 9826 3441
imp 9766 9827
imp 9700 9828
imp 9587 9829
imp 9583 9830
imp 9578 9831
all 9832
all 9833
all 9834
= 9491 3269
imp 9836 89
all 9837
imp 9838 89
= 592 3269
imp 9840 89
all 9841
imp 9842 89
+ 4663 1
* 3269 394
+ 9845 142
= 9844 9846
imp 9847 89
all 9848
imp 9849 89
imp 9850 1588
+ 9846 1
= 9852 4662
imp 9853 89
all 9854
imp 9855 89
* 7677 720
+ 9857 549
+ 9858 127
= 9859 7679
v n27
* 9861 9359
+ 9862 8889
= 184 9863
imp 9864 89
all 9865
imp 9866 89
imp 9867 795
all 9868
all 9869
s 8891
* 9871 5
s 9872
= 799 9873
imp 9874 89
all 9875
imp 9876 89
* 1 9873
+ 9878 394
= 17 9879
imp 9880 89
all 9881
imp 9882 89
imp 9883 89
imp 9877 9884
imp 9885 89
imp 9886 89
imp 9870 9887
imp 9888 89
imp 9889 89
imp 770 9890
imp 9891 89
imp 9892 89
all 9893
imp 9894 89
imp 9895 89
all 9896
imp 9897 89
* 9861 1220
+ 9899 1257
= 184 9900
imp 9901 89
all 9902
imp 9903 89
imp 9904 795
all 9905
all 9906
* 8889 771
+ 9908 829
s 9909
* 9910 5
s 9911
= 592 9912
imp 9913 89
all 9914
imp 9915 89
* 1 9912
+ 9917 142
= 17 9918
imp 9919 89
all 9920
imp 9921 89
imp 9922 89
imp 9916 9923
imp 9924 89
imp 9925 89
imp 9907 9926
imp 9927 89
imp 9928 89
imp 770 9929
imp 9930 89
imp 9931 89
all 9932
imp 9933 89
imp 9934 89
all 9935
imp 9936 89
imp 9937 1684
imp 9938 89
imp 9939 89
imp 9898 9940
imp 9941 89
imp 9942 89
imp 9860 9943
imp 9944 89
imp 9945 89
all 9946
imp 9947 89
imp 9948 89
all 9949
imp 9950 89
imp 9951 89
all 9952
imp 9953 89
imp 9954 89
all 9955
imp 9956 89
imp 9856 9957
imp 9958 89
imp 9851 9959
imp 9960 89
= 9491 142
imp 9962 89
all 9963
imp 9964 89
imp 9965 1332
= 143 3801
imp 9967 89
all 9968
imp 9969 89
= 1718 3259
imp 9536 1770
imp 9972 89
imp 9973 89
imp 9971 9974
imp 9975 89
imp 9976 89
all 9977
imp 9978 89
imp 9979 89
all 9980
imp 9981 89
imp 9982 89
all 9983
imp 9984 89
imp 9985 89
all 9986
imp 9987 89
imp 9970 9988
imp 9989 89
imp 9966 9990
imp 9991 89
+ 3382 1
= 9993 394
imp 9994 89
all 9995
imp 9996 89
imp 9997 206
= 1797 3270
imp 9999 89
all 10000
imp 10001 89
= 1802 3258
= 184 9359
imp 10004 89
all 10005
imp 10006 89
imp 10007 795
all 10008
all 10009
s 8397
* 10011 5
s 10012
= 799 10013
imp 10014 89
all 10015
imp 10016 89
* 1 10013
+ 10018 394
= 17 10019
imp 10020 89
all 10021
imp 10022 89
imp 10023 89
imp 10017 10024
imp 10025 89
imp 10026 89
imp 10010 10027
imp 10028 89
imp 10029 89
imp 770 10030
imp 10031 89
imp 10032 89
all 10033
imp 10034 89
imp 10035 89
all 10036
imp 10037 89
imp 10038 1865
imp 10039 89
imp 10040 89
imp 10003 10041
imp 10042 89
imp 10043 89
all 10044
imp 10045 89
imp 10046 89
all 10047
imp 10048 89
imp 10049 89
all 10050
imp 10051 89
imp 10052 89
all 10053
imp 10054 89
imp 10002 10055
imp 10056 89
imp 9998 10057
imp 10058 89
* 3259 5
+ 142 10060
* 3259 1
+ 378 10062
= 10061 10063
imp 10064 89
all 10065
imp 10066 89
imp 10067 89
all 10068
imp 10069 89
imp 10059 10070
imp 9992 10071
imp 9961 10072
imp 9843 10073
imp 9839 10074
all 10075
all 10076
all 10077
all 10078
all 10079
+ 3635 1
= 10081 1249
imp 10082 89
all 10083
imp 10084 89
= 2301 1249
imp 10086 89
all 10087
imp 10088 89
+ 4787 1
+ 7660 591
= 10090 10091
imp 10092 89
all 10093
imp 10094 89
imp 10095 1588
+ 10091 1
= 10097 4786
imp 10098 89
all 10099
imp 10100 89
+ 7672 1197
+ 10102 127
= 10103 7542
+ 7678 8073
= 184 10105
imp 10106 89
all 10107
imp 10108 89
imp 10109 795
all 10110
all 10111
s 9132
* 10113 5
s 10114
= 799 10115
imp 10116 89
all 10117
imp 10118 89
* 1 10115
+ 10120 394
= 17 10121
imp 10122 89
all 10123
imp 10124 89
imp 10125 89
imp 10119 10126
imp 10127 89
imp 10128 89
imp 10112 10129
imp 10130 89
imp 10131 89
imp 770 10132
imp 10133 89
imp 10134 89
all 10135
imp 10136 89
imp 10137 89
all 10138
imp 10139 89
+ 7715 1258
= 184 10141
imp 10142 89
all 10143
imp 10144 89
imp 10145 795
all 10146
all 10147
+ 7724 1347
s 10149
* 10150 5
s 10151
= 592 10152
imp 10153 89
all 10154
imp 10155 89
* 1 10152
+ 10157 142
= 17 10158
imp 10159 89
all 10160
imp 10161 89
imp 10162 89
imp 10156 10163
imp 10164 89
imp 10165 89
imp 10148 10166
imp 10167 89
imp 10168 89
imp 770 10169
imp 10170 89
imp 10171 89
all 10172
imp 10173 89
imp 10174 89
all 10175
imp 10176 89
imp 10177 1684
imp 10178 89
imp 10179 89
imp 10140 10180
imp 10181 89
imp 10182 89
imp 10104 10183
imp 10184 89
imp 10185 89
all 10186
imp 10187 89
imp 10188 89
all 10189
imp 10190 89
imp 10191 89
all 10192
imp 10193 89
imp 10194 89
all 10195
imp 10196 89
imp 10101 10197
imp 10198 89
imp 10096 10199
imp 10200 89
= 10081 591
imp 10202 89
all 10203
imp 10204 89
imp 10205 1332
= 592 1258
imp 10207 89
all 10208
imp 10209 89
= 2061 5371
= 184 8073
imp 10212 89
all 10213
imp 10214 89
imp 10215 795
all 10216
all 10217
s 3382
* 10219 5
s 10220
= 799 10221
imp 10222 89
all 10223
imp 10224 89
* 1 10221
+ 10226 394
= 17 10227
imp 10228 89
all 10229
imp 10230 89
imp 10231 89
imp 10225 10232
imp 10233 89
imp 10234 89
imp 10218 10235
imp 10236 89
imp 10237 89
imp 770 10238
imp 10239 89
imp 10240 89
all 10241
imp 10242 89
imp 10243 89
all 10244
imp 10245 89
imp 10246 3594
imp 10247 89
imp 10248 89
imp 10211 10249
imp 10250 89
imp 10251 89
all 10252
imp 10253 89
imp 10254 89
all 10255
imp 10256 89
imp 10257 89
all 10258
imp 10259 89
imp 10260 89
all 10261
imp 10262 89
imp 10210 10263
imp 10264 89
imp 10206 10265
imp 10266 89
imp 10267 7887
imp 10201 10268
imp 10089 10269
imp 10085 10270
imp 10080 10271
all 10272
all 10273
all 10274
all 10275
= 3895 3259
imp 10277 89
all 10278
imp 10279 89
= 592 3259
imp 10281 89
all 10282
imp 10283 89
+ 3792 771
s 10285
+ 10286 1
* 3259 394
+ 10288 142
= 10287 10289
imp 10290 89
all 10291
imp 10292 89
imp 10293 1588
+ 10289 1
= 10295 10285
imp 10296 89
all 10297
imp 10298 89
* 7923 720
+ 10300 549
+ 10301 127
+ 7924 1249
= 10302 10303
v n28
* 10305 9861
+ 10306 3269
= 184 10307
imp 10308 89
all 10309
imp 10310 89
imp 10311 795
all 10312
all 10313
+ 9360 3801
s 10315
* 10316 5
s 10317
= 799 10318
imp 10319 89
all 10320
imp 10321 89
* 1 10318
+ 10323 394
= 17 10324
imp 10325 89
all 10326
imp 10327 89
imp 10328 89
imp 10322 10329
imp 10330 89
imp 10331 89
imp 10314 10332
imp 10333 89
imp 10334 89
imp 770 10335
imp 10336 89
imp 10337 89
all 10338
imp 10339 89
imp 10340 89
all 10341
imp 10342 89
* 10305 1220
+ 10344 1257
= 184 10345
imp 10346 89
all 10347
imp 10348 89
imp 10349 795
all 10350
all 10351
* 9359 771
+ 10353 829
s 10354
* 10355 5
s 10356
= 592 10357
imp 10358 89
all 10359
imp 10360 89
* 1 10357
+ 10362 142
= 17 10363
imp 10364 89
all 10365
imp 10366 89
imp 10367 89
imp 10361 10368
imp 10369 89
imp 10370 89
imp 10352 10371
imp 10372 89
imp 10373 89
imp 770 10374
imp 10375 89
imp 10376 89
all 10377
imp 10378 89
imp 10379 89
all 10380
imp 10381 89
imp 10382 1684
imp 10383 89
imp 10384 89
imp 10343 10385
imp 10386 89
imp 10387 89
imp 10304 10388
imp 10389 89
imp 10390 89
all 10391
imp 10392 89
imp 10393 89
all 10394
imp 10395 89
imp 10396 89
all 10397
imp 10398 89
imp 10399 89
all 10400
imp 10401 89
imp 10299 10402
imp 10403 89
imp 10294 10404
imp 10405 89
+ 7827 1
= 10407 394
imp 10408 89
all 10409
imp 10410 89
imp 10411 206
= 1797 3269
imp 10413 89
all 10414
imp 10415 89
= 1802 7677
= 184 9861
imp 10418 89
all 10419
imp 10420 89
imp 10421 795
all 10422
all 10423
s 8889
* 10425 5
s 10426
= 799 10427
imp 10428 89
all 10429
imp 10430 89
* 1 10427
+ 10432 394
= 17 10433
imp 10434 89
all 10435
imp 10436 89
imp 10437 89
imp 10431 10438
imp 10439 89
imp 10440 89
imp 10424 10441
imp 10442 89
imp 10443 89
imp 770 10444
imp 10445 89
imp 10446 89
all 10447
imp 10448 89
imp 10449 89
all 10450
imp 10451 89
imp 10452 1865
imp 10453 89
imp 10454 89
imp 10417 10455
imp 10456 89
imp 10457 89
all 10458
imp 10459 89
imp 10460 89
all 10461
imp 10462 89
imp 10463 89
all 10464
imp 10465 89
imp 10466 89
all 10467
imp 10468 89
imp 10416 10469
imp 10470 89
imp 10412 10471
imp 10472 89
* 3258 5
+ 142 10474
* 3258 1
+ 378 10476
= 10475 10477
imp 10478 89
all 10479
imp 10480 89
imp 10481 89
all 10482
imp 10483 89
imp 10473 10484
imp 4742 10485
imp 10406 10486
imp 10284 10487
imp 10280 10488
all 10489
all 10490
all 10491
all 10492
all 10493
= 3617 1212
imp 10495 89
all 10496
imp 10497 89
= 2301 1212
imp 10499 89
all 10500
imp 10501 89
+ 3789 872
s 10503
+ 10504 1
+ 7907 591
= 10505 10506
imp 10507 89
all 10508
imp 10509 89
imp 10510 1588
+ 10506 1
= 10512 10503
imp 10513 89
all 10514
imp 10515 89
+ 7919 1197
+ 10517 127
+ 3802 801
= 10518 10519
+ 7924 3481
= 184 10521
imp 10522 89
all 10523
imp 10524 89
imp 10525 795
all 10526
all 10527
+ 3260 1258
s 10529
* 10530 5
s 10531
= 799 10532
imp 10533 89
all 10534
imp 10535 89
* 1 10532
+ 10537 394
= 17 10538
imp 10539 89
all 10540
imp 10541 89
imp 10542 89
imp 10536 10543
imp 10544 89
imp 10545 89
imp 10528 10546
imp 10547 89
imp 10548 89
imp 770 10549
imp 10550 89
imp 10551 89
all 10552
imp 10553 89
imp 10554 89
all 10555
imp 10556 89
+ 7961 1258
= 184 10558
imp 10559 89
all 10560
imp 10561 89
imp 10562 795
all 10563
all 10564
+ 7970 1347
s 10566
* 10567 5
s 10568
= 592 10569
imp 10570 89
all 10571
imp 10572 89
* 1 10569
+ 10574 142
= 17 10575
imp 10576 89
all 10577
imp 10578 89
imp 10579 89
imp 10573 10580
imp 10581 89
imp 10582 89
imp 10565 10583
imp 10584 89
imp 10585 89
imp 770 10586
imp 10587 89
imp 10588 89
all 10589
imp 10590 89
imp 10591 89
all 10592
imp 10593 89
imp 10594 1684
imp 10595 89
imp 10596 89
imp 10557 10597
imp 10598 89
imp 10599 89
imp 10520 10600
imp 10601 89
imp 10602 89
all 10603
imp 10604 89
imp 10605 89
all 10606
imp 10607 89
imp 10608 89
all 10609
imp 10610 89
imp 10611 89
all 10612
imp 10613 89
imp 10516 10614
imp 10615 89
imp 10511 10616
imp 10617 89
imp 4906 8133
imp 10618 10619
imp 10502 10620
imp 10498 10621
imp 10494 10622
all 10623
all 10624
all 10625
all 10626
all 10627
= 3895 3258
imp 10629 89
all 10630
imp 10631 89
= 592 3258
imp 10633 89
all 10634
imp 10635 89
* 3258 1257
+ 10637 771
s 10638
+ 10639 1
* 3258 394
+ 10641 142
= 10640 10642
imp 10643 89
all 10644
imp 10645 89
imp 10646 1588
+ 10642 1
= 10648 10638
imp 10649 89
all 10650
imp 10651 89
* 8397 720
+ 10653 549
+ 10654 127
* 8397 1212
+ 10656 1249
= 10655 10657
v n29
* 10659 3259
+ 10660 3269
= 184 10661
imp 10662 89
all 10663
imp 10664 89
imp 10665 795
all 10666
all 10667
* 9861 3270
+ 10669 3801
s 10670
* 10671 5
s 10672
= 799 10673
imp 10674 89
all 10675
imp 10676 89
* 1 10673
+ 10678 394
= 17 10679
imp 10680 89
all 10681
imp 10682 89
imp 10683 89
imp 10677 10684
imp 10685 89
imp 10686 89
imp 10668 10687
imp 10688 89
imp 10689 89
imp 770 10690
imp 10691 89
imp 10692 89
all 10693
imp 10694 89
imp 10695 89
all 10696
imp 10697 89
* 10659 1220
+ 10699 1257
= 184 10700
imp 10701 89
all 10702
imp 10703 89
imp 10704 795
all 10705
all 10706
* 9861 771
+ 10708 829
s 10709
* 10710 5
s 10711
= 592 10712
imp 10713 89
all 10714
imp 10715 89
* 1 10712
+ 10717 142
= 17 10718
imp 10719 89
all 10720
imp 10721 89
imp 10722 89
imp 10716 10723
imp 10724 89
imp 10725 89
imp 10707 10726
imp 10727 89
imp 10728 89
imp 770 10729
imp 10730 89
imp 10731 89
all 10732
imp 10733 89
imp 10734 89
all 10735
imp 10736 89
imp 10737 1684
imp 10738 89
imp 10739 89
imp 10698 10740
imp 10741 89
imp 10742 89
imp 10658 10743
imp 10744 89
imp 10745 89
all 10746
imp 10747 89
imp 10748 89
all 10749
imp 10750 89
imp 10751 89
all 10752
imp 10753 89
imp 10754 89
all 10755
imp 10756 89
imp 10652 10757
imp 10758 89
imp 10647 10759
imp 10760 89
* 7677 5
+ 142 10762
* 7677 1
+ 378 10764
= 10763 10765
imp 10766 89
all 10767
imp 10768 89
imp 10769 89
all 10770
imp 10771 89
imp 3430 10772
imp 4742 10773
imp 10761 10774
imp 10636 10775
imp 10632 10776
all 10777
all 10778
all 10779
all 10780
all 10781
= 3617 3251
imp 10783 89
all 10784
imp 10785 89
= 2301 3251
imp 10787 89
all 10788
imp 10789 89
* 3251 549
+ 10791 872
s 10792
+ 10793 1
+ 8381 591
= 10794 10795
imp 10796 89
all 10797
imp 10798 89
imp 10799 1588
+ 10795 1
= 10801 10792
imp 10802 89
all 10803
imp 10804 89
+ 8393 1197
+ 10806 127
* 3269 829
+ 10808 801
= 10807 10809
+ 10656 3481
= 184 10811
imp 10812 89
all 10813
imp 10814 89
imp 10815 795
all 10816
all 10817
s 10141
* 10819 5
s 10820
= 799 10821
imp 10822 89
all 10823
imp 10824 89
* 1 10821
+ 10826 394
= 17 10827
imp 10828 89
all 10829
imp 10830 89
imp 10831 89
imp 10825 10832
imp 10833 89
imp 10834 89
imp 10818 10835
imp 10836 89
imp 10837 89
imp 770 10838
imp 10839 89
imp 10840 89
all 10841
imp 10842 89
imp 10843 89
all 10844
imp 10845 89
+ 8435 1258
= 184 10847
imp 10848 89
all 10849
imp 10850 89
imp 10851 795
all 10852
all 10853
+ 8444 1347
s 10855
* 10856 5
s 10857
= 592 10858
imp 10859 89
all 10860
imp 10861 89
* 1 10858
+ 10863 142
= 17 10864
imp 10865 89
all 10866
imp 10867 89
imp 10868 89
imp 10862 10869
imp 10870 89
imp 10871 89
imp 10854 10872
imp 10873 89
imp 10874 89
imp 770 10875
imp 10876 89
imp 10877 89
all 10878
imp 10879 89
imp 10880 89
all 10881
imp 10882 89
imp 10883 1684
imp 10884 89
imp 10885 89
imp 10846 10886
imp 10887 89
imp 10888 89
imp 10810 10889
imp 10890 89
imp 10891 89
all 10892
imp 10893 89
imp 10894 89
all 10895
imp 10896 89
imp 10897 89
all 10898
imp 10899 89
imp 10900 89
all 10901
imp 10902 89
imp 10805 10903
imp 10904 89
imp 10800 10905
imp 10906 89
imp 4543 8606
imp 4906 10908
imp 10907 10909
imp 10790 10910
imp 10786 10911
imp 10782 10912
all 10913
all 10914
all 10915
all 10916
all 10917
all 10918
spec 4918 720 5350
spec 10919 549 10920
spec 10628 542 10921
spec 10276 394 10922
spec 9835 1 10923
spec 9333 127 10924
spec 8862 17 10925
spec 8370 5 10926
mp 7896 10927 5350
mp 7650 10928 5350
= 7 829
imp 10930 89
all 10931
imp 10932 89
subst 10933 142 208 5350 5350
mp 7646 10929 10934
= 8153 5
imp 10936 89
all 10937
imp 10938 89
imp 10939 1203
= 8 5093
imp 10941 89
all 10942
imp 10943 89
= 1912 5103
imp 1961 1291
imp 10946 89
imp 10947 89
imp 8203 10948
imp 10949 89
imp 10950 89
imp 10945 10951
imp 10952 89
imp 10953 89
all 10954
imp 10955 89
imp 10956 89
all 10957
imp 10958 89
imp 10959 89
all 10960
imp 10961 89
imp 10962 89
all 10963
imp 10964 89
imp 10944 10965
imp 10966 89
imp 10940 10967
imp 10968 89
+ 4396 208
+ 7524 394
+ 7524 1
= 10971 10972
refl 4397
law 10974
subst 10973 142 208 5350 10975
= 7 7204
imp 10977 89
all 10978
imp 10979 89
imp 10980 1203
+ 7204 1
= 10982 5
imp 10983 89
all 10984
imp 10985 89
+ 7223 127
= 10987 142
= 592 7236
imp 10989 89
all 10990
imp 10991 89
+ 7241 142
= 17 10993
imp 10994 89
all 10995
imp 10996 89
imp 10997 89
imp 10992 10998
imp 10999 89
imp 11000 89
imp 7233 11001
imp 11002 89
imp 11003 89
imp 770 11004
imp 11005 89
imp 11006 89
all 11007
imp 11008 89
imp 11009 89
all 11010
imp 11011 89
imp 11012 1291
imp 11013 89
imp 11014 89
imp 1513 11015
imp 11016 89
imp 11017 89
imp 10988 11018
imp 11019 89
imp 11020 89
all 11021
imp 11022 89
imp 11023 89
all 11024
imp 11025 89
imp 11026 89
all 11027
imp 11028 89
imp 11029 89
all 11030
imp 11031 89
imp 10986 11032
imp 11033 89
imp 10981 11034
imp 11035 89
refl 4760
law 11037
subst 11036 4760 4760 11038 5350
subst 10969 4397 10970 10976 11039
mp 7640 10935 11040
= 7031 5
imp 11042 89
all 11043
imp 11044 89
imp 11045 2800
= 8 837
imp 11047 89
all 11048
imp 11049 89
= 1912 1835
imp 1961 5625
imp 11052 89
imp 11053 89
imp 7076 11054
imp 11055 89
imp 11056 89
imp 11051 11057
imp 11058 89
imp 11059 89
all 11060
imp 11061 89
imp 11062 89
all 11063
imp 11064 89
imp 11065 89
all 11066
imp 11067 89
imp 11068 89
all 11069
imp 11070 89
imp 11050 11071
imp 11072 89
imp 11046 11073
imp 11074 89
= 7 542
imp 11076 89
all 11077
imp 11078 89
imp 11079 2800
= 1205 5
imp 11081 89
all 11082
imp 11083 89
= 1210 142
imp 1285 5625
imp 11086 89
imp 11087 89
imp 1513 11088
imp 11089 89
imp 11090 89
imp 11085 11091
imp 11092 89
imp 11093 89
all 11094
imp 11095 89
imp 11096 89
all 11097
imp 11098 89
imp 11099 89
all 11100
imp 11101 89
imp 11102 89
all 11103
imp 11104 89
imp 11084 11105
imp 11106 89
imp 11080 11107
imp 11108 89
refl 872
law 11110
subst 11109 872 872 11111 5350
subst 11075 142 208 5350 11112
mp 7520 11041 11113
mp 5913 11114 5350
mp 7451 5350 11115
intro 11116
gen 11117
mp 7440 7442 11118
intro 11119
dne 11120
mp 4554 5350 11121
intro 11122
imp 1203 89
= 394 208
imp 11125 89
all 11126
spec 213 142 5350
mp 11124 11128 5350
= 5719 6
imp 11130 89
all 11131
imp 11132 89
imp 11133 1332
= 7 720
imp 11135 89
all 11136
imp 11137 89
= 7461 771
imp 7496 1404
imp 11140 89
imp 11141 89
imp 5889 11142
imp 11143 89
imp 11144 89
imp 11139 11145
imp 11146 89
imp 11147 89
all 11148
imp 11149 89
imp 11150 89
all 11151
imp 11152 89
imp 11153 89
all 11154
imp 11155 89
imp 11156 89
all 11157
imp 11158 89
imp 11138 11159
imp 11160 89
imp 11134 11161
imp 11162 89
= 5432 0
imp 11164 89
all 11165
imp 11166 89
imp 11167 1588
= 2 1197
imp 11169 89
all 11170
imp 11171 89
= 1478 1347
imp 1537 1684
imp 11174 89
imp 11175 89
imp 5477 11176
imp 11177 89
imp 11178 89
imp 11173 11179
imp 11180 89
imp 11181 89
all 11182
imp 11183 89
imp 11184 89
all 11185
imp 11186 89
imp 11187 89
all 11188
imp 11189 89
imp 11190 89
all 11191
imp 11192 89
imp 11172 11193
imp 11194 89
imp 11168 11195
imp 11196 89
* 800 6
+ 11198 0
= 7523 11199
imp 11200 89
all 11201
imp 11202 89
imp 11203 2800
+ 11199 1
= 11205 7521
imp 11206 89
all 11207
imp 11208 89
* 1257 591
+ 11210 0
+ 11211 127
= 11212 7539
* 3801 801
+ 11214 0
= 184 11215
imp 11216 89
all 11217
imp 11218 89
imp 11219 795
all 11220
all 11221
* 1212 1197
+ 11223 0
s 11224
* 11225 5
s 11226
= 592 11227
imp 11228 89
all 11229
imp 11230 89
* 1 11227
+ 11232 142
= 17 11233
imp 11234 89
all 11235
imp 11236 89
imp 11237 89
imp 11231 11238
imp 11239 89
imp 11240 89
imp 11222 11241
imp 11242 89
imp 11243 89
imp 770 11244
imp 11245 89
imp 11246 89
all 11247
imp 11248 89
imp 11249 89
all 11250
imp 11251 89
imp 11252 5625
imp 11253 89
imp 11254 89
imp 7577 11255
imp 11256 89
imp 11257 89
imp 11213 11258
imp 11259 89
imp 11260 89
all 11261
imp 11262 89
imp 11263 89
all 11264
imp 11265 89
imp 11266 89
all 11267
imp 11268 89
imp 11269 89
all 11270
imp 11271 89
imp 11209 11272
imp 11273 89
imp 11204 11274
imp 11275 89
= 755 800
imp 11277 89
all 11278
imp 11279 89
= 59 829
imp 11281 89
all 11282
imp 11283 89
= 1 800
imp 2968 11285
imp 11284 11286
all 11287
imp 11288 89
imp 11280 11289
imp 11290 89
= 755 829
imp 11292 89
all 11293
imp 11294 89
= 59 771
imp 11296 89
all 11297
imp 11298 89
= 1 829
imp 2968 11300
imp 11299 11301
all 11302
imp 11303 89
imp 11295 11304
imp 11305 89
= 246 829
imp 11307 89
all 11308
imp 11309 89
* 829 183
+ 11311 0
= 8153 11312
imp 11313 89
all 11314
imp 11315 89
imp 11316 1203
+ 11312 1
= 11318 5093
imp 11319 89
all 11320
imp 11321 89
* 1220 593
+ 11323 0
+ 11324 127
= 11325 5103
* 3270 1347
+ 11327 0
= 184 11328
imp 11329 89
all 11330
imp 11331 89
imp 11332 795
all 11333
all 11334
* 3251 837
+ 11336 0
s 11337
* 11338 5
s 11339
= 592 11340
imp 11341 89
all 11342
imp 11343 89
* 1 11340
+ 11345 142
= 17 11346
imp 11347 89
all 11348
imp 11349 89
imp 11350 89
imp 11344 11351
imp 11352 89
imp 11353 89
imp 11335 11354
imp 11355 89
imp 11356 89
imp 770 11357
imp 11358 89
imp 11359 89
all 11360
imp 11361 89
imp 11362 89
all 11363
imp 11364 89
imp 11365 1291
imp 11366 89
imp 11367 89
imp 8203 11368
imp 11369 89
imp 11370 89
imp 11326 11371
imp 11372 89
imp 11373 89
all 11374
imp 11375 89
imp 11376 89
all 11377
imp 11378 89
imp 11379 89
all 11380
imp 11381 89
imp 11382 89
all 11383
imp 11384 89
imp 11322 11385
imp 11386 89
imp 11317 11387
imp 11388 89
= 7031 0
imp 11390 89
all 11391
imp 11392 89
imp 11393 2800
= 2 837
imp 11395 89
all 11396
imp 11397 89
= 1478 1835
imp 1537 5625
imp 11400 89
imp 11401 89
imp 7076 11402
imp 11403 89
imp 11404 89
imp 11399 11405
imp 11406 89
imp 11407 89
all 11408
imp 11409 89
imp 11410 89
all 11411
imp 11412 89
imp 11413 89
all 11414
imp 11415 89
imp 11416 89
all 11417
imp 11418 89
imp 11398 11419
imp 11420 89
imp 11394 11421
imp 11422 89
= 5987 183
imp 11424 89
all 11425
imp 11426 89
imp 11427 206
= 8274 1257
imp 8309 905
imp 11430 89
imp 11431 89
imp 6151 11432
imp 11433 89
imp 11434 89
imp 11429 11435
imp 11436 89
imp 11437 89
all 11438
imp 11439 89
imp 11440 89
all 11441
imp 11442 89
imp 11443 89
all 11444
imp 11445 89
imp 11446 89
all 11447
imp 11448 89
imp 1483 11449
imp 11450 89
imp 11428 11451
imp 11452 89
imp 11453 8364
imp 11423 11454
imp 11389 11455
imp 11310 11456
imp 8146 11457
imp 8142 11458
imp 11306 11459
= 755 771
imp 11461 89
all 11462
imp 11463 89
= 59 1257
imp 11465 89
all 11466
imp 11467 89
= 1 771
imp 2968 11469
imp 11468 11470
all 11471
imp 11472 89
imp 11464 11473
imp 11474 89
= 246 771
imp 11476 89
all 11477
imp 11478 89
* 771 313
+ 11480 0
= 8629 11481
imp 11482 89
all 11483
imp 11484 89
imp 11485 8635
+ 11481 1
= 11487 4776
imp 11488 89
all 11489
imp 11490 89
* 1249 872
+ 11492 0
+ 11493 127
= 11494 4786
* 3269 1835
+ 11496 0
= 184 11497
imp 11498 89
all 11499
imp 11500 89
imp 11501 795
all 11502
all 11503
s 11215
* 11505 5
s 11506
= 592 11507
imp 11508 89
all 11509
imp 11510 89
* 1 11507
+ 11512 142
= 17 11513
imp 11514 89
all 11515
imp 11516 89
imp 11517 89
imp 11511 11518
imp 11519 89
imp 11520 89
imp 11504 11521
imp 11522 89
imp 11523 89
imp 770 11524
imp 11525 89
imp 11526 89
all 11527
imp 11528 89
imp 11529 89
all 11530
imp 11531 89
imp 11532 8723
imp 11533 89
imp 11534 89
imp 8680 11535
imp 11536 89
imp 11537 89
imp 11495 11538
imp 11539 89
imp 11540 89
all 11541
imp 11542 89
imp 11543 89
all 11544
imp 11545 89
imp 11546 89
all 11547
imp 11548 89
imp 11549 89
all 11550
imp 11551 89
imp 11491 11552
imp 11553 89
imp 11486 11554
imp 11555 89
= 8617 0
imp 11557 89
all 11558
imp 11559 89
imp 11560 1332
= 2 801
imp 11562 89
all 11563
imp 11564 89
= 1478 1258
imp 8792 4124
imp 11567 89
imp 11568 89
imp 11566 11569
imp 11570 89
imp 11571 89
all 11572
imp 11573 89
imp 11574 89
all 11575
imp 11576 89
imp 11577 89
all 11578
imp 11579 89
imp 11580 89
all 11581
imp 11582 89
imp 11565 11583
imp 11584 89
imp 11561 11585
imp 11586 89
= 4920 313
imp 11588 89
all 11589
imp 11590 89
imp 11591 206
= 695 829
imp 11593 89
all 11594
imp 11595 89
= 2240 1220
imp 5039 2279
imp 11598 89
imp 11599 89
imp 11597 11600
imp 11601 89
imp 11602 89
all 11603
imp 11604 89
imp 11605 89
all 11606
imp 11607 89
imp 11608 89
all 11609
imp 11610 89
imp 11611 89
all 11612
imp 11613 89
imp 11596 11614
imp 11615 89
imp 11592 11616
imp 11617 89
imp 11618 8855
imp 11587 11619
imp 11556 11620
imp 11479 11621
imp 8621 11622
imp 8616 11623
imp 11475 11624
all 11625
= 755 1257
imp 11627 89
all 11628
imp 11629 89
= 59 1220
imp 11631 89
all 11632
imp 11633 89
= 1 1257
imp 2968 11635
imp 11634 11636
all 11637
imp 11638 89
imp 11630 11639
imp 11640 89
= 246 1257
imp 11642 89
all 11643
imp 11644 89
= 9119 11211
imp 11646 89
all 11647
imp 11648 89
imp 11649 1588
+ 11211 1
= 11651 7539
imp 11652 89
all 11653
imp 11654 89
+ 11224 127
= 11656 5095
* 3259 1258
+ 11658 0
= 184 11659
imp 11660 89
all 11661
imp 11662 89
imp 11663 795
all 11664
all 11665
s 11328
* 11667 5
s 11668
= 592 11669
imp 11670 89
all 11671
imp 11672 89
* 1 11669
+ 11674 142
= 17 11675
imp 11676 89
all 11677
imp 11678 89
imp 11679 89
imp 11673 11680
imp 11681 89
imp 11682 89
imp 11666 11683
imp 11684 89
imp 11685 89
imp 770 11686
imp 11687 89
imp 11688 89
all 11689
imp 11690 89
imp 11691 89
all 11692
imp 11693 89
imp 11694 1684
imp 11695 89
imp 11696 89
imp 9167 11697
imp 11698 89
imp 11699 89
imp 11657 11700
imp 11701 89
imp 11702 89
all 11703
imp 11704 89
imp 11705 89
all 11706
imp 11707 89
imp 11708 89
all 11709
imp 11710 89
imp 11711 89
all 11712
imp 11713 89
imp 11655 11714
imp 11715 89
imp 11650 11716
imp 11717 89
= 9109 0
imp 11719 89
all 11720
imp 11721 89
imp 11722 1332
= 2 1347
imp 11724 89
all 11725
imp 11726 89
= 1478 1221
imp 9273 4124
imp 11729 89
imp 11730 89
imp 11728 11731
imp 11732 89
imp 11733 89
all 11734
imp 11735 89
imp 11736 89
all 11737
imp 11738 89
imp 11739 89
all 11740
imp 11741 89
imp 11742 89
all 11743
imp 11744 89
imp 11727 11745
imp 11746 89
imp 11723 11747
imp 11748 89
= 3895 591
imp 11750 89
all 11751
imp 11752 89
imp 11753 206
= 2061 1249
imp 3940 2100
imp 11756 89
imp 11757 89
imp 11755 11758
imp 11759 89
imp 11760 89
all 11761
imp 11762 89
imp 11763 89
all 11764
imp 11765 89
imp 11766 89
all 11767
imp 11768 89
imp 11769 89
all 11770
imp 11771 89
imp 6258 11772
imp 11773 89
imp 11754 11774
imp 11775 89
imp 11776 3972
imp 11749 11777
imp 11718 11778
imp 11645 11779
imp 9113 11780
imp 9108 11781
imp 11641 11782
all 11783
all 11784
= 755 1220
imp 11786 89
all 11787
imp 11788 89
= 59 1249
imp 11790 89
all 11791
imp 11792 89
= 1 1220
imp 2968 11794
imp 11793 11795
all 11796
imp 11797 89
imp 11789 11798
imp 11799 89
= 246 1220
imp 11801 89
all 11802
imp 11803 89
* 1220 591
+ 11805 0
= 9588 11806
imp 11807 89
all 11808
imp 11809 89
imp 11810 1588
+ 11806 1
= 11812 5103
imp 11813 89
all 11814
imp 11815 89
* 3251 1197
+ 11817 0
+ 11818 127
= 11819 4778
* 3258 1258
+ 11821 0
= 184 11822
imp 11823 89
all 11824
imp 11825 89
imp 11826 795
all 11827
all 11828
* 3269 1347
+ 11830 0
s 11831
* 11832 5
s 11833
= 592 11834
imp 11835 89
all 11836
imp 11837 89
* 1 11834
+ 11839 142
= 17 11840
imp 11841 89
all 11842
imp 11843 89
imp 11844 89
imp 11838 11845
imp 11846 89
imp 11847 89
imp 11829 11848
imp 11849 89
imp 11850 89
imp 770 11851
imp 11852 89
imp 11853 89
all 11854
imp 11855 89
imp 11856 89
all 11857
imp 11858 89
imp 11859 1684
imp 11860 89
imp 11861 89
imp 9638 11862
imp 11863 89
imp 11864 89
imp 11820 11865
imp 11866 89
imp 11867 89
all 11868
imp 11869 89
imp 11870 89
all 11871
imp 11872 89
imp 11873 89
all 11874
imp 11875 89
imp 11876 89
all 11877
imp 11878 89
imp 11816 11879
imp 11880 89
imp 11811 11881
imp 11882 89
= 9579 0
imp 11884 89
all 11885
imp 11886 89
imp 11887 1332
= 2 1835
imp 11889 89
all 11890
imp 11891 89
= 1478 3481
imp 9745 4124
imp 11894 89
imp 11895 89
imp 11893 11896
imp 11897 89
imp 11898 89
all 11899
imp 11900 89
imp 11901 89
all 11902
imp 11903 89
imp 11904 89
all 11905
imp 11906 89
imp 11907 89
all 11908
imp 11909 89
imp 11892 11910
imp 11911 89
imp 11888 11912
imp 11913 89
= 3364 591
imp 11915 89
all 11916
imp 11917 89
imp 11918 206
= 2061 1212
imp 3409 2100
imp 11921 89
imp 11922 89
imp 11920 11923
imp 11924 89
imp 11925 89
all 11926
imp 11927 89
imp 11928 89
all 11929
imp 11930 89
imp 11931 89
all 11932
imp 11933 89
imp 11934 89
all 11935
imp 11936 89
imp 3769 11937
imp 11938 89
imp 11919 11939
imp 11940 89
imp 11941 3441
imp 11914 11942
imp 11883 11943
imp 11804 11944
imp 9583 11945
imp 9578 11946
imp 11800 11947
all 11948
all 11949
all 11950
= 755 1249
imp 11952 89
all 11953
imp 11954 89
= 59 1212
imp 11956 89
all 11957
imp 11958 89
= 1 1249
imp 2968 11960
imp 11959 11961
all 11962
imp 11963 89
imp 11955 11964
imp 11965 89
= 4920 3269
imp 11967 89
all 11968
imp 11969 89
+ 3271 829
s 11971
+ 11972 1
= 11973 9846
imp 11974 89
all 11975
imp 11976 89
imp 11977 1588
= 9852 11971
imp 11979 89
all 11980
imp 11981 89
+ 7678 1220
= 9859 11983
+ 9862 3270
= 184 11985
imp 11986 89
all 11987
imp 11988 89
imp 11989 795
all 11990
all 11991
+ 8890 3251
s 11993
* 11994 5
s 11995
= 799 11996
imp 11997 89
all 11998
imp 11999 89
* 1 11996
+ 12001 394
= 17 12002
imp 12003 89
all 12004
imp 12005 89
imp 12006 89
imp 12000 12007
imp 12008 89
imp 12009 89
imp 11992 12010
imp 12011 89
imp 12012 89
imp 770 12013
imp 12014 89
imp 12015 89
all 12016
imp 12017 89
imp 12018 89
all 12019
imp 12020 89
imp 12021 9940
imp 12022 89
imp 12023 89
imp 11984 12024
imp 12025 89
imp 12026 89
all 12027
imp 12028 89
imp 12029 89
all 12030
imp 12031 89
imp 12032 89
all 12033
imp 12034 89
imp 12035 89
all 12036
imp 12037 89
imp 11982 12038
imp 12039 89
imp 11978 12040
imp 12041 89
imp 5060 10071
imp 12042 12043
imp 9843 12044
imp 11970 12045
all 12046
all 12047
all 12048
all 12049
all 12050
= 2123 1249
imp 12052 89
all 12053
imp 12054 89
= 246 1249
imp 12056 89
all 12057
imp 12058 89
+ 4213 593
s 12060
+ 12061 1
* 1249 591
+ 12063 0
= 12062 12064
imp 12065 89
all 12066
imp 12067 89
imp 12068 1588
+ 12064 1
= 12070 12060
imp 12071 89
all 12072
imp 12073 89
* 3801 1197
+ 12075 0
+ 12076 127
+ 7541 837
= 12077 12078
+ 7678 1221
= 184 12080
imp 12081 89
all 12082
imp 12083 89
imp 12084 795
all 12085
all 12086
+ 3792 1835
s 12088
* 12089 5
s 12090
= 799 12091
imp 12092 89
all 12093
imp 12094 89
* 1 12091
+ 12096 394
= 17 12097
imp 12098 89
all 12099
imp 12100 89
imp 12101 89
imp 12095 12102
imp 12103 89
imp 12104 89
imp 12087 12105
imp 12106 89
imp 12107 89
imp 770 12108
imp 12109 89
imp 12110 89
all 12111
imp 12112 89
imp 12113 89
all 12114
imp 12115 89
* 7677 1258
+ 12117 0
= 184 12118
imp 12119 89
all 12120
imp 12121 89
imp 12122 795
all 12123
all 12124
* 3259 1347
+ 12126 0
s 12127
* 12128 5
s 12129
= 592 12130
imp 12131 89
all 12132
imp 12133 89
* 1 12130
+ 12135 142
= 17 12136
imp 12137 89
all 12138
imp 12139 89
imp 12140 89
imp 12134 12141
imp 12142 89
imp 12143 89
imp 12125 12144
imp 12145 89
imp 12146 89
imp 770 12147
imp 12148 89
imp 12149 89
all 12150
imp 12151 89
imp 12152 89
all 12153
imp 12154 89
imp 12155 1684
imp 12156 89
imp 12157 89
imp 12116 12158
imp 12159 89
imp 12160 89
imp 12079 12161
imp 12162 89
imp 12163 89
all 12164
imp 12165 89
imp 12166 89
all 12167
imp 12168 89
imp 12169 89
all 12170
imp 12171 89
imp 12172 89
all 12173
imp 12174 89
imp 12074 12175
imp 12176 89
imp 12069 12177
imp 12178 89
= 7809 591
imp 12180 89
all 12181
imp 12182 89
imp 12183 206
= 2061 3251
imp 7854 2100
imp 12186 89
imp 12187 89
imp 12185 12188
imp 12189 89
imp 12190 89
all 12191
imp 12192 89
imp 12193 89
all 12194
imp 12195 89
imp 12196 89
all 12197
imp 12198 89
imp 12199 89
all 12200
imp 12201 89
imp 3234 12202
imp 12203 89
imp 12184 12204
imp 12205 89
imp 12206 7886
imp 5225 12207
imp 12179 12208
imp 12059 12209
imp 12055 12210
imp 12051 12211
imp 11966 12212
all 12213
all 12214
all 12215
all 12216
= 755 1212
imp 12218 89
all 12219
imp 12220 89
= 59 3251
imp 12222 89
all 12223
imp 12224 89
= 1 1212
imp 2968 12226
imp 12225 12227
all 12228
imp 12229 89
imp 12221 12230
imp 12231 89
= 4920 3259
imp 12233 89
all 12234
imp 12235 89
+ 7726 1
= 12237 10289
imp 12238 89
all 12239
imp 12240 89
imp 12241 1588
= 10295 7725
imp 12243 89
all 12244
imp 12245 89
* 7923 1249
+ 12247 1220
= 10302 12248
* 10305 3269
+ 12250 3270
= 184 12251
imp 12252 89
all 12253
imp 12254 89
imp 12255 795
all 12256
all 12257
* 9359 3801
+ 12259 3251
s 12260
* 12261 5
s 12262
= 799 12263
imp 12264 89
all 12265
imp 12266 89
* 1 12263
+ 12268 394
= 17 12269
imp 12270 89
all 12271
imp 12272 89
imp 12273 89
imp 12267 12274
imp 12275 89
imp 12276 89
imp 12258 12277
imp 12278 89
imp 12279 89
imp 770 12280
imp 12281 89
imp 12282 89
all 12283
imp 12284 89
imp 12285 89
all 12286
imp 12287 89
imp 12288 10385
imp 12289 89
imp 12290 89
imp 12249 12291
imp 12292 89
imp 12293 89
all 12294
imp 12295 89
imp 12296 89
all 12297
imp 12298 89
imp 12299 89
all 12300
imp 12301 89
imp 12302 89
all 12303
imp 12304 89
imp 12246 12305
imp 12306 89
imp 12242 12307
imp 12308 89
imp 3961 10484
imp 5060 12310
imp 12309 12311
imp 10284 12312
imp 12236 12313
all 12314
all 12315
all 12316
all 12317
all 12318
= 2123 1212
imp 12320 89
all 12321
imp 12322 89
= 246 1212
imp 12324 89
all 12325
imp 12326 89
* 1212 542
+ 12328 593
s 12329
+ 12330 1
* 1212 591
+ 12332 0
= 12331 12333
imp 12334 89
all 12335
imp 12336 89
imp 12337 1588
+ 12333 1
= 12339 12329
imp 12340 89
all 12341
imp 12342 89
* 3270 1197
+ 12344 0
+ 12345 127
* 3270 800
+ 12347 837
= 12346 12348
+ 12247 1221
= 184 12350
imp 12351 89
all 12352
imp 12353 89
imp 12354 795
all 12355
all 12356
+ 10637 1835
s 12358
* 12359 5
s 12360
= 799 12361
imp 12362 89
all 12363
imp 12364 89
* 1 12361
+ 12366 394
= 17 12367
imp 12368 89
all 12369
imp 12370 89
imp 12371 89
imp 12365 12372
imp 12373 89
imp 12374 89
imp 12357 12375
imp 12376 89
imp 12377 89
imp 770 12378
imp 12379 89
imp 12380 89
all 12381
imp 12382 89
imp 12383 89
all 12384
imp 12385 89
* 7923 1258
+ 12387 0
= 184 12388
imp 12389 89
all 12390
imp 12391 89
imp 12392 795
all 12393
all 12394
* 3258 1347
+ 12396 0
s 12397
* 12398 5
s 12399
= 592 12400
imp 12401 89
all 12402
imp 12403 89
* 1 12400
+ 12405 142
= 17 12406
imp 12407 89
all 12408
imp 12409 89
imp 12410 89
imp 12404 12411
imp 12412 89
imp 12413 89
imp 12395 12414
imp 12415 89
imp 12416 89
imp 770 12417
imp 12418 89
imp 12419 89
all 12420
imp 12421 89
imp 12422 89
all 12423
imp 12424 89
imp 12425 1684
imp 12426 89
imp 12427 89
imp 12386 12428
imp 12429 89
imp 12430 89
imp 12349 12431
imp 12432 89
imp 12433 89
all 12434
imp 12435 89
imp 12436 89
all 12437
imp 12438 89
imp 12439 89
all 12440
imp 12441 89
imp 12442 89
all 12443
imp 12444 89
imp 12343 12445
imp 12446 89
imp 12338 12447
imp 12448 89
imp 5256 8132
imp 5225 12450
imp 12449 12451
imp 12327 12452
imp 12323 12453
imp 12319 12454
imp 12232 12455
all 12456
all 12457
all 12458
all 12459
all 12460
spec 5269 720 5350
spec 12461 549 12462
spec 12217 542 12463
spec 11951 1 12464
spec 11785 127 12465
spec 11626 17 12466
spec 11460 5 12467
mp 11291 12468 5350
mp 7896 12469 5350
mp 7650 12470 5350
subst 10933 142 0 5350 5350
mp 6377 12471 12472
* 720 208
+ 12474 0
= 10971 1
+ 12474 142
+ 11198 394
+ 11198 1
= 12478 12479
refl 12477
law 12481
subst 12480 142 0 5350 12482
+ 4546 394
= 10971 12484
subst 12485 394 208 5350 10975
subst 12476 12477 12475 12483 12486
subst 10969 4397 12475 12487 11039
mp 11276 12473 12488
subst 11075 142 0 5350 11112
mp 11197 12489 12490
= 5987 5
imp 12492 89
all 12493
imp 12494 89
imp 12495 1588
= 8 800
imp 12497 89
all 12498
imp 12499 89
= 1912 1257
imp 1961 1684
imp 12502 89
imp 12503 89
imp 6151 12504
imp 12505 89
imp 12506 89
imp 12501 12507
imp 12508 89
imp 12509 89
all 12510
imp 12511 89
imp 12512 89
all 12513
imp 12514 89
imp 12515 89
all 12516
imp 12517 89
imp 12518 89
all 12519
imp 12520 89
imp 12500 12521
imp 12522 89
imp 12496 12523
imp 12524 89
= 7 549
imp 12526 89
all 12527
imp 12528 89
imp 12529 1588
= 5915 5
imp 12531 89
all 12532
imp 12533 89
= 5920 142
imp 5945 1684
imp 12536 89
imp 12537 89
imp 1513 12538
imp 12539 89
imp 12540 89
imp 12535 12541
imp 12542 89
imp 12543 89
all 12544
imp 12545 89
imp 12546 89
all 12547
imp 12548 89
imp 12549 89
all 12550
imp 12551 89
imp 12552 89
all 12553
imp 12554 89
imp 12534 12555
imp 12556 89
imp 12530 12557
imp 12558 89
refl 549
law 12560
subst 12559 549 549 12561 5350
subst 12525 394 208 5350 12562
mp 11163 12491 12563
mp 7451 5350 12564
intro 12565
gen 12566
mp 11127 11129 12567
intro 12568
dne 12569
mp 4554 5350 12570
intro 12571
= 1198 0
imp 12573 89
all 12574
imp 12575 89
imp 12576 206
= 2 549
imp 12578 89
all 12579
imp 12580 89
= 1478 829
imp 1248 4353
imp 12583 89
imp 12584 89
imp 12582 12585
imp 12586 89
imp 12587 89
all 12588
imp 12589 89
imp 12590 89
all 12591
imp 12592 89
imp 12593 89
all 12594
imp 12595 89
imp 12596 89
all 12597
imp 12598 89
imp 12581 12599
imp 12600 89
imp 12577 12601
imp 12602 89
= 3617 0
imp 12604 89
all 12605
imp 12606 89
imp 12607 1332
= 2 872
imp 12609 89
all 12610
imp 12611 89
= 1478 801
imp 3662 4124
imp 12614 89
imp 12615 89
imp 12613 12616
imp 12617 89
imp 12618 89
all 12619
imp 12620 89
imp 12621 89
all 12622
imp 12623 89
imp 12624 89
all 12625
imp 12626 89
imp 12627 89
all 12628
imp 12629 89
imp 12612 12630
imp 12631 89
imp 12608 12632
imp 12633 89
+ 5521 0
= 4762 12635
imp 12636 89
all 12637
imp 12638 89
imp 12639 1588
+ 12635 1
= 12641 4760
imp 12642 89
all 12643
imp 12644 89
+ 5540 0
+ 12646 127
= 12647 4776
+ 5543 0
= 184 12649
imp 12650 89
all 12651
imp 12652 89
imp 12653 795
all 12654
all 12655
s 4252
* 12657 5
s 12658
= 592 12659
imp 12660 89
all 12661
imp 12662 89
* 1 12659
+ 12664 142
= 17 12665
imp 12666 89
all 12667
imp 12668 89
imp 12669 89
imp 12663 12670
imp 12671 89
imp 12672 89
imp 12656 12673
imp 12674 89
imp 12675 89
imp 770 12676
imp 12677 89
imp 12678 89
all 12679
imp 12680 89
imp 12681 89
all 12682
imp 12683 89
imp 12684 1684
imp 12685 89
imp 12686 89
imp 4814 12687
imp 12688 89
imp 12689 89
imp 12648 12690
imp 12691 89
imp 12692 89
all 12693
imp 12694 89
imp 12695 89
all 12696
imp 12697 89
imp 12698 89
all 12699
imp 12700 89
imp 12701 89
all 12702
imp 12703 89
imp 12645 12704
imp 12705 89
imp 12640 12706
imp 12707 89
= 7523 4209
imp 12709 89
all 12710
imp 12711 89
imp 12712 2800
+ 4209 1
= 12714 7521
imp 12715 89
all 12716
imp 12717 89
+ 4261 127
= 12719 7539
+ 5748 0
= 184 12721
imp 12722 89
all 12723
imp 12724 89
imp 12725 795
all 12726
all 12727
+ 1601 0
s 12729
* 12730 5
s 12731
= 592 12732
imp 12733 89
all 12734
imp 12735 89
* 1 12732
+ 12737 142
= 17 12738
imp 12739 89
all 12740
imp 12741 89
imp 12742 89
imp 12736 12743
imp 12744 89
imp 12745 89
imp 12728 12746
imp 12747 89
imp 12748 89
imp 770 12749
imp 12750 89
imp 12751 89
all 12752
imp 12753 89
imp 12754 89
all 12755
imp 12756 89
imp 12757 5625
imp 12758 89
imp 12759 89
imp 7577 12760
imp 12761 89
imp 12762 89
imp 12720 12763
imp 12764 89
imp 12765 89
all 12766
imp 12767 89
imp 12768 89
all 12769
imp 12770 89
imp 12771 89
all 12772
imp 12773 89
imp 12774 89
all 12775
imp 12776 89
imp 12718 12777
imp 12778 89
imp 12713 12779
imp 12780 89
= 5719 0
imp 12782 89
all 12783
imp 12784 89
imp 12785 206
= 2 720
imp 12787 89
all 12788
imp 12789 89
= 1478 771
imp 5889 4353
imp 12792 89
imp 12793 89
imp 12791 12794
imp 12795 89
imp 12796 89
all 12797
imp 12798 89
imp 12799 89
all 12800
imp 12801 89
imp 12802 89
all 12803
imp 12804 89
imp 12805 89
all 12806
imp 12807 89
imp 12790 12808
imp 12809 89
imp 12786 12810
imp 12811 89
+ 161 5972
= 7443 12813
imp 12814 89
all 12815
imp 12816 89
imp 12817 89
all 12818
imp 12819 89
imp 12812 12820
imp 11197 12821
imp 12781 12822
+ 1598 0
= 8153 12824
imp 12825 89
all 12826
imp 12827 89
imp 12828 1203
+ 12824 1
= 12830 5093
imp 12831 89
all 12832
imp 12833 89
+ 1610 0
+ 12835 127
= 12836 5103
+ 6010 0
= 184 12838
imp 12839 89
all 12840
imp 12841 89
imp 12842 795
all 12843
all 12844
s 12649
* 12846 5
s 12847
= 592 12848
imp 12849 89
all 12850
imp 12851 89
* 1 12848
+ 12853 142
= 17 12854
imp 12855 89
all 12856
imp 12857 89
imp 12858 89
imp 12852 12859
imp 12860 89
imp 12861 89
imp 12845 12862
imp 12863 89
imp 12864 89
imp 770 12865
imp 12866 89
imp 12867 89
all 12868
imp 12869 89
imp 12870 89
all 12871
imp 12872 89
imp 12873 1291
imp 12874 89
imp 12875 89
imp 8203 12876
imp 12877 89
imp 12878 89
imp 12837 12879
imp 12880 89
imp 12881 89
all 12882
imp 12883 89
imp 12884 89
all 12885
imp 12886 89
imp 12887 89
all 12888
imp 12889 89
imp 12890 89
all 12891
imp 12892 89
imp 12834 12893
imp 12894 89
imp 12829 12895
imp 12896 89
imp 11393 1332
imp 7076 4124
imp 12899 89
imp 12900 89
imp 11399 12901
imp 12902 89
imp 12903 89
all 12904
imp 12905 89
imp 12906 89
all 12907
imp 12908 89
imp 12909 89
all 12910
imp 12911 89
imp 12912 89
all 12913
imp 12914 89
imp 11398 12915
imp 12916 89
imp 12898 12917
imp 12918 89
= 5987 0
imp 12920 89
all 12921
imp 12922 89
imp 12923 206
= 2 800
imp 12925 89
all 12926
imp 12927 89
= 1478 1257
imp 6151 4353
imp 12930 89
imp 12931 89
imp 12929 12932
imp 12933 89
imp 12934 89
all 12935
imp 12936 89
imp 12937 89
all 12938
imp 12939 89
imp 12940 89
all 12941
imp 12942 89
imp 12943 89
all 12944
imp 12945 89
imp 12928 12946
imp 12947 89
imp 12924 12948
imp 12949 89
imp 12950 3722
imp 12919 12951
imp 12897 12952
all 12953
= 8629 12646
imp 12955 89
all 12956
imp 12957 89
imp 12958 1588
+ 12646 1
= 12960 4776
imp 12961 89
all 12962
imp 12963 89
+ 4252 127
= 12965 4786
+ 6275 0
= 184 12967
imp 12968 89
all 12969
imp 12970 89
imp 12971 795
all 12972
all 12973
s 12721
* 12975 5
s 12976
= 592 12977
imp 12978 89
all 12979
imp 12980 89
* 1 12977
+ 12982 142
= 17 12983
imp 12984 89
all 12985
imp 12986 89
imp 12987 89
imp 12981 12988
imp 12989 89
imp 12990 89
imp 12974 12991
imp 12992 89
imp 12993 89
imp 770 12994
imp 12995 89
imp 12996 89
all 12997
imp 12998 89
imp 12999 89
all 13000
imp 13001 89
imp 13002 1684
imp 13003 89
imp 13004 89
imp 8680 13005
imp 13006 89
imp 13007 89
imp 12966 13008
imp 13009 89
imp 13010 89
all 13011
imp 13012 89
imp 13013 89
all 13014
imp 13015 89
imp 13016 89
all 13017
imp 13018 89
imp 13019 89
all 13020
imp 13021 89
imp 12964 13022
imp 13023 89
imp 12959 13024
imp 13025 89
= 4920 0
imp 13027 89
all 13028
imp 13029 89
imp 13030 206
= 2 829
imp 13032 89
all 13033
imp 13034 89
= 1478 1220
imp 5039 4353
imp 13037 89
imp 13038 89
imp 13036 13039
imp 13040 89
imp 13041 89
all 13042
imp 13043 89
imp 13044 89
all 13045
imp 13046 89
imp 13047 89
all 13048
imp 13049 89
imp 13050 89
all 13051
imp 13052 89
imp 13035 13053
imp 13054 89
imp 13031 13055
imp 13056 89
imp 13057 6444
imp 11587 13058
imp 13026 13059
all 13060
all 13061
+ 3770 142
s 13063
+ 13064 1
= 13065 4261
imp 13066 89
all 13067
imp 13068 89
imp 13069 1588
+ 4261 1
= 13071 13063
imp 13072 89
all 13073
imp 13074 89
+ 12729 127
+ 3789 549
= 13076 13077
+ 3792 1257
= 184 13079
imp 13080 89
all 13081
imp 13082 89
imp 13083 795
all 13084
all 13085
+ 3802 829
s 13087
* 13088 5
s 13089
= 799 13090
imp 13091 89
all 13092
imp 13093 89
* 1 13090
+ 13095 394
= 17 13096
imp 13097 89
all 13098
imp 13099 89
imp 13100 89
imp 13094 13101
imp 13102 89
imp 13103 89
imp 13086 13104
imp 13105 89
imp 13106 89
imp 770 13107
imp 13108 89
imp 13109 89
all 13110
imp 13111 89
imp 13112 89
all 13113
imp 13114 89
+ 6469 0
= 184 13116
imp 13117 89
all 13118
imp 13119 89
imp 13120 795
all 13121
all 13122
s 12838
* 13124 5
s 13125
= 592 13126
imp 13127 89
all 13128
imp 13129 89
* 1 13126
+ 13131 142
= 17 13132
imp 13133 89
all 13134
imp 13135 89
imp 13136 89
imp 13130 13137
imp 13138 89
imp 13139 89
imp 13123 13140
imp 13141 89
imp 13142 89
imp 770 13143
imp 13144 89
imp 13145 89
all 13146
imp 13147 89
imp 13148 89
all 13149
imp 13150 89
imp 13151 1684
imp 13152 89
imp 13153 89
imp 13115 13154
imp 13155 89
imp 13156 89
imp 13078 13157
imp 13158 89
imp 13159 89
all 13160
imp 13161 89
imp 13162 89
all 13163
imp 13164 89
imp 13165 89
all 13166
imp 13167 89
imp 13168 89
all 13169
imp 13170 89
imp 13075 13171
imp 13172 89
imp 13070 13173
imp 13174 89
= 3895 0
imp 13176 89
all 13177
imp 13178 89
imp 13179 206
= 2 771
imp 13181 89
all 13182
imp 13183 89
= 1478 1249
imp 3940 4353
imp 13186 89
imp 13187 89
imp 13185 13188
imp 13189 89
imp 13190 89
all 13191
imp 13192 89
imp 13193 89
all 13194
imp 13195 89
imp 13196 89
all 13197
imp 13198 89
imp 13199 89
all 13200
imp 13201 89
imp 13184 13202
imp 13203 89
imp 13180 13204
imp 13205 89
imp 13206 3972
imp 4340 13207
imp 13175 13208
all 13209
all 13210
all 13211
s 3240
+ 13213 1
= 13214 12835
imp 13215 89
all 13216
imp 13217 89
imp 13218 1588
+ 12835 1
= 13220 3240
imp 13221 89
all 13222
imp 13223 89
+ 12649 127
= 13225 3253
= 799 3314
imp 13227 89
all 13228
imp 13229 89
+ 3319 394
= 17 13231
imp 13232 89
all 13233
imp 13234 89
imp 13235 89
imp 13230 13236
imp 13237 89
imp 13238 89
imp 3309 13239
imp 13240 89
imp 13241 89
imp 770 13242
imp 13243 89
imp 13244 89
all 13245
imp 13246 89
imp 13247 89
all 13248
imp 13249 89
+ 6550 0
= 184 13251
imp 13252 89
all 13253
imp 13254 89
imp 13255 795
all 13256
all 13257
s 12967
* 13259 5
s 13260
= 592 13261
imp 13262 89
all 13263
imp 13264 89
* 1 13261
+ 13266 142
= 17 13267
imp 13268 89
all 13269
imp 13270 89
imp 13271 89
imp 13265 13272
imp 13273 89
imp 13274 89
imp 13258 13275
imp 13276 89
imp 13277 89
imp 770 13278
imp 13279 89
imp 13280 89
all 13281
imp 13282 89
imp 13283 89
all 13284
imp 13285 89
imp 13286 1684
imp 13287 89
imp 13288 89
imp 13250 13289
imp 13290 89
imp 13291 89
imp 13226 13292
imp 13293 89
imp 13294 89
all 13295
imp 13296 89
imp 13297 89
all 13298
imp 13299 89
imp 13300 89
all 13301
imp 13302 89
imp 13303 89
all 13304
imp 13305 89
imp 13224 13306
imp 13307 89
imp 13219 13308
imp 13309 89
imp 4374 3441
imp 4340 13311
imp 13310 13312
all 13313
all 13314
all 13315
all 13316
spec 4382 549 5350
spec 13317 542 13318
spec 13212 593 13319
spec 13062 17 13320
spec 12954 5 13321
spec 12823 1 13322
= 7523 5
imp 13324 89
all 13325
imp 13326 89
imp 13327 2800
= 8 7521
imp 13329 89
all 13330
imp 13331 89
= 1912 7539
imp 7577 11054
imp 13334 89
imp 13335 89
imp 13333 13336
imp 13337 89
imp 13338 89
all 13339
imp 13340 89
imp 13341 89
all 13342
imp 13343 89
imp 13344 89
all 13345
imp 13346 89
imp 13347 89
all 13348
imp 13349 89
imp 13332 13350
imp 13351 89
imp 13328 13352
imp 13353 89
* 549 142
+ 13355 127
+ 1578 0
= 4397 1
+ 1578 127
+ 5521 142
+ 5521 1
= 13360 13361
refl 13359
law 13363
subst 13362 127 0 5350 13364
+ 1889 142
= 4397 13366
refl 13356
law 13368
subst 13367 142 0 5350 13369
subst 13358 13359 13357 13365 13370
= 7 10971
imp 13372 89
all 13373
imp 13374 89
imp 13375 2800
+ 10971 1
= 13377 5
imp 13378 89
all 13379
imp 13380 89
+ 7536 720
+ 13382 127
= 13383 142
+ 7578 1220
= 184 13385
imp 13386 89
all 13387
imp 13388 89
imp 13389 795
all 13390
all 13391
+ 7587 771
s 13393
* 13394 5
s 13395
= 592 13396
imp 13397 89
all 13398
imp 13399 89
* 1 13396
+ 13401 142
= 17 13402
imp 13403 89
all 13404
imp 13405 89
imp 13406 89
imp 13400 13407
imp 13408 89
imp 13409 89
imp 13392 13410
imp 13411 89
imp 13412 89
imp 770 13413
imp 13414 89
imp 13415 89
all 13416
imp 13417 89
imp 13418 89
all 13419
imp 13420 89
imp 13421 5625
imp 13422 89
imp 13423 89
imp 1513 13424
imp 13425 89
imp 13426 89
imp 13384 13427
imp 13428 89
imp 13429 89
all 13430
imp 13431 89
imp 13432 89
all 13433
imp 13434 89
imp 13435 89
all 13436
imp 13437 89
imp 13438 89
all 13439
imp 13440 89
imp 13381 13441
imp 13442 89
imp 13376 13443
imp 13444 89
refl 5074
law 13446
subst 13445 5074 5074 13447 5350
subst 13354 13356 13357 13371 13448
mp 12708 13323 13449
= 5432 5
imp 13451 89
all 13452
imp 13453 89
imp 13454 1588
= 8 1197
imp 13456 89
all 13457
imp 13458 89
= 1912 1347
imp 5477 12504
imp 13461 89
imp 13462 89
imp 13460 13463
imp 13464 89
imp 13465 89
all 13466
imp 13467 89
imp 13468 89
all 13469
imp 13470 89
imp 13471 89
all 13472
imp 13473 89
imp 13474 89
all 13475
imp 13476 89
imp 13459 13477
imp 13478 89
imp 13455 13479
imp 13480 89
imp 2756 1588
= 1797 5
imp 13483 89
all 13484
imp 13485 89
= 1802 142
imp 1513 5653
imp 13488 89
imp 13489 89
imp 13487 13490
imp 13491 89
imp 13492 89
all 13493
imp 13494 89
imp 13495 89
all 13496
imp 13497 89
imp 13498 89
all 13499
imp 13500 89
imp 13501 89
all 13502
imp 13503 89
imp 13486 13504
imp 13505 89
imp 13482 13506
imp 13507 89
refl 593
law 13509
subst 13508 593 593 13510 5350
subst 13481 127 0 5350 13511
mp 12634 13450 13512
= 5719 5
imp 13514 89
all 13515
imp 13516 89
imp 13517 1332
= 8 720
imp 13519 89
all 13520
imp 13521 89
= 1912 771
imp 1961 1404
imp 13524 89
imp 13525 89
imp 5889 13526
imp 13527 89
imp 13528 89
imp 13523 13529
imp 13530 89
imp 13531 89
all 13532
imp 13533 89
imp 13534 89
all 13535
imp 13536 89
imp 13537 89
all 13538
imp 13539 89
imp 13540 89
all 13541
imp 13542 89
imp 13522 13543
imp 13544 89
imp 13518 13545
imp 13546 89
imp 11079 1332
imp 1513 5892
imp 13549 89
imp 13550 89
imp 11085 13551
imp 13552 89
imp 13553 89
all 13554
imp 13555 89
imp 13556 89
all 13557
imp 13558 89
imp 13559 89
all 13560
imp 13561 89
imp 13562 89
all 13563
imp 13564 89
imp 11084 13565
imp 13566 89
imp 13548 13567
imp 13568 89
refl 542
law 13570
subst 13569 542 542 13571 5350
subst 13547 142 0 5350 13572
mp 12603 13513 13573
mp 4554 5350 13574
intro 13575
mp 11124 12572 13576
intro 13577
dne 13578
mp 4554 5350 13579
intro 13580
mp 7437 11123 13581
intro 13582
dne 13583
intro 13584
intro 13585
intro 13586
intro 13587
intro 13588
gen 13589
gen 13590
gen 13591
gen 13592
gen 13593
intro 13594
intro 13595
gen 13596
gen 13597
gen 13598
mp 5346 7436 13599
intro 13600
= 549 208
imp 13602 89
all 13603
= 542 0
imp 13605 89
spec 213 542 5350
= 0 542
= 0 1
imp 13609 89
imp 259 13610
spec 204 0 5350
spec 13611 542 13612
= 246 754
imp 13614 89
all 13615
imp 13616 89
imp 2967 259
imp 13617 13618
imp 123 259
imp 255 13620
all 13621
spec 140 51 5350
spec 13622 754 13623
spec 13619 542 13624
spec 117 51 5350
mp 13617 13625 13626
mp 3215 5350 5350
intro 13628
intro 13629
mp 3225 5350 13630
intro 13631
dne 13632
mp 3215 13627 13633
mp 3456 13613 13634
subst 3220 542 0 5350 13571
mp 13608 13635 13636
intro 13637
mp 13606 13607 13638
+ 2747 4546
= 5705 13640
imp 13641 89
all 13642
imp 13643 89
imp 13644 89
all 13645
imp 13646 89
s 4211
+ 13648 1
+ 7524 17
= 13649 13650
imp 13651 89
all 13652
imp 13653 89
imp 13654 206
+ 13650 1
= 13656 4211
imp 13657 89
all 13658
imp 13659 89
+ 7536 394
+ 13661 127
= 13662 4222
= 184 7675
imp 13664 89
all 13665
imp 13666 89
imp 13667 795
all 13668
all 13669
* 7905 5
s 13671
= 799 13672
imp 13673 89
all 13674
imp 13675 89
* 1 13672
+ 13677 394
= 17 13678
imp 13679 89
all 13680
imp 13681 89
imp 13682 89
imp 13676 13683
imp 13684 89
imp 13685 89
imp 13670 13686
imp 13687 89
imp 13688 89
imp 770 13689
imp 13690 89
imp 13691 89
all 13692
imp 13693 89
imp 13694 89
all 13695
imp 13696 89
+ 7578 829
= 184 13698
imp 13699 89
all 13700
imp 13701 89
imp 13702 795
all 13703
all 13704
+ 7587 720
s 13706
* 13707 5
s 13708
= 592 13709
imp 13710 89
all 13711
imp 13712 89
* 1 13709
+ 13714 142
= 17 13715
imp 13716 89
all 13717
imp 13718 89
imp 13719 89
imp 13713 13720
imp 13721 89
imp 13722 89
imp 13705 13723
imp 13724 89
imp 13725 89
imp 770 13726
imp 13727 89
imp 13728 89
all 13729
imp 13730 89
imp 13731 89
all 13732
imp 13733 89
imp 13734 905
imp 13735 89
imp 13736 89
imp 13697 13737
imp 13738 89
imp 13739 89
imp 13663 13740
imp 13741 89
imp 13742 89
all 13743
imp 13744 89
imp 13745 89
all 13746
imp 13747 89
imp 13748 89
all 13749
imp 13750 89
imp 13751 89
all 13752
imp 13753 89
imp 13660 13754
imp 13755 89
imp 13655 13756
imp 13757 89
imp 13758 89
all 13759
+ 5092 720
s 13761
+ 13762 1
= 13763 17
imp 13764 89
all 13765
imp 13766 89
imp 13767 206
= 25 13761
imp 13769 89
all 13770
imp 13771 89
= 752 4641
= 184 4945
imp 13774 89
all 13775
imp 13776 89
imp 13777 795
all 13778
all 13779
* 8379 5
s 13781
= 799 13782
imp 13783 89
all 13784
imp 13785 89
* 1 13782
+ 13787 394
= 17 13788
imp 13789 89
all 13790
imp 13791 89
imp 13792 89
imp 13786 13793
imp 13794 89
imp 13795 89
imp 13780 13796
imp 13797 89
imp 13798 89
imp 770 13799
imp 13800 89
imp 13801 89
all 13802
imp 13803 89
imp 13804 89
all 13805
imp 13806 89
imp 13807 908
imp 13808 89
imp 13809 89
imp 13773 13810
imp 13811 89
imp 13812 89
all 13813
imp 13814 89
imp 13815 89
all 13816
imp 13817 89
imp 13818 89
all 13819
imp 13820 89
imp 13821 89
all 13822
imp 13823 89
imp 13772 13824
imp 13825 89
imp 13768 13826
imp 13827 89
imp 13828 89
all 13829
imp 13830 89
+ 13355 1
+ 3699 394
spec 2369 13833 5350
spec 13831 13832 13834
+ 3704 5972
= 5971 13836
imp 13837 89
all 13838
imp 13839 89
imp 13840 89
all 13841
imp 13842 89
= 13763 5090
imp 13844 89
all 13845
imp 13846 89
imp 13847 206
+ 5090 1
= 13849 13761
imp 13850 89
all 13851
imp 13852 89
+ 5142 127
= 13854 4641
* 3270 5371
+ 13856 0
= 184 13857
imp 13858 89
all 13859
imp 13860 89
imp 13861 795
all 13862
all 13863
* 3251 1221
+ 13865 0
s 13866
* 13867 5
s 13868
= 592 13869
imp 13870 89
all 13871
imp 13872 89
* 1 13869
+ 13874 142
= 17 13875
imp 13876 89
all 13877
imp 13878 89
imp 13879 89
imp 13873 13880
imp 13881 89
imp 13882 89
imp 13864 13883
imp 13884 89
imp 13885 89
imp 770 13886
imp 13887 89
imp 13888 89
all 13889
imp 13890 89
imp 13891 89
all 13892
imp 13893 89
imp 13894 905
imp 13895 89
imp 13896 89
imp 13807 13897
imp 13898 89
imp 13899 89
imp 13855 13900
imp 13901 89
imp 13902 89
all 13903
imp 13904 89
imp 13905 89
all 13906
imp 13907 89
imp 13908 89
all 13909
imp 13910 89
imp 13911 89
all 13912
imp 13913 89
imp 13853 13914
imp 13915 89
imp 13848 13916
imp 13917 89
imp 13918 89
all 13919
s 4412
+ 13921 1
= 13922 17
imp 13923 89
all 13924
imp 13925 89
imp 13926 206
= 25 4412
imp 13928 89
all 13929
imp 13930 89
= 752 4214
= 184 4662
imp 13933 89
all 13934
imp 13935 89
imp 13936 795
all 13937
all 13938
* 8871 5
s 13940
= 799 13941
imp 13942 89
all 13943
imp 13944 89
* 1 13941
+ 13946 394
= 17 13947
imp 13948 89
all 13949
imp 13950 89
imp 13951 89
imp 13945 13952
imp 13953 89
imp 13954 89
imp 13939 13955
imp 13956 89
imp 13957 89
imp 770 13958
imp 13959 89
imp 13960 89
all 13961
imp 13962 89
imp 13963 89
all 13964
imp 13965 89
imp 13966 908
imp 13967 89
imp 13968 89
imp 13932 13969
imp 13970 89
imp 13971 89
all 13972
imp 13973 89
imp 13974 89
all 13975
imp 13976 89
imp 13977 89
all 13978
imp 13979 89
imp 13980 89
all 13981
imp 13982 89
imp 13931 13983
imp 13984 89
imp 13927 13985
imp 13986 89
imp 13987 89
all 13988
imp 13989 89
* 720 593
+ 13991 0
spec 2369 4393 5350
spec 13990 13992 13993
+ 4192 3705
= 3703 13995
imp 13996 89
all 13997
imp 13998 89
imp 13999 89
all 14000
imp 14001 89
= 5987 142
imp 14003 89
all 14004
imp 14005 89
imp 14006 206
= 143 800
imp 14008 89
all 14009
imp 14010 89
= 1718 1257
imp 6151 3105
imp 14013 89
imp 14014 89
imp 14012 14015
imp 14016 89
imp 14017 89
all 14018
imp 14019 89
imp 14020 89
all 14021
imp 14022 89
imp 14023 89
all 14024
imp 14025 89
imp 14026 89
all 14027
imp 14028 89
imp 14011 14029
imp 14030 89
imp 14007 14031
imp 14032 89
imp 14033 89
all 14034
= 4920 17
imp 14036 89
all 14037
imp 14038 89
imp 14039 206
= 25 829
imp 14041 89
all 14042
imp 14043 89
= 752 1220
imp 5039 908
imp 14046 89
imp 14047 89
imp 14045 14048
imp 14049 89
imp 14050 89
all 14051
imp 14052 89
imp 14053 89
all 14054
imp 14055 89
imp 14056 89
all 14057
imp 14058 89
imp 14059 89
all 14060
imp 14061 89
imp 14044 14062
imp 14063 89
imp 14040 14064
imp 14065 89
imp 14066 89
all 14067
imp 14068 89
spec 2369 549 5350
spec 14069 17 14070
+ 720 6434
+ 3699 6436
= 14072 14073
imp 14074 89
all 14075
imp 14076 89
imp 14077 89
all 14078
imp 14079 89
imp 13057 89
all 14081
= 3895 17
imp 14083 89
all 14084
imp 14085 89
imp 14086 206
= 25 771
imp 14088 89
all 14089
imp 14090 89
= 752 1249
imp 3940 908
imp 14093 89
imp 14094 89
imp 14092 14095
imp 14096 89
imp 14097 89
all 14098
imp 14099 89
imp 14100 89
all 14101
imp 14102 89
imp 14103 89
all 14104
imp 14105 89
imp 14106 89
all 14107
imp 14108 89
imp 14091 14109
imp 14110 89
imp 14087 14111
imp 14112 89
imp 14113 89
all 14114
imp 14115 89
spec 2369 720 5350
spec 14116 0 14117
+ 800 3962
+ 4392 3964
= 14119 14120
imp 14121 89
all 14122
imp 14123 89
imp 14124 89
all 14125
imp 14126 89
imp 9826 89
all 14128
= 7809 17
imp 14130 89
all 14131
imp 14132 89
imp 14133 206
= 25 1220
imp 14135 89
all 14136
imp 14137 89
= 752 3251
imp 7854 908
imp 14140 89
imp 14141 89
imp 14139 14142
imp 14143 89
imp 14144 89
all 14145
imp 14146 89
imp 14147 89
all 14148
imp 14149 89
imp 14150 89
all 14151
imp 14152 89
imp 14153 89
all 14154
imp 14155 89
imp 14138 14156
imp 14157 89
imp 14134 14158
imp 14159 89
imp 14160 89
all 14161
imp 14162 89
spec 2369 829 5350
spec 14163 720 14164
+ 829 3431
+ 3724 3433
= 14166 14167
imp 14168 89
all 14169
imp 14170 89
imp 14171 89
all 14172
imp 14173 89
+ 394 3431
* 127 720
+ 14176 3433
= 14175 14177
imp 14178 89
all 14179
imp 14180 89
imp 14181 89
all 14182
imp 14183 89
+ 542 3431
+ 161 3433
= 14185 14186
imp 14187 89
all 14188
imp 14189 89
imp 14190 89
all 14191
imp 14192 89
* 5 542
+ 70 14194
= 3699 14195
= 720 1912
= 800 2165
+ 163 70
= 4392 14199
+ 549 7876
* 394 127
+ 14202 7878
= 14201 14203
imp 14204 89
all 14205
imp 14206 89
imp 14207 89
all 14208
imp 14209 89
+ 542 7876
+ 161 7878
= 14211 14212
imp 14213 89
all 14214
imp 14215 89
imp 14216 89
all 14217
imp 14218 89
+ 771 7876
+ 5092 7878
= 14220 14221
imp 14222 89
all 14223
imp 14224 89
imp 14225 89
all 14226
imp 14227 89
imp 14219 14228
imp 14210 14229
imp 14200 14230
imp 14198 14231
+ 542 394
= 829 14233
+ 161 59
= 3724 14235
+ 720 8122
* 542 142
+ 14238 8124
= 14237 14239
imp 14240 89
all 14241
imp 14242 89
imp 14243 89
all 14244
imp 14245 89
+ 549 8122
= 14247 8125
imp 14248 89
all 14249
imp 14250 89
imp 14251 89
all 14252
imp 14253 89
+ 1257 8122
+ 4411 8124
= 14255 14256
imp 14257 89
all 14258
imp 14259 89
imp 14260 89
all 14261
imp 14262 89
imp 14254 14263
imp 14246 14264
imp 14236 14265
imp 14234 14266
all 14267
+ 549 542
= 771 14269
+ 8356 59
= 5092 14271
+ 800 8596
+ 13355 8598
= 14273 14274
imp 14275 89
all 14276
imp 14277 89
imp 14278 89
all 14279
imp 14280 89
+ 720 8596
= 14282 8599
imp 14283 89
all 14284
imp 14285 89
imp 14286 89
all 14287
imp 14288 89
+ 1220 8596
+ 3770 8598
= 14290 14291
imp 14292 89
all 14293
imp 14294 89
imp 14295 89
all 14296
imp 14297 89
imp 14289 14298
imp 14281 14299
imp 14272 14300
imp 14270 14301
all 14302
all 14303
+ 720 549
= 1257 14305
= 4411 3700
+ 829 9088
+ 3704 9090
= 14308 14309
imp 14310 89
all 14311
imp 14312 89
imp 14313 89
all 14314
imp 14315 89
+ 800 9088
= 14317 9091
imp 14318 89
all 14319
imp 14320 89
imp 14321 89
all 14322
imp 14323 89
+ 1249 9088
+ 3235 9090
= 14325 14326
imp 14327 89
all 14328
imp 14329 89
imp 14330 89
all 14331
imp 14332 89
imp 14324 14333
imp 14316 14334
imp 14307 14335
imp 14306 14336
all 14337
all 14338
all 14339
+ 800 142
= 1220 14341
= 3770 3700
+ 771 9558
+ 3704 9560
= 14344 14345
imp 14346 89
all 14347
imp 14348 89
imp 14349 89
all 14350
imp 14351 89
+ 542 9558
= 14353 9561
imp 14354 89
all 14355
imp 14356 89
imp 14357 89
all 14358
imp 14359 89
+ 1212 9558
+ 4213 9560
= 14361 14362
imp 14363 89
all 14364
imp 14365 89
imp 14366 89
all 14367
imp 14368 89
imp 14360 14369
imp 14352 14370
imp 14343 14371
imp 14342 14372
all 14373
all 14374
all 14375
all 14376
= 1249 2165
= 3235 3700
+ 549 10060
+ 3704 10062
= 14380 14381
imp 14382 89
all 14383
imp 14384 89
imp 14385 89
all 14386
imp 14387 89
+ 542 10060
= 14389 10063
imp 14390 89
all 14391
imp 14392 89
imp 14393 89
all 14394
imp 14395 89
+ 3251 10060
+ 3789 10062
= 14397 14398
imp 14399 89
all 14400
imp 14401 89
imp 14402 89
all 14403
imp 14404 89
imp 14396 14405
imp 14388 14406
imp 14379 14407
imp 14378 14408
all 14409
all 14410
all 14411
all 14412
all 14413
= 1212 2165
* 1249 542
= 14416 3700
+ 549 10474
+ 3704 10476
= 14418 14419
imp 14420 89
all 14421
imp 14422 89
imp 14423 89
all 14424
imp 14425 89
+ 542 10474
= 14427 10477
imp 14428 89
all 14429
imp 14430 89
imp 14431 89
all 14432
imp 14433 89
+ 3801 10474
+ 3252 10476
= 14435 14436
imp 14437 89
all 14438
imp 14439 89
imp 14440 89
all 14441
imp 14442 89
imp 14434 14443
imp 14426 14444
imp 14417 14445
imp 14415 14446
all 14447
all 14448
all 14449
all 14450
all 14451
all 14452
= 3251 2165
+ 549 10762
+ 3704 10764
= 14455 14456
imp 14457 89
all 14458
imp 14459 89
imp 14460 89
all 14461
imp 14462 89
+ 542 10762
= 14464 10765
imp 14465 89
all 14466
imp 14467 89
imp 14468 89
all 14469
imp 14470 89
+ 3270 10762
+ 3724 10764
= 14472 14473
imp 14474 89
all 14475
imp 14476 89
imp 14477 89
all 14478
imp 14479 89
imp 14471 14480
imp 14463 14481
imp 3701 14482
imp 14454 14483
all 14484
all 14485
all 14486
all 14487
all 14488
all 14489
all 14490
* 7923 5
+ 549 14492
* 7923 1
+ 3704 14494
= 14493 14495
imp 14496 89
all 14497
imp 14498 89
imp 14499 89
all 14500
imp 14501 89
+ 542 14492
+ 378 14494
= 14503 14504
imp 14505 89
all 14506
imp 14507 89
imp 14508 89
all 14509
imp 14510 89
+ 829 14492
+ 3724 14494
= 14512 14513
imp 14514 89
all 14515
imp 14516 89
imp 14517 89
all 14518
imp 14519 89
imp 14511 14520
imp 14502 14521
imp 3701 14522
imp 3698 14523
all 14524
all 14525
all 14526
all 14527
all 14528
all 14529
all 14530
all 14531
spec 3745 1257 5350
spec 14532 720 14533
spec 14491 549 14534
spec 14453 542 14535
spec 14414 142 14536
spec 14377 127 14537
spec 14340 17 14538
spec 14304 1 14539
spec 14268 5 14540
spec 14232 542 14541
+ 7222 542
s 14543
= 4643 14544
imp 14545 89
all 14546
imp 14547 89
imp 14548 2800
+ 14544 1
= 14550 4641
imp 14551 89
all 14552
imp 14553 89
+ 4450 800
s 14555
+ 14556 127
= 14557 4414
+ 9639 1249
s 14559
= 184 14560
imp 14561 89
all 14562
imp 14563 89
imp 14564 795
all 14565
all 14566
+ 8681 1257
s 14568
s 14569
* 14570 5
s 14571
= 592 14572
imp 14573 89
all 14574
imp 14575 89
* 1 14572
+ 14577 142
= 17 14578
imp 14579 89
all 14580
imp 14581 89
imp 14582 89
imp 14576 14583
imp 14584 89
imp 14585 89
imp 14567 14586
imp 14587 89
imp 14588 89
imp 770 14589
imp 14590 89
imp 14591 89
all 14592
imp 14593 89
imp 14594 89
all 14595
imp 14596 89
imp 14597 5625
imp 14598 89
imp 14599 89
imp 4690 14600
imp 14601 89
imp 14602 89
imp 14558 14603
imp 14604 89
imp 14605 89
all 14606
imp 14607 89
imp 14608 89
all 14609
imp 14610 89
imp 14611 89
all 14612
imp 14613 89
imp 14614 89
all 14615
imp 14616 89
imp 14554 14617
imp 14618 89
imp 14549 14619
imp 14620 89
= 4643 14543
imp 14622 89
all 14623
imp 14624 89
imp 14625 1203
+ 14543 1
= 14627 4641
imp 14628 89
all 14629
imp 14630 89
+ 14555 127
= 14632 4414
= 184 14559
imp 14634 89
all 14635
imp 14636 89
imp 14637 795
all 14638
all 14639
* 14569 5
s 14641
= 592 14642
imp 14643 89
all 14644
imp 14645 89
* 1 14642
+ 14647 142
= 17 14648
imp 14649 89
all 14650
imp 14651 89
imp 14652 89
imp 14646 14653
imp 14654 89
imp 14655 89
imp 14640 14656
imp 14657 89
imp 14658 89
imp 770 14659
imp 14660 89
imp 14661 89
all 14662
imp 14663 89
imp 14664 89
all 14665
imp 14666 89
imp 14667 1291
imp 14668 89
imp 14669 89
imp 4690 14670
imp 14671 89
imp 14672 89
imp 14633 14673
imp 14674 89
imp 14675 89
all 14676
imp 14677 89
imp 14678 89
all 14679
imp 14680 89
imp 14681 89
all 14682
imp 14683 89
imp 14684 89
all 14685
imp 14686 89
imp 14631 14687
imp 14688 89
imp 14626 14689
imp 14690 89
s 4642
+ 14692 1
= 14693 14544
imp 14694 89
all 14695
imp 14696 89
= 720 0
imp 14697 14698
= 14550 4642
imp 14700 89
all 14701
imp 14702 89
= 14557 8379
= 184 7933
imp 14705 89
all 14706
imp 14707 89
imp 14708 795
all 14709
all 14710
s 4663
* 14712 5
s 14713
= 799 14714
imp 14715 89
all 14716
imp 14717 89
* 1 14714
+ 14719 394
= 17 14720
imp 14721 89
all 14722
imp 14723 89
imp 14724 89
imp 14718 14725
imp 14726 89
imp 14727 89
imp 14711 14728
imp 14729 89
imp 14730 89
imp 770 14731
imp 14732 89
imp 14733 89
all 14734
imp 14735 89
imp 14736 89
all 14737
imp 14738 89
* 59 1257
= 14740 17
imp 14741 89
imp 899 14742
imp 14743 89
imp 14744 89
imp 14597 14745
imp 14746 89
imp 14747 89
imp 14739 14748
imp 14749 89
imp 14750 89
imp 14704 14751
imp 14752 89
imp 14753 89
all 14754
imp 14755 89
imp 14756 89
all 14757
imp 14758 89
imp 14759 89
all 14760
imp 14761 89
imp 14762 89
all 14763
imp 14764 89
imp 14703 14765
imp 14766 89
imp 14699 14767
imp 14768 89
s 4422
+ 14770 1
+ 4459 549
s 14772
= 14771 14773
imp 14774 89
all 14775
imp 14776 89
= 800 0
imp 14777 14778
+ 14773 1
= 14780 4422
imp 14781 89
all 14782
imp 14783 89
s 13698
+ 14785 127
= 14786 8871
= 184 8407
imp 14788 89
all 14789
imp 14790 89
imp 14791 795
all 14792
all 14793
s 7687
* 14795 5
s 14796
= 799 14797
imp 14798 89
all 14799
imp 14800 89
* 1 14797
+ 14802 394
= 17 14803
imp 14804 89
all 14805
imp 14806 89
imp 14807 89
imp 14801 14808
imp 14809 89
imp 14810 89
imp 14794 14811
imp 14812 89
imp 14813 89
imp 770 14814
imp 14815 89
imp 14816 89
all 14817
imp 14818 89
imp 14819 89
all 14820
imp 14821 89
* 7677 3269
+ 14823 1212
s 14824
= 184 14825
imp 14826 89
all 14827
imp 14828 89
imp 14829 795
all 14830
all 14831
+ 9168 1220
s 14833
s 14834
* 14835 5
s 14836
= 592 14837
imp 14838 89
all 14839
imp 14840 89
* 1 14837
+ 14842 142
= 17 14843
imp 14844 89
all 14845
imp 14846 89
imp 14847 89
imp 14841 14848
imp 14849 89
imp 14850 89
imp 14832 14851
imp 14852 89
imp 14853 89
imp 770 14854
imp 14855 89
imp 14856 89
all 14857
imp 14858 89
imp 14859 89
all 14860
imp 14861 89
* 59 1220
= 14863 17
imp 14864 89
imp 899 14865
imp 14866 89
imp 14867 89
imp 14862 14868
imp 14869 89
imp 14870 89
imp 14822 14871
imp 14872 89
imp 14873 89
imp 14787 14874
imp 14875 89
imp 14876 89
all 14877
imp 14878 89
imp 14879 89
all 14880
imp 14881 89
imp 14882 89
all 14883
imp 14884 89
imp 14885 89
all 14886
imp 14887 89
imp 14784 14888
imp 14889 89
imp 14779 14890
imp 14891 89
= 7659 14772
imp 14893 89
all 14894
imp 14895 89
imp 14896 8635
+ 14772 1
= 14898 4214
imp 14899 89
all 14900
imp 14901 89
+ 13698 127
= 14903 7675
= 184 14824
imp 14905 89
all 14906
imp 14907 89
imp 14908 795
all 14909
all 14910
* 14834 5
s 14912
= 592 14913
imp 14914 89
all 14915
imp 14916 89
* 1 14913
+ 14918 142
= 17 14919
imp 14920 89
all 14921
imp 14922 89
imp 14923 89
imp 14917 14924
imp 14925 89
imp 14926 89
imp 14911 14927
imp 14928 89
imp 14929 89
imp 770 14930
imp 14931 89
imp 14932 89
all 14933
imp 14934 89
imp 14935 89
all 14936
imp 14937 89
imp 14938 8723
imp 14939 89
imp 14940 89
imp 7714 14941
imp 14942 89
imp 14943 89
imp 14904 14944
imp 14945 89
imp 14946 89
all 14947
imp 14948 89
imp 14949 89
all 14950
imp 14951 89
imp 14952 89
all 14953
imp 14954 89
imp 14955 89
all 14956
imp 14957 89
imp 14902 14958
imp 14959 89
imp 14897 14960
imp 14961 89
= 7659 14773
imp 14963 89
all 14964
imp 14965 89
imp 14966 206
= 14780 4214
imp 14968 89
all 14969
imp 14970 89
= 14786 7675
imp 14862 905
imp 14973 89
imp 14974 89
imp 7714 14975
imp 14976 89
imp 14977 89
imp 14972 14978
imp 14979 89
imp 14980 89
all 14981
imp 14982 89
imp 14983 89
all 14984
imp 14985 89
imp 14986 89
all 14987
imp 14988 89
imp 14989 89
all 14990
imp 14991 89
imp 14971 14992
imp 14993 89
imp 14967 14994
imp 14995 89
= 800 1797
imp 14996 14997
imp 14962 14998
imp 14892 14999
s 7905
+ 15001 1
= 15002 13707
imp 15003 89
all 15004
imp 15005 89
= 829 0
imp 15006 15007
+ 13707 1
= 15009 7905
imp 15010 89
all 15011
imp 15012 89
+ 7225 771
s 15014
+ 15015 127
= 15016 4946
= 184 8899
imp 15018 89
all 15019
imp 15020 89
imp 15021 795
all 15022
all 15023
s 7933
* 15025 5
s 15026
= 799 15027
imp 15028 89
all 15029
imp 15030 89
* 1 15027
+ 15032 394
= 17 15033
imp 15034 89
all 15035
imp 15036 89
imp 15037 89
imp 15031 15038
imp 15039 89
imp 15040 89
imp 15024 15041
imp 15042 89
imp 15043 89
imp 770 15044
imp 15045 89
imp 15046 89
all 15047
imp 15048 89
imp 15049 89
all 15050
imp 15051 89
* 7923 3259
+ 15053 3251
s 15054
= 184 15055
imp 15056 89
all 15057
imp 15058 89
imp 15059 795
all 15060
all 15061
s 14560
* 15063 5
s 15064
= 592 15065
imp 15066 89
all 15067
imp 15068 89
* 1 15065
+ 15070 142
= 17 15071
imp 15072 89
all 15073
imp 15074 89
imp 15075 89
imp 15069 15076
imp 15077 89
imp 15078 89
imp 15062 15079
imp 15080 89
imp 15081 89
imp 770 15082
imp 15083 89
imp 15084 89
all 15085
imp 15086 89
imp 15087 89
all 15088
imp 15089 89
* 59 1249
= 15091 17
imp 15092 89
imp 899 15093
imp 15094 89
imp 15095 89
imp 15090 15096
imp 15097 89
imp 15098 89
imp 15052 15099
imp 15100 89
imp 15101 89
imp 15017 15102
imp 15103 89
imp 15104 89
all 15105
imp 15106 89
imp 15107 89
all 15108
imp 15109 89
imp 15110 89
all 15111
imp 15112 89
imp 15113 89
all 15114
imp 15115 89
imp 15013 15116
imp 15117 89
imp 15008 15118
imp 15119 89
= 7906 13706
imp 15121 89
all 15122
imp 15123 89
imp 15124 1332
+ 13706 1
= 15126 4935
imp 15127 89
all 15128
imp 15129 89
+ 15014 127
= 15131 4945
= 184 15054
imp 15133 89
all 15134
imp 15135 89
imp 15136 795
all 15137
all 15138
* 14560 5
s 15140
= 592 15141
imp 15142 89
all 15143
imp 15144 89
* 1 15141
+ 15146 142
= 17 15147
imp 15148 89
all 15149
imp 15150 89
imp 15151 89
imp 15145 15152
imp 15153 89
imp 15154 89
imp 15139 15155
imp 15156 89
imp 15157 89
imp 770 15158
imp 15159 89
imp 15160 89
all 15161
imp 15162 89
imp 15163 89
all 15164
imp 15165 89
imp 15166 1404
imp 15167 89
imp 15168 89
imp 7960 15169
imp 15170 89
imp 15171 89
imp 15132 15172
imp 15173 89
imp 15174 89
all 15175
imp 15176 89
imp 15177 89
all 15178
imp 15179 89
imp 15180 89
all 15181
imp 15182 89
imp 15183 89
all 15184
imp 15185 89
imp 15130 15186
imp 15187 89
imp 15125 15188
imp 15189 89
= 7906 13707
imp 15191 89
all 15192
imp 15193 89
imp 15194 206
= 15009 4935
imp 15196 89
all 15197
imp 15198 89
= 15016 4945
imp 15090 905
imp 15201 89
imp 15202 89
imp 7960 15203
imp 15204 89
imp 15205 89
imp 15200 15206
imp 15207 89
imp 15208 89
all 15209
imp 15210 89
imp 15211 89
all 15212
imp 15213 89
imp 15214 89
all 15215
imp 15216 89
imp 15217 89
all 15218
imp 15219 89
imp 15199 15220
imp 15221 89
imp 15195 15222
imp 15223 89
= 829 8
imp 15224 15225
imp 15190 15226
imp 15120 15227
all 15228
s 8379
+ 15230 1
= 15231 14556
imp 15232 89
all 15233
imp 15234 89
imp 15235 1588
+ 14556 1
= 15237 8379
imp 15238 89
all 15239
imp 15240 89
+ 14569 127
= 15242 4663
= 184 9369
imp 15244 89
all 15245
imp 15246 89
imp 15247 795
all 15248
all 15249
s 8407
* 15251 5
s 15252
= 799 15253
imp 15254 89
all 15255
imp 15256 89
* 1 15253
+ 15258 394
= 17 15259
imp 15260 89
all 15261
imp 15262 89
imp 15263 89
imp 15257 15264
imp 15265 89
imp 15266 89
imp 15250 15267
imp 15268 89
imp 15269 89
imp 770 15270
imp 15271 89
imp 15272 89
all 15273
imp 15274 89
imp 15275 89
all 15276
imp 15277 89
* 8397 3258
+ 15279 3801
s 15280
= 184 15281
imp 15282 89
all 15283
imp 15284 89
imp 15285 795
all 15286
all 15287
s 14825
* 15289 5
s 15290
= 592 15291
imp 15292 89
all 15293
imp 15294 89
* 1 15291
+ 15296 142
= 17 15297
imp 15298 89
all 15299
imp 15300 89
imp 15301 89
imp 15295 15302
imp 15303 89
imp 15304 89
imp 15288 15305
imp 15306 89
imp 15307 89
imp 770 15308
imp 15309 89
imp 15310 89
all 15311
imp 15312 89
imp 15313 89
all 15314
imp 15315 89
imp 15316 1684
imp 15317 89
imp 15318 89
imp 15278 15319
imp 15320 89
imp 15321 89
imp 15243 15322
imp 15323 89
imp 15324 89
all 15325
imp 15326 89
imp 15327 89
all 15328
imp 15329 89
imp 15330 89
all 15331
imp 15332 89
imp 15333 89
all 15334
imp 15335 89
imp 15241 15336
imp 15337 89
imp 15236 15338
imp 15339 89
= 8380 14555
imp 15341 89
all 15342
imp 15343 89
imp 15344 1332
+ 14555 1
= 15346 4414
imp 15347 89
all 15348
imp 15349 89
+ 14568 127
= 15351 4662
= 184 15280
imp 15353 89
all 15354
imp 15355 89
imp 15356 795
all 15357
all 15358
* 14825 5
s 15360
= 592 15361
imp 15362 89
all 15363
imp 15364 89
* 1 15361
+ 15366 142
= 17 15367
imp 15368 89
all 15369
imp 15370 89
imp 15371 89
imp 15365 15372
imp 15373 89
imp 15374 89
imp 15359 15375
imp 15376 89
imp 15377 89
imp 770 15378
imp 15379 89
imp 15380 89
all 15381
imp 15382 89
imp 15383 89
all 15384
imp 15385 89
imp 15386 1404
imp 15387 89
imp 15388 89
imp 8434 15389
imp 15390 89
imp 15391 89
imp 15352 15392
imp 15393 89
imp 15394 89
all 15395
imp 15396 89
imp 15397 89
all 15398
imp 15399 89
imp 15400 89
all 15401
imp 15402 89
imp 15403 89
all 15404
imp 15405 89
imp 15350 15406
imp 15407 89
imp 15345 15408
imp 15409 89
= 8380 14556
imp 15411 89
all 15412
imp 15413 89
imp 15414 206
= 15237 4414
imp 15416 89
all 15417
imp 15418 89
= 15242 4662
imp 15316 905
imp 15421 89
imp 15422 89
imp 8434 15423
imp 15424 89
imp 15425 89
imp 15420 15426
imp 15427 89
imp 15428 89
all 15429
imp 15430 89
imp 15431 89
all 15432
imp 15433 89
imp 15434 89
all 15435
imp 15436 89
imp 15437 89
all 15438
imp 15439 89
imp 15419 15440
imp 15441 89
imp 15415 15442
imp 15443 89
imp 15444 2429
imp 15410 15445
imp 15340 15446
all 15447
all 15448
s 8871
+ 15450 1
= 15451 591
imp 15452 89
all 15453
imp 15454 89
imp 15455 1588
= 592 8871
imp 15457 89
all 15458
imp 15459 89
= 2061 7687
= 184 9871
imp 15462 89
all 15463
imp 15464 89
imp 15465 795
all 15466
all 15467
s 8899
* 15469 5
s 15470
= 799 15471
imp 15472 89
all 15473
imp 15474 89
* 1 15471
+ 15476 394
= 17 15477
imp 15478 89
all 15479
imp 15480 89
imp 15481 89
imp 15475 15482
imp 15483 89
imp 15484 89
imp 15468 15485
imp 15486 89
imp 15487 89
imp 770 15488
imp 15489 89
imp 15490 89
all 15491
imp 15492 89
imp 15493 89
all 15494
imp 15495 89
imp 15496 2407
imp 15497 89
imp 15498 89
imp 15461 15499
imp 15500 89
imp 15501 89
all 15502
imp 15503 89
imp 15504 89
all 15505
imp 15506 89
imp 15507 89
all 15508
imp 15509 89
imp 15510 89
all 15511
imp 15512 89
imp 15460 15513
imp 15514 89
imp 15456 15515
imp 15516 89
= 8872 142
imp 15518 89
all 15519
imp 15520 89
imp 15521 1332
= 143 7675
imp 15523 89
all 15524
imp 15525 89
= 1718 4937
imp 8926 1770
imp 15528 89
imp 15529 89
imp 15527 15530
imp 15531 89
imp 15532 89
all 15533
imp 15534 89
imp 15535 89
all 15536
imp 15537 89
imp 15538 89
all 15539
imp 15540 89
imp 15541 89
all 15542
imp 15543 89
imp 15526 15544
imp 15545 89
imp 15522 15546
imp 15547 89
= 8872 591
imp 15549 89
all 15550
imp 15551 89
imp 15552 206
= 592 7675
imp 15554 89
all 15555
imp 15556 89
= 2061 4937
imp 8926 2100
imp 15559 89
imp 15560 89
imp 15558 15561
imp 15562 89
imp 15563 89
all 15564
imp 15565 89
imp 15566 89
all 15567
imp 15568 89
imp 15569 89
all 15570
imp 15571 89
imp 15572 89
all 15573
imp 15574 89
imp 15557 15575
imp 15576 89
imp 15553 15577
imp 15578 89
imp 15579 2429
imp 15548 15580
imp 15517 15581
all 15582
all 15583
all 15584
spec 2436 4222 5350
spec 15585 13661 15586
spec 15449 720 15587
spec 15229 142 15588
spec 15000 127 15589
= 14771 5
imp 15591 89
all 15592
imp 15593 89
imp 15594 14778
= 8 4422
imp 15596 89
all 15597
imp 15598 89
= 1912 8871
imp 1961 14868
imp 15601 89
imp 15602 89
imp 14822 15603
imp 15604 89
imp 15605 89
imp 15600 15606
imp 15607 89
imp 15608 89
all 15609
imp 15610 89
imp 15611 89
all 15612
imp 15613 89
imp 15614 89
all 15615
imp 15616 89
imp 15617 89
all 15618
imp 15619 89
imp 15599 15620
imp 15621 89
imp 15595 15622
imp 15623 89
* 1257 801
+ 15625 0
s 13661
= 5142 1
+ 7536 1257
+ 7222 1220
= 15630 1
+ 7536 593
+ 7222 872
= 15633 1
* 800 1257
+ 394 15635
+ 51 15636
= 1 14544
= 14544 1
+ 15636 51
* 829 1220
+ 542 15641
+ 15642 51
= 15643 1
+ 51 15635
+ 394 15645
+ 542 246
+ 51 1205
= 15647 15648
+ 549 8
+ 5 5915
= 15650 15651
all 15652
spec 34 394 5350
spec 15653 51 15654
spec 15649 15635 15655
+ 15635 51
+ 394 15657
+ 15641 51
+ 542 15659
= 15660 1205
+ 15641 1
+ 1 15641
= 15662 15663
spec 15 15635 5350
spec 15664 51 15665
refl 15658
law 15667
subst 15661 15657 15645 15666 15668
+ 15642 1
+ 542 15662
= 15670 15671
+ 549 5
+ 15673 1
= 15674 15650
all 15675
spec 23 394 5350
spec 15676 15635 15677
spec 15672 51 15678
subst 15644 15658 15646 15669 15679
subst 15644 15646 15637 15656 15680
s 15636
= 1 15643
+ 15636 0
s 15684
+ 15642 0
s 15686
= 15687 208
add0 15636
law 15689
refl 15685
law 15691
subst 15688 15684 15636 15690 15692
addS 15636 0
law 15694
subst 15644 15685 15682 15693 15695
refl 15640
law 15697
subst 15683 15640 15682 15696 15698
= 14544 208
= 14543 1
+ 15635 394
spec 15664 394 15665
+ 1 542
= 14543 15704
* 1 1220
= 3964 15706
spec 66 1257 5350
spec 15707 800 15708
refl 13661
law 15710
subst 15705 7536 15635 15709 15711
subst 15701 15702 15636 15703 15712
refl 15627
law 15714
subst 15700 13661 15636 15713 15715
subst 15639 15682 15640 15699 15716
subst 15639 15640 15637 15681 15717
subst 15638 15627 15637 15718 15715
+ 51 394
+ 15635 15720
+ 51 542
+ 15641 15722
= 15723 1
+ 51 15702
+ 15641 542
+ 51 15726
= 15727 246
refl 15725
law 15729
subst 15728 15702 15636 15703 15730
+ 15641 246
+ 51 15662
= 15732 15733
* 771 1249
+ 15735 8
+ 15735 1
+ 5 15737
= 15736 15738
all 15739
spec 34 15635 5350
spec 15740 51 15741
spec 15734 394 15742
subst 15724 15725 15637 15731 15743
+ 15635 593
+ 15641 872
= 15746 15662
= 872 1
+ 394 51
= 1205 15704
spec 15 394 5350
spec 15750 51 15751
+ 542 51
= 1 15753
= 15753 1
+ 394 0
s 15756
+ 542 0
s 15758
= 15759 208
add0 394
law 15761
refl 15757
law 15763
subst 15760 15756 394 15762 15764
addS 394 0
law 15766
subst 15755 15757 593 15765 15767
refl 15749
law 15769
subst 15754 15749 593 15768 15770
subst 15748 15749 15720 15752 15771
refl 15745
law 15773
subst 15747 593 15720 15772 15774
+ 1 872
= 15633 15776
refl 15632
law 15778
subst 15777 7536 15635 15709 15779
subst 15634 15745 15721 15775 15780
subst 15634 15721 15637 15744 15781
subst 15634 15637 15627 15719 15782
+ 7222 1
= 15630 15784
refl 15629
law 15786
subst 15785 1257 593 5350 15787
subst 15631 15632 15627 15783 15788
+ 15635 1257
= 1 15630
+ 1 1220
= 15630 15792
subst 15793 7536 15635 15709 15787
subst 15791 15629 15790 15794 15787
+ 15790 0
add0 15790
law 15797
+ 1 0
= 5142 15799
= 5141 1
+ 51 800
* 1257 15802
+ 51 829
* 1220 15804
= 15805 1
+ 1257 15635
+ 1220 1
= 15808 15792
spec 15 1257 5350
spec 15809 15635 15810
* 1257 51
+ 15812 7536
* 1220 51
+ 15814 7222
= 15815 1
+ 1257 7536
+ 1220 7222
= 15818 15808
refl 15817
law 15820
subst 15819 7536 15635 15709 15821
+ 1 7222
= 15815 15823
spec 53 1257 5350
refl 15813
law 15826
subst 15824 15812 1257 15825 15827
subst 15816 15817 15807 15822 15828
* 1220 246
+ 15814 3964
= 15830 15831
* 1249 8
+ 3431 3433
= 15833 15834
all 15835
spec 74 1257 5350
spec 15836 51 15837
spec 15832 800 15838
subst 15806 15813 15807 15829 15839
subst 15806 15807 15790 15811 15840
= 5141 3964
= 1347 1
+ 800 51
+ 1 829
= 9772 15845
spec 15 800 5350
spec 15846 51 15847
+ 829 51
= 1 15849
= 15849 1
+ 800 0
s 15852
+ 829 0
s 15854
= 15855 208
add0 800
law 15857
refl 15853
law 15859
subst 15856 15852 800 15858 15860
addS 800 0
law 15862
subst 15851 15853 801 15861 15863
refl 15844
law 15865
subst 15850 15844 801 15864 15866
subst 15843 15844 15802 15848 15867
refl 15625
law 15869
subst 15842 801 15802 15868 15870
subst 15801 15803 15790 15841 15871
refl 15626
law 15873
subst 15800 15625 15790 15872 15874
subst 15628 15796 15790 15798 15875
subst 15628 15790 15629 15795 15876
subst 15628 15629 15627 15789 15877
* 1249 1835
+ 15879 0
= 7 15880
imp 15881 89
all 15882
imp 15883 89
imp 15884 14778
+ 15880 1
= 15886 5
imp 15887 89
all 15888
imp 15889 89
* 3801 3481
+ 15891 0
+ 15892 127
= 15893 142
* 7677 7827
+ 15895 0
= 184 15896
imp 15897 89
all 15898
imp 15899 89
imp 15900 795
all 15901
all 15902
* 3259 3913
+ 15904 0
s 15905
* 15906 5
s 15907
= 592 15908
imp 15909 89
all 15910
imp 15911 89
* 1 15908
+ 15913 142
= 17 15914
imp 15915 89
all 15916
imp 15917 89
imp 15918 89
imp 15912 15919
imp 15920 89
imp 15921 89
imp 15903 15922
imp 15923 89
imp 15924 89
imp 770 15925
imp 15926 89
imp 15927 89
all 15928
imp 15929 89
imp 15930 89
all 15931
imp 15932 89
imp 15933 14868
imp 15934 89
imp 15935 89
imp 1513 15936
imp 15937 89
imp 15938 89
imp 15894 15939
imp 15940 89
imp 15941 89
all 15942
imp 15943 89
imp 15944 89
all 15945
imp 15946 89
imp 15947 89
all 15948
imp 15949 89
imp 15950 89
all 15951
imp 15952 89
imp 15890 15953
imp 15954 89
imp 15885 15955
imp 15956 89
= 5103 1
* 771 1257
+ 829 15959
+ 51 15960
= 1 4642
= 4642 1
+ 15960 51
* 1257 1220
+ 771 15965
+ 15966 51
= 15967 1
+ 51 15959
+ 829 15969
+ 771 246
+ 771 1
+ 51 15972
= 15971 15973
+ 1257 8
+ 1257 1
+ 5 15976
= 15975 15977
all 15978
spec 34 829 5350
spec 15979 51 15980
spec 15974 15959 15981
+ 15959 51
+ 829 15983
+ 15965 51
+ 771 15985
= 15986 15972
+ 15965 1
+ 1 15965
= 15988 15989
spec 15 15959 5350
spec 15990 51 15991
refl 15984
law 15993
subst 15987 15983 15969 15992 15994
+ 15966 1
+ 771 15988
= 15996 15997
+ 1257 5
+ 15999 1
= 16000 15975
all 16001
spec 23 829 5350
spec 16002 15959 16003
spec 15998 51 16004
subst 15968 15984 15970 15995 16005
subst 15968 15970 15961 15982 16006
s 15960
= 1 15967
+ 15960 0
s 16010
+ 15966 0
s 16012
= 16013 208
add0 15960
law 16015
refl 16011
law 16017
subst 16014 16010 15960 16016 16018
addS 15960 0
law 16020
subst 15968 16011 16008 16019 16021
refl 15964
law 16023
subst 16009 15964 16008 16022 16024
= 4642 208
= 4641 1
+ 15959 829
spec 15990 829 15991
+ 1 771
= 4641 16030
spec 15707 771 15708
refl 4222
law 16033
subst 16031 3770 15959 16032 16034
subst 16027 16028 15960 16029 16035
refl 4223
law 16037
subst 16026 4222 15960 16036 16038
subst 15963 16008 15964 16025 16039
subst 15963 15964 15961 16007 16040
subst 15962 4223 15961 16041 16038
+ 15959 15804
+ 51 771
+ 15965 16044
= 16045 1
+ 51 16028
+ 15965 771
+ 51 16048
= 16049 246
refl 16047
law 16051
subst 16050 16028 15960 16029 16052
+ 15965 246
+ 51 15988
= 16054 16055
* 1220 1249
+ 16057 8
+ 16057 1
+ 5 16059
= 16058 16060
all 16061
spec 34 15959 5350
spec 16062 51 16063
spec 16056 829 16064
subst 16046 16047 15961 16053 16065
+ 15959 1347
+ 15965 1835
= 16068 15988
= 1835 1
= 15972 16030
spec 15 829 5350
spec 16071 51 16072
+ 771 51
= 1 16074
= 16074 1
+ 771 0
s 16077
= 16078 208
add0 829
law 16080
refl 15855
law 16082
subst 16079 15854 829 16081 16083
addS 829 0
law 16085
subst 16076 15855 1347 16084 16086
refl 15849
law 16088
subst 16075 15849 1347 16087 16089
subst 16070 15849 15804 16073 16090
refl 16067
law 16092
subst 16069 1347 15804 16091 16093
+ 1 1835
= 5103 16095
refl 7539
law 16097
subst 16096 3770 15959 16032 16098
subst 15958 16067 16043 16094 16099
subst 15958 16043 15961 16066 16100
subst 15958 15961 4223 16042 16101
subst 15957 7539 4223 16102 5350
subst 15624 15626 15627 15878 16103
mp 14769 15590 16104
mp 14691 16105 5350
= 7659 5
imp 16107 89
all 16108
imp 16109 89
imp 16110 1203
= 8 4214
imp 16112 89
all 16113
imp 16114 89
= 1912 7675
imp 7714 10948
imp 16117 89
imp 16118 89
imp 16116 16119
imp 16120 89
imp 16121 89
all 16122
imp 16123 89
imp 16124 89
all 16125
imp 16126 89
imp 16127 89
all 16128
imp 16129 89
imp 16130 89
all 16131
imp 16132 89
imp 16115 16133
imp 16134 89
imp 16111 16135
imp 16136 89
imp 15884 1203
imp 15933 1291
imp 16139 89
imp 16140 89
imp 1513 16141
imp 16142 89
imp 16143 89
imp 15894 16144
imp 16145 89
imp 16146 89
all 16147
imp 16148 89
imp 16149 89
all 16150
imp 16151 89
imp 16152 89
all 16153
imp 16154 89
imp 16155 89
all 16156
imp 16157 89
imp 15890 16158
imp 16159 89
imp 16138 16160
imp 16161 89
subst 16162 4222 4222 16034 5350
subst 16137 15626 15627 15878 16163
mp 14621 16106 16164
mp 14197 14542 16165
= 4392 1
* 51 542
* 51 549
= 16169 1
= 549 1
+ 48 16168
* 0 5
+ 16173 16169
= 16174 1
+ 70 16168
+ 163 16169
* 1 549
+ 163 16178
= 16177 16179
imp 13179 1476
imp 3940 1546
imp 16182 89
imp 16183 89
imp 13185 16184
imp 16185 89
imp 16186 89
all 16187
imp 16188 89
imp 16189 89
all 16190
imp 16191 89
imp 16192 89
all 16193
imp 16194 89
imp 16195 89
all 16196
imp 16197 89
imp 13184 16198
imp 16199 89
imp 16181 16200
imp 16201 89
imp 13179 1332
imp 3940 4124
imp 16204 89
imp 16205 89
imp 13185 16206
imp 16207 89
imp 16208 89
all 16209
imp 16210 89
imp 16211 89
all 16212
imp 16213 89
imp 16214 89
all 16215
imp 16216 89
imp 16217 89
all 16218
imp 16219 89
imp 13184 16220
imp 16221 89
imp 16203 16222
imp 16223 89
= 3364 0
imp 16225 89
all 16226
imp 16227 89
imp 16228 1588
= 2 1257
imp 16230 89
all 16231
imp 16232 89
= 1478 1212
imp 3409 11176
imp 16235 89
imp 16236 89
imp 16234 16237
imp 16238 89
imp 16239 89
all 16240
imp 16241 89
imp 16242 89
all 16243
imp 16244 89
imp 16245 89
all 16246
imp 16247 89
imp 16248 89
all 16249
imp 16250 89
imp 16233 16251
imp 16252 89
imp 16229 16253
imp 16254 89
imp 16228 206
imp 3409 4353
imp 16257 89
imp 16258 89
imp 16234 16259
imp 16260 89
imp 16261 89
all 16262
imp 16263 89
imp 16264 89
all 16265
imp 16266 89
imp 16267 89
all 16268
imp 16269 89
imp 16270 89
all 16271
imp 16272 89
imp 16233 16273
imp 16274 89
imp 16256 16275
imp 16276 89
imp 16277 2763
imp 16255 16278
= 7809 0
imp 16280 89
all 16281
imp 16282 89
imp 16283 1332
= 2 1220
imp 16285 89
all 16286
imp 16287 89
= 1478 3251
imp 7854 4124
imp 16290 89
imp 16291 89
imp 16289 16292
imp 16293 89
imp 16294 89
all 16295
imp 16296 89
imp 16297 89
all 16298
imp 16299 89
imp 16300 89
all 16301
imp 16302 89
imp 16303 89
all 16304
imp 16305 89
imp 16288 16306
imp 16307 89
imp 16284 16308
imp 16309 89
imp 16283 206
imp 7854 4353
imp 16312 89
imp 16313 89
imp 16289 16314
imp 16315 89
imp 16316 89
all 16317
imp 16318 89
imp 16319 89
all 16320
imp 16321 89
imp 16322 89
all 16323
imp 16324 89
imp 16325 89
all 16326
imp 16327 89
imp 16288 16328
imp 16329 89
imp 16311 16330
imp 16331 89
imp 16332 119
imp 16310 16333
all 16334
= 8055 127
imp 16336 89
all 16337
imp 16338 89
imp 16339 1332
= 128 1249
imp 16341 89
all 16342
imp 16343 89
= 1338 3801
imp 8100 1407
imp 16346 89
imp 16347 89
imp 16345 16348
imp 16349 89
imp 16350 89
all 16351
imp 16352 89
imp 16353 89
all 16354
imp 16355 89
imp 16356 89
all 16357
imp 16358 89
imp 16359 89
all 16360
imp 16361 89
imp 16344 16362
imp 16363 89
imp 16340 16364
imp 16365 89
imp 16339 206
imp 8100 1432
imp 16368 89
imp 16369 89
imp 16345 16370
imp 16371 89
imp 16372 89
all 16373
imp 16374 89
imp 16375 89
all 16376
imp 16377 89
imp 16378 89
all 16379
imp 16380 89
imp 16381 89
all 16382
imp 16383 89
imp 16344 16384
imp 16385 89
imp 16367 16386
imp 16387 89
imp 16388 119
imp 16366 16389
all 16390
all 16391
spec 1458 829 5350
spec 16392 0 16393
spec 16335 5 16394
spec 16279 51 16395
mp 16224 16396 5350
spec 1567 829 5350
mp 16202 16397 16398
refl 5
law 16400
subst 2592 5 51 16399 16401
refl 16176
law 16403
subst 16180 51 5 16402 16404
+ 64 16169
= 16174 16406
= 3895 542
imp 16408 89
all 16409
imp 16410 89
imp 16411 1588
= 1205 771
imp 16413 89
all 16414
imp 16415 89
= 1210 1249
imp 1285 1684
imp 16418 89
imp 16419 89
imp 3940 16420
imp 16421 89
imp 16422 89
imp 16417 16423
imp 16424 89
imp 16425 89
all 16426
imp 16427 89
imp 16428 89
all 16429
imp 16430 89
imp 16431 89
all 16432
imp 16433 89
imp 16434 89
all 16435
imp 16436 89
imp 16416 16437
imp 16438 89
imp 16412 16439
imp 16440 89
= 3364 549
imp 16442 89
all 16443
imp 16444 89
imp 16445 206
= 5915 1257
imp 16447 89
all 16448
imp 16449 89
= 5920 1212
imp 3409 5948
imp 16452 89
imp 16453 89
imp 16451 16454
imp 16455 89
imp 16456 89
all 16457
imp 16458 89
imp 16459 89
all 16460
imp 16461 89
imp 16462 89
all 16463
imp 16464 89
imp 16465 89
all 16466
imp 16467 89
imp 16450 16468
imp 16469 89
imp 16446 16470
imp 16471 89
imp 16472 206
imp 16445 16473
imp 14160 206
imp 14133 16475
all 16476
spec 933 829 5350
spec 16477 394 16478
spec 16474 17 16479
= 9579 872
imp 16481 89
all 16482
imp 16483 89
= 10081 6
imp 16485 89
all 16486
imp 16487 89
= 3364 5
imp 16489 89
all 16490
imp 16491 89
imp 16488 16492
spec 282 1347 5350
spec 16493 394 16494
= 10081 5
imp 16496 89
all 16497
imp 16498 89
subst 16499 1257 593 5350 5350
mp 16484 16495 16500
mp 16411 16480 16501
mp 16441 16502 5350
refl 17
law 16504
subst 2573 17 0 16503 16505
refl 16172
law 16507
subst 16407 0 17 16506 16508
subst 16175 16176 14195 16405 16509
= 1 16174
+ 0 542
spec 3 542 5350
+ 0 16168
+ 0 16169
= 16515 2
spec 56 542 5350
refl 16514
law 16518
subst 16516 16168 542 16517 16519
+ 1 16169
= 16174 16521
spec 49 1 5350
subst 16522 48 0 16523 16508
subst 16175 16514 16512 16520 16524
subst 16175 16512 542 16513 16525
subst 16511 16172 542 16526 16508
subst 16171 16172 14195 16510 16527
subst 16170 542 14195 16528 16517
= 4392 16178
imp 11887 1476
imp 9745 1546
imp 16532 89
imp 16533 89
imp 11893 16534
imp 16535 89
imp 16536 89
all 16537
imp 16538 89
imp 16539 89
all 16540
imp 16541 89
imp 16542 89
all 16543
imp 16544 89
imp 16545 89
all 16546
imp 16547 89
imp 11892 16548
imp 16549 89
imp 16531 16550
imp 16551 89
= 549 0
imp 11887 16553
* 59 771
= 16555 17
imp 16556 89
imp 899 16557
imp 16558 89
imp 16559 89
imp 1537 16560
imp 16561 89
imp 16562 89
imp 9745 16563
imp 16564 89
imp 16565 89
imp 11893 16566
imp 16567 89
imp 16568 89
all 16569
imp 16570 89
imp 16571 89
all 16572
imp 16573 89
imp 16574 89
all 16575
imp 16576 89
imp 16577 89
all 16578
imp 16579 89
imp 11892 16580
imp 16581 89
imp 16554 16582
imp 16583 89
= 10081 0
imp 16585 89
all 16586
imp 16587 89
imp 16588 14698
= 2 1258
imp 16590 89
all 16591
imp 16592 89
= 1478 5371
imp 1537 14745
imp 16595 89
imp 16596 89
imp 10246 16597
imp 16598 89
imp 16599 89
imp 16594 16600
imp 16601 89
imp 16602 89
all 16603
imp 16604 89
imp 16605 89
all 16606
imp 16607 89
imp 16608 89
all 16609
imp 16610 89
imp 16611 89
all 16612
imp 16613 89
imp 16593 16614
imp 16615 89
imp 16589 16616
imp 16617 89
imp 16588 206
imp 10246 4353
imp 16620 89
imp 16621 89
imp 16594 16622
imp 16623 89
imp 16624 89
all 16625
imp 16626 89
imp 16627 89
all 16628
imp 16629 89
imp 16630 89
all 16631
imp 16632 89
imp 16633 89
all 16634
imp 16635 89
imp 16593 16636
imp 16637 89
imp 16619 16638
imp 16639 89
= 720 1
imp 16640 16641
imp 16618 16642
+ 5450 1
= 16644 0
imp 16645 89
all 16646
imp 16647 89
imp 16648 1332
= 2 1221
imp 16650 89
all 16651
imp 16652 89
= 1478 5012
= 184 8547
imp 16655 89
all 16656
imp 16657 89
imp 16658 795
all 16659
all 16660
s 7827
* 16662 5
s 16663
= 799 16664
imp 16665 89
all 16666
imp 16667 89
* 1 16664
+ 16669 394
= 17 16670
imp 16671 89
all 16672
imp 16673 89
imp 16674 89
imp 16668 16675
imp 16676 89
imp 16677 89
imp 16661 16678
imp 16679 89
imp 16680 89
imp 770 16681
imp 16682 89
imp 16683 89
all 16684
imp 16685 89
imp 16686 89
all 16687
imp 16688 89
imp 16689 4124
imp 16690 89
imp 16691 89
imp 16654 16692
imp 16693 89
imp 16694 89
all 16695
imp 16696 89
imp 16697 89
all 16698
imp 16699 89
imp 16700 89
all 16701
imp 16702 89
imp 16703 89
all 16704
imp 16705 89
imp 16653 16706
imp 16707 89
imp 16649 16708
imp 16709 89
imp 16648 206
imp 16689 4353
imp 16712 89
imp 16713 89
imp 16654 16714
imp 16715 89
imp 16716 89
all 16717
imp 16718 89
imp 16719 89
all 16720
imp 16721 89
imp 16722 89
all 16723
imp 16724 89
imp 16725 89
all 16726
imp 16727 89
imp 16653 16728
imp 16729 89
imp 16711 16730
imp 16731 89
imp 16732 119
imp 16710 16733
all 16734
+ 7049 1
= 16736 127
imp 16737 89
all 16738
imp 16739 89
imp 16740 1332
= 128 3481
imp 16742 89
all 16743
imp 16744 89
= 1338 3913
= 184 9039
imp 16747 89
all 16748
imp 16749 89
imp 16750 795
all 16751
all 16752
s 8073
* 16754 5
s 16755
= 799 16756
imp 16757 89
all 16758
imp 16759 89
* 1 16756
+ 16761 394
= 17 16762
imp 16763 89
all 16764
imp 16765 89
imp 16766 89
imp 16760 16767
imp 16768 89
imp 16769 89
imp 16753 16770
imp 16771 89
imp 16772 89
imp 770 16773
imp 16774 89
imp 16775 89
all 16776
imp 16777 89
imp 16778 89
all 16779
imp 16780 89
imp 16781 1407
imp 16782 89
imp 16783 89
imp 16746 16784
imp 16785 89
imp 16786 89
all 16787
imp 16788 89
imp 16789 89
all 16790
imp 16791 89
imp 16792 89
all 16793
imp 16794 89
imp 16795 89
all 16796
imp 16797 89
imp 16745 16798
imp 16799 89
imp 16741 16800
imp 16801 89
imp 16740 206
imp 16781 1432
imp 16804 89
imp 16805 89
imp 16746 16806
imp 16807 89
imp 16808 89
all 16809
imp 16810 89
imp 16811 89
all 16812
imp 16813 89
imp 16814 89
all 16815
imp 16816 89
imp 16817 89
all 16818
imp 16819 89
imp 16745 16820
imp 16821 89
imp 16803 16822
imp 16823 89
imp 16824 119
imp 16802 16825
all 16826
all 16827
spec 1458 1347 5350
spec 16828 0 16829
spec 16735 549 16830
spec 16643 51 16831
mp 16584 16832 5350
spec 1567 1347 5350
mp 16552 16833 16834
refl 3699
law 16836
subst 16530 549 51 16835 16837
subst 16167 16168 14195 16529 16838
mp 14196 16166 16839
= 1198 1249
imp 16841 89
all 16842
imp 16843 89
imp 16445 2800
imp 5945 5625
imp 16846 89
imp 16847 89
imp 3409 16848
imp 16849 89
imp 16850 89
imp 16451 16851
imp 16852 89
imp 16853 89
all 16854
imp 16855 89
imp 16856 89
all 16857
imp 16858 89
imp 16859 89
all 16860
imp 16861 89
imp 16862 89
all 16863
imp 16864 89
imp 16450 16865
imp 16866 89
imp 16845 16867
imp 16868 89
= 7809 771
imp 16870 89
all 16871
imp 16872 89
imp 16873 206
= 15972 1220
imp 16875 89
all 16876
imp 16877 89
+ 1249 127
= 16879 3251
= 592 3915
imp 16881 89
all 16882
imp 16883 89
+ 3920 142
= 17 16885
imp 16886 89
all 16887
imp 16888 89
imp 16889 89
imp 16884 16890
imp 16891 89
imp 16892 89
imp 3912 16893
imp 16894 89
imp 16895 89
imp 770 16896
imp 16897 89
imp 16898 89
all 16899
imp 16900 89
imp 16901 89
all 16902
imp 16903 89
imp 16904 905
imp 16905 89
imp 16906 89
imp 7854 16907
imp 16908 89
imp 16909 89
imp 16880 16910
imp 16911 89
imp 16912 89
all 16913
imp 16914 89
imp 16915 89
all 16916
imp 16917 89
imp 16918 89
all 16919
imp 16920 89
imp 16921 89
all 16922
imp 16923 89
imp 16878 16924
imp 16925 89
imp 16874 16926
imp 16927 89
+ 8356 7878
= 14201 16929
imp 16930 89
all 16931
imp 16932 89
imp 16933 89
all 16934
imp 16935 89
imp 16928 16936
imp 16869 16937
imp 14962 16938
imp 16844 16939
imp 7654 16940
= 5719 1212
imp 16942 89
all 16943
imp 16944 89
imp 15124 13605
* 59 829
= 16947 17
imp 16948 89
imp 899 16949
imp 16950 89
imp 16951 89
imp 15166 16952
imp 16953 89
imp 16954 89
imp 7960 16955
imp 16956 89
imp 16957 89
imp 15132 16958
imp 16959 89
imp 16960 89
all 16961
imp 16962 89
imp 16963 89
all 16964
imp 16965 89
imp 16966 89
all 16967
imp 16968 89
imp 16969 89
all 16970
imp 16971 89
imp 15130 16972
imp 16973 89
imp 16946 16974
imp 16975 89
= 7809 720
imp 16977 89
all 16978
imp 16979 89
imp 16980 1332
= 6181 1220
imp 16982 89
all 16983
imp 16984 89
= 6186 3251
imp 6211 1404
imp 16987 89
imp 16988 89
imp 7854 16989
imp 16990 89
imp 16991 89
imp 16986 16992
imp 16993 89
imp 16994 89
all 16995
imp 16996 89
imp 16997 89
all 16998
imp 16999 89
imp 17000 89
all 17001
imp 17002 89
imp 17003 89
all 17004
imp 17005 89
imp 16985 17006
imp 17007 89
imp 16981 17008
imp 17009 89
= 8055 1257
imp 17011 89
all 17012
imp 17013 89
imp 17014 206
= 15976 1249
imp 17016 89
all 17017
imp 17018 89
+ 1212 127
= 17020 3801
= 592 3384
imp 17022 89
all 17023
imp 17024 89
+ 3389 142
= 17 17026
imp 17027 89
all 17028
imp 17029 89
imp 17030 89
imp 17025 17031
imp 17032 89
imp 17033 89
imp 3381 17034
imp 17035 89
imp 17036 89
imp 770 17037
imp 17038 89
imp 17039 89
all 17040
imp 17041 89
imp 17042 89
all 17043
imp 17044 89
imp 17045 905
imp 17046 89
imp 17047 89
imp 8100 17048
imp 17049 89
imp 17050 89
imp 17021 17051
imp 17052 89
imp 17053 89
all 17054
imp 17055 89
imp 17056 89
all 17057
imp 17058 89
imp 17059 89
all 17060
imp 17061 89
imp 17062 89
all 17063
imp 17064 89
imp 17019 17065
imp 17066 89
imp 17015 17067
imp 17068 89
= 14237 8125
imp 17070 89
all 17071
imp 17072 89
imp 17073 89
all 17074
imp 17075 89
imp 17069 17076
imp 17010 17077
imp 16976 17078
imp 16945 17079
imp 7900 17080
all 17081
= 5987 3251
imp 17083 89
all 17084
imp 17085 89
imp 15344 1588
imp 15386 1684
imp 17088 89
imp 17089 89
imp 8434 17090
imp 17091 89
imp 17092 89
imp 15352 17093
imp 17094 89
imp 17095 89
all 17096
imp 17097 89
imp 17098 89
all 17099
imp 17100 89
imp 17101 89
all 17102
imp 17103 89
imp 17104 89
all 17105
imp 17106 89
imp 15350 17107
imp 17108 89
imp 17087 17109
imp 17110 89
= 8055 800
imp 17112 89
all 17113
imp 17114 89
imp 17115 1332
= 6379 1249
imp 17117 89
all 17118
imp 17119 89
= 6384 3801
imp 6409 1404
imp 17122 89
imp 17123 89
imp 8100 17124
imp 17125 89
imp 17126 89
imp 17121 17127
imp 17128 89
imp 17129 89
all 17130
imp 17131 89
imp 17132 89
all 17133
imp 17134 89
imp 17135 89
all 17136
imp 17137 89
imp 17138 89
all 17139
imp 17140 89
imp 17120 17141
imp 17142 89
imp 17116 17143
imp 17144 89
= 8529 1220
imp 17146 89
all 17147
imp 17148 89
imp 17149 206
= 15808 1212
imp 17151 89
all 17152
imp 17153 89
+ 3251 127
= 17155 3270
= 592 7829
imp 17157 89
all 17158
imp 17159 89
+ 7834 142
= 17 17161
imp 17162 89
all 17163
imp 17164 89
imp 17165 89
imp 17160 17166
imp 17167 89
imp 17168 89
imp 7826 17169
imp 17170 89
imp 17171 89
imp 770 17172
imp 17173 89
imp 17174 89
all 17175
imp 17176 89
imp 17177 89
all 17178
imp 17179 89
imp 17180 905
imp 17181 89
imp 17182 89
imp 8574 17183
imp 17184 89
imp 17185 89
imp 17156 17186
imp 17187 89
imp 17188 89
all 17189
imp 17190 89
imp 17191 89
all 17192
imp 17193 89
imp 17194 89
all 17195
imp 17196 89
imp 17197 89
all 17198
imp 17199 89
imp 17154 17200
imp 17201 89
imp 17150 17202
imp 17203 89
imp 17204 8606
imp 17145 17205
imp 17111 17206
imp 17086 17207
imp 8374 17208
all 17209
all 17210
+ 7578 142
= 8872 17212
imp 17213 89
all 17214
imp 17215 89
imp 17216 1588
+ 17212 1
= 17218 7675
imp 17219 89
all 17220
imp 17221 89
+ 9168 549
+ 17223 127
= 17224 4937
* 8889 7677
+ 17226 1257
= 184 17227
imp 17228 89
all 17229
imp 17230 89
imp 17231 795
all 17232
all 17233
+ 15053 829
s 17235
* 17236 5
s 17237
= 592 17238
imp 17239 89
all 17240
imp 17241 89
* 1 17238
+ 17243 142
= 17 17244
imp 17245 89
all 17246
imp 17247 89
imp 17248 89
imp 17242 17249
imp 17250 89
imp 17251 89
imp 17234 17252
imp 17253 89
imp 17254 89
imp 770 17255
imp 17256 89
imp 17257 89
all 17258
imp 17259 89
imp 17260 89
all 17261
imp 17262 89
imp 17263 1684
imp 17264 89
imp 17265 89
imp 8926 17266
imp 17267 89
imp 17268 89
imp 17225 17269
imp 17270 89
imp 17271 89
all 17272
imp 17273 89
imp 17274 89
all 17275
imp 17276 89
imp 17277 89
all 17278
imp 17279 89
imp 17280 89
all 17281
imp 17282 89
imp 17222 17283
imp 17284 89
imp 17217 17285
imp 17286 89
= 9021 1249
imp 17288 89
all 17289
imp 17290 89
imp 17291 206
+ 1249 1
= 17293 3251
imp 17294 89
all 17295
imp 17296 89
+ 3801 127
= 17298 3269
= 592 8075
imp 17300 89
all 17301
imp 17302 89
+ 8080 142
= 17 17304
imp 17305 89
all 17306
imp 17307 89
imp 17308 89
imp 17303 17309
imp 17310 89
imp 17311 89
imp 8072 17312
imp 17313 89
imp 17314 89
imp 770 17315
imp 17316 89
imp 17317 89
all 17318
imp 17319 89
imp 17320 89
all 17321
imp 17322 89
imp 17323 905
imp 17324 89
imp 17325 89
imp 9066 17326
imp 17327 89
imp 17328 89
imp 17299 17329
imp 17330 89
imp 17331 89
all 17332
imp 17333 89
imp 17334 89
all 17335
imp 17336 89
imp 17337 89
all 17338
imp 17339 89
imp 17340 89
all 17341
imp 17342 89
imp 17297 17343
imp 17344 89
imp 17292 17345
imp 17346 89
imp 17347 9098
imp 9020 17348
imp 17287 17349
imp 8870 17350
imp 8866 17351
all 17352
all 17353
all 17354
spec 9577 800 5350
spec 17355 394 17356
spec 17211 142 17357
spec 17082 17 17358
spec 16941 1 17359
= 3895 2137
imp 17361 89
all 17362
imp 17363 89
= 3364 3635
imp 17365 89
all 17366
imp 17367 89
imp 16499 16492
imp 17368 17369
= 7809 5
imp 17371 89
all 17372
imp 17373 89
imp 123 17374
imp 14133 17375
all 17376
spec 140 1347 5350
spec 17377 2070 17378
spec 17370 1257 17379
spec 117 1347 5350
mp 17364 17380 17381
mp 9583 17382 5350
mp 4640 17360 17383
= 1198 5
imp 17385 89
all 17386
imp 17387 89
refl 1257
law 17389
subst 11794 1257 593 5350 17390
spec 107 593 5350
subst 17388 593 1257 17391 17392
mp 3230 17384 17393
mp 14691 17394 5350
mp 16441 17395 5350
mp 9826 17396 5350
mp 14193 16840 17397
= 3364 1347
imp 17399 89
all 17400
imp 17401 89
imp 17402 13605
+ 1221 127
= 17404 1212
= 592 9248
imp 17406 89
all 17407
imp 17408 89
+ 9253 142
= 17 17410
imp 17411 89
all 17412
imp 17413 89
imp 17414 89
imp 17409 17415
imp 17416 89
imp 17417 89
imp 9245 17418
imp 17419 89
imp 17420 89
imp 770 17421
imp 17422 89
imp 17423 89
all 17424
imp 17425 89
imp 17426 89
all 17427
imp 17428 89
imp 17429 16952
imp 17430 89
imp 17431 89
imp 3409 17432
imp 17433 89
imp 17434 89
imp 17405 17435
imp 17436 89
imp 17437 89
all 17438
imp 17439 89
imp 17440 89
all 17441
imp 17442 89
imp 17443 89
all 17444
imp 17445 89
imp 17446 89
all 17447
imp 17448 89
imp 4924 17449
imp 17450 89
imp 17403 17451
imp 17452 89
= 4643 5142
imp 17454 89
all 17455
imp 17456 89
imp 17457 2800
+ 5142 1
= 17459 4641
imp 17460 89
all 17461
imp 17462 89
+ 13866 127
= 17464 4414
* 3258 3382
+ 17466 0
= 184 17467
imp 17468 89
all 17469
imp 17470 89
imp 17471 795
all 17472
all 17473
* 3269 5012
+ 17475 0
s 17476
* 17477 5
s 17478
= 592 17479
imp 17480 89
all 17481
imp 17482 89
* 1 17479
+ 17484 142
= 17 17485
imp 17486 89
all 17487
imp 17488 89
imp 17489 89
imp 17483 17490
imp 17491 89
imp 17492 89
imp 17474 17493
imp 17494 89
imp 17495 89
imp 770 17496
imp 17497 89
imp 17498 89
all 17499
imp 17500 89
imp 17501 89
all 17502
imp 17503 89
imp 17504 5625
imp 17505 89
imp 17506 89
imp 4690 17507
imp 17508 89
imp 17509 89
imp 17465 17510
imp 17511 89
imp 17512 89
all 17513
imp 17514 89
imp 17515 89
all 17516
imp 17517 89
imp 17518 89
all 17519
imp 17520 89
imp 17521 89
all 17522
imp 17523 89
imp 17463 17524
imp 17525 89
imp 17458 17526
imp 17527 89
= 7659 15880
imp 17529 89
all 17530
imp 17531 89
imp 17532 1203
= 15886 4214
imp 17534 89
all 17535
imp 17536 89
= 15893 7675
imp 7714 16141
imp 17539 89
imp 17540 89
imp 17538 17541
imp 17542 89
imp 17543 89
all 17544
imp 17545 89
imp 17546 89
all 17547
imp 17548 89
imp 17549 89
all 17550
imp 17551 89
imp 17552 89
all 17553
imp 17554 89
imp 17537 17555
imp 17556 89
imp 17533 17557
imp 17558 89
= 7809 1835
imp 17560 89
all 17561
imp 17562 89
imp 17563 206
+ 3481 127
= 17565 3251
= 592 9720
imp 17567 89
all 17568
imp 17569 89
+ 9725 142
= 17 17571
imp 17572 89
all 17573
imp 17574 89
imp 17575 89
imp 17570 17576
imp 17577 89
imp 17578 89
imp 9717 17579
imp 17580 89
imp 17581 89
imp 770 17582
imp 17583 89
imp 17584 89
all 17585
imp 17586 89
imp 17587 89
all 17588
imp 17589 89
imp 17590 905
imp 17591 89
imp 17592 89
imp 7854 17593
imp 17594 89
imp 17595 89
imp 17566 17596
imp 17597 89
imp 17598 89
all 17599
imp 17600 89
imp 17601 89
all 17602
imp 17603 89
imp 17604 89
all 17605
imp 17606 89
imp 17607 89
all 17608
imp 17609 89
imp 4640 17610
imp 17611 89
imp 17564 17612
imp 17613 89
imp 17614 14219
imp 16255 17615
imp 17559 17616
imp 12059 17617
imp 7654 17618
= 7906 5133
imp 17620 89
all 17621
imp 17622 89
imp 17623 8635
+ 5133 1
= 17625 4935
imp 17626 89
all 17627
imp 17628 89
+ 13857 127
= 17630 4945
* 7923 8073
+ 17632 0
= 184 17633
imp 17634 89
all 17635
imp 17636 89
imp 17637 795
all 17638
all 17639
s 17467
* 17641 5
s 17642
= 592 17643
imp 17644 89
all 17645
imp 17646 89
* 1 17643
+ 17648 142
= 17 17649
imp 17650 89
all 17651
imp 17652 89
imp 17653 89
imp 17647 17654
imp 17655 89
imp 17656 89
imp 17640 17657
imp 17658 89
imp 17659 89
imp 770 17660
imp 17661 89
imp 17662 89
all 17663
imp 17664 89
imp 17665 89
all 17666
imp 17667 89
imp 17668 8723
imp 17669 89
imp 17670 89
imp 7960 17671
imp 17672 89
imp 17673 89
imp 17631 17674
imp 17675 89
imp 17676 89
all 17677
imp 17678 89
imp 17679 89
all 17680
imp 17681 89
imp 17682 89
all 17683
imp 17684 89
imp 17685 89
all 17686
imp 17687 89
imp 17629 17688
imp 17689 89
imp 17624 17690
imp 17691 89
= 8055 1258
imp 17693 89
all 17694
imp 17695 89
imp 17696 206
+ 5371 127
= 17698 3801
= 592 10221
imp 17700 89
all 17701
imp 17702 89
+ 10226 142
= 17 17704
imp 17705 89
all 17706
imp 17707 89
imp 17708 89
imp 17703 17709
imp 17710 89
imp 17711 89
imp 10218 17712
imp 17713 89
imp 17714 89
imp 770 17715
imp 17716 89
imp 17717 89
all 17718
imp 17719 89
imp 17720 89
all 17721
imp 17722 89
imp 17723 905
imp 17724 89
imp 17725 89
imp 8100 17726
imp 17727 89
imp 17728 89
imp 17699 17729
imp 17730 89
imp 17731 89
all 17732
imp 17733 89
imp 17734 89
all 17735
imp 17736 89
imp 17737 89
all 17738
imp 17739 89
imp 17740 89
all 17741
imp 17742 89
imp 7654 17743
imp 17744 89
imp 17697 17745
imp 17746 89
imp 17747 14254
imp 16310 17748
imp 17692 17749
imp 12327 17750
imp 7900 17751
all 17752
= 246 3251
imp 17754 89
all 17755
imp 17756 89
= 8380 13866
imp 17758 89
all 17759
imp 17760 89
imp 17761 1588
+ 13866 1
= 17763 4414
imp 17764 89
all 17765
imp 17766 89
+ 17476 127
= 17768 4662
* 8397 8547
+ 17770 0
= 184 17771
imp 17772 89
all 17773
imp 17774 89
imp 17775 795
all 17776
all 17777
s 15896
* 17779 5
s 17780
= 592 17781
imp 17782 89
all 17783
imp 17784 89
* 1 17781
+ 17786 142
= 17 17787
imp 17788 89
all 17789
imp 17790 89
imp 17791 89
imp 17785 17792
imp 17793 89
imp 17794 89
imp 17778 17795
imp 17796 89
imp 17797 89
imp 770 17798
imp 17799 89
imp 17800 89
all 17801
imp 17802 89
imp 17803 89
all 17804
imp 17805 89
imp 17806 1684
imp 17807 89
imp 17808 89
imp 8434 17809
imp 17810 89
imp 17811 89
imp 17769 17812
imp 17813 89
imp 17814 89
all 17815
imp 17816 89
imp 17817 89
all 17818
imp 17819 89
imp 17820 89
all 17821
imp 17822 89
imp 17823 89
all 17824
imp 17825 89
imp 17767 17826
imp 17827 89
imp 17762 17828
imp 17829 89
= 8055 0
imp 17831 89
all 17832
imp 17833 89
imp 17834 1332
= 2 1249
imp 17836 89
all 17837
imp 17838 89
= 1478 3801
imp 8100 4124
imp 17841 89
imp 17842 89
imp 17840 17843
imp 17844 89
imp 17845 89
all 17846
imp 17847 89
imp 17848 89
all 17849
imp 17850 89
imp 17851 89
all 17852
imp 17853 89
imp 17854 89
all 17855
imp 17856 89
imp 17839 17857
imp 17858 89
imp 17835 17859
imp 17860 89
= 8529 1221
imp 17862 89
all 17863
imp 17864 89
imp 17865 206
+ 5012 127
= 17867 3270
= 592 16664
imp 17869 89
all 17870
imp 17871 89
+ 16669 142
= 17 17873
imp 17874 89
all 17875
imp 17876 89
imp 17877 89
imp 17872 17878
imp 17879 89
imp 17880 89
imp 16661 17881
imp 17882 89
imp 17883 89
imp 770 17884
imp 17885 89
imp 17886 89
all 17887
imp 17888 89
imp 17889 89
all 17890
imp 17891 89
imp 17892 905
imp 17893 89
imp 17894 89
imp 8574 17895
imp 17896 89
imp 17897 89
imp 17868 17898
imp 17899 89
imp 17900 89
all 17901
imp 17902 89
imp 17903 89
all 17904
imp 17905 89
imp 17906 89
all 17907
imp 17908 89
imp 17909 89
all 17910
imp 17911 89
imp 7900 17912
imp 17913 89
imp 17866 17914
imp 17915 89
imp 17916 8606
imp 17861 17917
imp 17830 17918
imp 17757 17919
imp 8374 17920
all 17921
all 17922
+ 15891 142
= 8872 17924
imp 17925 89
all 17926
imp 17927 89
imp 17928 1588
+ 17924 1
= 17930 7675
imp 17931 89
all 17932
imp 17933 89
+ 15904 549
+ 17935 127
= 17936 4937
* 8889 9039
+ 17938 1257
= 184 17939
imp 17940 89
all 17941
imp 17942 89
imp 17943 795
all 17944
all 17945
+ 17632 829
s 17947
* 17948 5
s 17949
= 592 17950
imp 17951 89
all 17952
imp 17953 89
* 1 17950
+ 17955 142
= 17 17956
imp 17957 89
all 17958
imp 17959 89
imp 17960 89
imp 17954 17961
imp 17962 89
imp 17963 89
imp 17946 17964
imp 17965 89
imp 17966 89
imp 770 17967
imp 17968 89
imp 17969 89
all 17970
imp 17971 89
imp 17972 89
all 17973
imp 17974 89
imp 17975 1684
imp 17976 89
imp 17977 89
imp 8926 17978
imp 17979 89
imp 17980 89
imp 17937 17981
imp 17982 89
imp 17983 89
all 17984
imp 17985 89
imp 17986 89
all 17987
imp 17988 89
imp 17989 89
all 17990
imp 17991 89
imp 17992 89
all 17993
imp 17994 89
imp 17934 17995
imp 17996 89
imp 17929 17997
imp 17998 89
= 9021 3481
imp 18000 89
all 18001
imp 18002 89
imp 18003 206
+ 3913 127
= 18005 3269
= 592 16756
imp 18007 89
all 18008
imp 18009 89
+ 16761 142
= 17 18011
imp 18012 89
all 18013
imp 18014 89
imp 18015 89
imp 18010 18016
imp 18017 89
imp 18018 89
imp 16753 18019
imp 18020 89
imp 18021 89
imp 770 18022
imp 18023 89
imp 18024 89
all 18025
imp 18026 89
imp 18027 89
all 18028
imp 18029 89
imp 18030 905
imp 18031 89
imp 18032 89
imp 9066 18033
imp 18034 89
imp 18035 89
imp 18006 18036
imp 18037 89
imp 18038 89
all 18039
imp 18040 89
imp 18041 89
all 18042
imp 18043 89
imp 18044 89
all 18045
imp 18046 89
imp 18047 89
all 18048
imp 18049 89
imp 8374 18050
imp 18051 89
imp 18004 18052
imp 18053 89
imp 18054 9098
imp 9020 18055
imp 17999 18056
imp 8870 18057
imp 8866 18058
all 18059
all 18060
all 18061
spec 9577 801 5350
spec 18062 0 18063
spec 17923 127 18064
spec 17753 5 18065
spec 17619 542 18066
mp 4640 18067 17383
mp 11804 18068 5350
mp 17528 18069 5350
mp 16224 18070 5350
mp 17453 18071 5350
mp 14184 17398 18072
mp 14174 5350 18073
intro 18074
gen 18075
mp 14129 14165 18076
intro 18077
dne 18078
mp 14127 5350 18079
intro 18080
gen 18081
mp 14082 14118 18082
intro 18083
dne 18084
mp 14080 5350 18085
intro 18086
gen 18087
mp 14035 14071 18088
intro 18089
dne 18090
mp 14002 5350 18091
intro 18092
gen 18093
mp 13920 13994 18094
intro 18095
dne 18096
mp 13843 5350 18097
intro 18098
gen 18099
mp 13760 13835 18100
intro 18101
dne 18102
mp 13647 5350 18103
intro 18104
gen 18105
mp 13604 13639 18106
intro 18107
dne 18108
intro 18109
intro 18110
intro 18111
intro 18112
intro 18113
intro 18114
intro 18115
gen 18116
gen 18117
gen 18118
gen 18119
gen 18120
gen 18121
gen 18122
mp 5270 13601 18123
intro 18124
= 13649 10971
imp 18126 89
all 18127
imp 18128 89
imp 18129 206
= 13377 4211
imp 18131 89
all 18132
imp 18133 89
= 13383 4222
imp 13421 905
imp 18136 89
imp 18137 89
imp 13697 18138
imp 18139 89
imp 18140 89
imp 18135 18141
imp 18142 89
imp 18143 89
all 18144
imp 18145 89
imp 18146 89
all 18147
imp 18148 89
imp 18149 89
all 18150
imp 18151 89
imp 18152 89
all 18153
imp 18154 89
imp 18134 18155
imp 18156 89
imp 18130 18157
imp 18158 89
imp 18159 89
all 18160
spec 13831 13356 13834
= 13763 7339
imp 18163 89
all 18164
imp 18165 89
imp 18166 206
+ 7339 1
= 18168 13761
imp 18169 89
all 18170
imp 18171 89
+ 7351 127
= 18173 4641
= 592 7363
imp 18175 89
all 18176
imp 18177 89
+ 7368 142
= 17 18179
imp 18180 89
all 18181
imp 18182 89
imp 18183 89
imp 18178 18184
imp 18185 89
imp 18186 89
imp 7360 18187
imp 18188 89
imp 18189 89
imp 770 18190
imp 18191 89
imp 18192 89
all 18193
imp 18194 89
imp 18195 89
all 18196
imp 18197 89
imp 18198 905
imp 18199 89
imp 18200 89
imp 13807 18201
imp 18202 89
imp 18203 89
imp 18174 18204
imp 18205 89
imp 18206 89
all 18207
imp 18208 89
imp 18209 89
all 18210
imp 18211 89
imp 18212 89
all 18213
imp 18214 89
imp 18215 89
all 18216
imp 18217 89
imp 18172 18218
imp 18219 89
imp 18167 18220
imp 18221 89
imp 18222 89
all 18223
spec 13990 4763 13993
= 3714 3706
imp 18226 89
all 18227
imp 18228 89
imp 18229 89
all 18230
imp 18231 89
imp 8355 89
all 18233
spec 14069 394 14070
+ 4192 6436
= 8848 18236
imp 18237 89
all 18238
imp 18239 89
imp 18240 89
all 18241
imp 18242 89
= 4920 837
imp 18244 89
all 18245
imp 18246 89
imp 18247 206
= 5719 829
imp 18249 89
all 18250
imp 18251 89
+ 1835 127
= 18253 1220
= 592 7051
imp 18255 89
all 18256
imp 18257 89
+ 7056 142
= 17 18259
imp 18260 89
all 18261
imp 18262 89
imp 18263 89
imp 18258 18264
imp 18265 89
imp 18266 89
imp 7048 18267
imp 18268 89
imp 18269 89
imp 770 18270
imp 18271 89
imp 18272 89
all 18273
imp 18274 89
imp 18275 89
all 18276
imp 18277 89
imp 18278 905
imp 18279 89
imp 18280 89
imp 5039 18281
imp 18282 89
imp 18283 89
imp 18254 18284
imp 18285 89
imp 18286 89
all 18287
imp 18288 89
imp 18289 89
all 18290
imp 18291 89
imp 18292 89
all 18293
imp 18294 89
imp 18295 89
all 18296
imp 18297 89
imp 18252 18298
imp 18299 89
imp 18248 18300
imp 18301 89
imp 18302 89
all 18303
spec 14116 872 14117
+ 720 3962
+ 3699 3964
= 18306 18307
imp 18308 89
all 18309
imp 18310 89
imp 18311 89
all 18312
imp 18313 89
* 17 542
+ 18315 3964
= 3963 18316
imp 18317 89
all 18318
imp 18319 89
imp 18320 89
all 18321
imp 18322 89
+ 394 3962
* 127 542
+ 18325 3964
= 18324 18326
imp 18327 89
all 18328
imp 18329 89
imp 18330 89
all 18331
imp 18332 89
* 5 142
* 1 142
+ 18334 18335
= 3704 18336
= 542 2439
= 549 1912
+ 2883 59
= 4192 18340
* 142 549
+ 18342 3433
= 14185 18343
imp 18344 89
all 18345
imp 18346 89
imp 18347 89
all 18348
imp 18349 89
= 14175 3434
imp 18351 89
all 18352
imp 18353 89
imp 18354 89
all 18355
imp 18356 89
+ 800 3431
+ 4392 3433
= 18358 18359
imp 18360 89
all 18361
imp 18362 89
imp 18363 89
all 18364
imp 18365 89
imp 18357 18366
imp 18350 18367
imp 18341 18368
imp 18339 18369
+ 18325 59
= 3699 18371
* 394 720
+ 18373 7878
= 14201 18374
imp 18375 89
all 18376
imp 18377 89
imp 18378 89
all 18379
imp 18380 89
= 14211 7879
imp 18382 89
all 18383
imp 18384 89
imp 18385 89
all 18386
imp 18387 89
+ 829 7876
+ 3724 7878
= 18389 18390
imp 18391 89
all 18392
imp 18393 89
imp 18394 89
all 18395
imp 18396 89
imp 18388 18397
imp 18381 18398
imp 18372 18399
imp 3698 18400
all 18401
= 800 14233
= 4392 14235
+ 771 8122
+ 5092 8124
= 18405 18406
imp 18407 89
all 18408
imp 18409 89
imp 18410 89
all 18411
imp 18412 89
imp 14254 18413
imp 14246 18414
imp 18404 18415
imp 18403 18416
all 18417
all 18418
= 829 14269
= 3724 3700
+ 3704 8598
= 14273 18422
imp 18423 89
all 18424
imp 18425 89
imp 18426 89
all 18427
imp 18428 89
+ 1257 8596
+ 4411 8598
= 18430 18431
imp 18432 89
all 18433
imp 18434 89
imp 18435 89
all 18436
imp 18437 89
imp 14289 18438
imp 18429 18439
imp 18421 18440
imp 18420 18441
all 18442
all 18443
all 18444
+ 720 142
= 771 18446
= 5092 3700
+ 542 9088
= 18449 9091
imp 18450 89
all 18451
imp 18452 89
imp 18453 89
all 18454
imp 18455 89
+ 1220 9088
+ 3770 9090
= 18457 18458
imp 18459 89
all 18460
imp 18461 89
imp 18462 89
all 18463
imp 18464 89
imp 18456 18465
imp 14316 18466
imp 18448 18467
imp 18447 18468
all 18469
all 18470
all 18471
all 18472
= 1257 2165
+ 549 9558
= 18475 14345
imp 18476 89
all 18477
imp 18478 89
imp 18479 89
all 18480
imp 18481 89
+ 1249 9558
+ 3235 9560
= 18483 18484
imp 18485 89
all 18486
imp 18487 89
imp 18488 89
all 18489
imp 18490 89
imp 14360 18491
imp 18482 18492
imp 14307 18493
imp 18474 18494
all 18495
all 18496
all 18497
all 18498
all 18499
= 1220 2165
* 1257 542
= 18502 3700
+ 1212 10060
* 1249 720
+ 18505 10062
= 18504 18506
imp 18507 89
all 18508
imp 18509 89
imp 18510 89
all 18511
imp 18512 89
imp 14396 18513
imp 14388 18514
imp 18503 18515
imp 18501 18516
all 18517
all 18518
all 18519
all 18520
all 18521
all 18522
+ 3251 10474
+ 3724 10476
= 18524 18525
imp 18526 89
all 18527
imp 18528 89
imp 18529 89
all 18530
imp 18531 89
imp 14434 18532
imp 14426 18533
imp 3701 18534
imp 14378 18535
all 18536
all 18537
all 18538
all 18539
all 18540
all 18541
all 18542
+ 829 10762
= 18544 14473
imp 18545 89
all 18546
imp 18547 89
imp 18548 89
all 18549
imp 18550 89
imp 14471 18551
imp 14463 18552
imp 3701 18553
imp 3698 18554
all 18555
all 18556
all 18557
all 18558
all 18559
all 18560
all 18561
all 18562
spec 3745 771 5350
spec 18563 542 18564
spec 18543 394 18565
spec 18523 142 18566
spec 18500 127 18567
spec 18473 17 18568
spec 18445 5 18569
spec 18419 142 18570
spec 18402 1 18571
spec 18370 142 18572
s 13382
= 4925 18574
imp 18575 89
all 18576
imp 18577 89
imp 18578 1588
+ 18574 1
= 18580 4222
imp 18581 89
all 18582
imp 18583 89
+ 13394 127
= 18585 4935
+ 9168 3251
s 18587
= 184 18588
imp 18589 89
all 18590
imp 18591 89
imp 18592 795
all 18593
all 18594
s 7226
s 18596
* 18597 5
s 18598
= 592 18599
imp 18600 89
all 18601
imp 18602 89
* 1 18599
+ 18604 142
= 17 18605
imp 18606 89
all 18607
imp 18608 89
imp 18609 89
imp 18603 18610
imp 18611 89
imp 18612 89
imp 18595 18613
imp 18614 89
imp 18615 89
imp 770 18616
imp 18617 89
imp 18618 89
all 18619
imp 18620 89
imp 18621 89
all 18622
imp 18623 89
imp 18624 1684
imp 18625 89
imp 18626 89
imp 4973 18627
imp 18628 89
imp 18629 89
imp 18586 18630
imp 18631 89
imp 18632 89
all 18633
imp 18634 89
imp 18635 89
all 18636
imp 18637 89
imp 18638 89
all 18639
imp 18640 89
imp 18641 89
all 18642
imp 18643 89
imp 18584 18644
imp 18645 89
imp 18579 18646
imp 18647 89
= 4925 13382
imp 18649 89
all 18650
imp 18651 89
imp 18652 2800
+ 13382 1
= 18654 4222
imp 18655 89
all 18656
imp 18657 89
+ 13393 127
= 18659 4935
= 184 18587
imp 18661 89
all 18662
imp 18663 89
imp 18664 795
all 18665
all 18666
* 18596 5
s 18668
= 592 18669
imp 18670 89
all 18671
imp 18672 89
* 1 18669
+ 18674 142
= 17 18675
imp 18676 89
all 18677
imp 18678 89
imp 18679 89
imp 18673 18680
imp 18681 89
imp 18682 89
imp 18667 18683
imp 18684 89
imp 18685 89
imp 770 18686
imp 18687 89
imp 18688 89
all 18689
imp 18690 89
imp 18691 89
all 18692
imp 18693 89
imp 18694 5625
imp 18695 89
imp 18696 89
imp 4973 18697
imp 18698 89
imp 18699 89
imp 18660 18700
imp 18701 89
imp 18702 89
all 18703
imp 18704 89
imp 18705 89
all 18706
imp 18707 89
imp 18708 89
all 18709
imp 18710 89
imp 18711 89
all 18712
imp 18713 89
imp 18658 18714
imp 18715 89
imp 18653 18716
imp 18717 89
s 4223
+ 18719 1
= 18720 18574
imp 18721 89
all 18722
imp 18723 89
imp 18724 13605
= 18580 4223
imp 18726 89
all 18727
imp 18728 89
= 18585 7905
= 184 7687
imp 18731 89
all 18732
imp 18733 89
imp 18734 795
all 18735
all 18736
s 4946
* 18738 5
s 18739
= 799 18740
imp 18741 89
all 18742
imp 18743 89
* 1 18740
+ 18745 394
= 17 18746
imp 18747 89
all 18748
imp 18749 89
imp 18750 89
imp 18744 18751
imp 18752 89
imp 18753 89
imp 18737 18754
imp 18755 89
imp 18756 89
imp 770 18757
imp 18758 89
imp 18759 89
all 18760
imp 18761 89
imp 18762 89
all 18763
imp 18764 89
imp 18624 16952
imp 18766 89
imp 18767 89
imp 18765 18768
imp 18769 89
imp 18770 89
imp 18730 18771
imp 18772 89
imp 18773 89
all 18774
imp 18775 89
imp 18776 89
all 18777
imp 18778 89
imp 18779 89
all 18780
imp 18781 89
imp 18782 89
all 18783
imp 18784 89
imp 18729 18785
imp 18786 89
imp 18725 18787
imp 18788 89
s 7223
= 14693 18790
imp 18791 89
all 18792
imp 18793 89
imp 18794 16553
+ 18790 1
= 18796 4642
imp 18797 89
all 18798
imp 18799 89
+ 7234 127
= 18801 8379
+ 9639 3801
s 18803
= 184 18804
imp 18805 89
all 18806
imp 18807 89
imp 18808 795
all 18809
all 18810
+ 8681 1212
s 18812
s 18813
* 18814 5
s 18815
= 592 18816
imp 18817 89
all 18818
imp 18819 89
* 1 18816
+ 18821 142
= 17 18822
imp 18823 89
all 18824
imp 18825 89
imp 18826 89
imp 18820 18827
imp 18828 89
imp 18829 89
imp 18811 18830
imp 18831 89
imp 18832 89
imp 770 18833
imp 18834 89
imp 18835 89
all 18836
imp 18837 89
imp 18838 89
all 18839
imp 18840 89
imp 18841 16560
imp 18842 89
imp 18843 89
imp 14739 18844
imp 18845 89
imp 18846 89
imp 18802 18847
imp 18848 89
imp 18849 89
all 18850
imp 18851 89
imp 18852 89
all 18853
imp 18854 89
imp 18855 89
all 18856
imp 18857 89
imp 18858 89
all 18859
imp 18860 89
imp 18800 18861
imp 18862 89
imp 18795 18863
imp 18864 89
= 4643 7223
imp 18866 89
all 18867
imp 18868 89
imp 18869 1203
+ 7223 1
= 18871 4641
imp 18872 89
all 18873
imp 18874 89
+ 4451 127
= 18876 4414
= 184 18803
imp 18878 89
all 18879
imp 18880 89
imp 18881 795
all 18882
all 18883
* 18813 5
s 18885
= 592 18886
imp 18887 89
all 18888
imp 18889 89
* 1 18886
+ 18891 142
= 17 18892
imp 18893 89
all 18894
imp 18895 89
imp 18896 89
imp 18890 18897
imp 18898 89
imp 18899 89
imp 18884 18900
imp 18901 89
imp 18902 89
imp 770 18903
imp 18904 89
imp 18905 89
all 18906
imp 18907 89
imp 18908 89
all 18909
imp 18910 89
imp 18911 1291
imp 18912 89
imp 18913 89
imp 4690 18914
imp 18915 89
imp 18916 89
imp 18877 18917
imp 18918 89
imp 18919 89
all 18920
imp 18921 89
imp 18922 89
all 18923
imp 18924 89
imp 18925 89
all 18926
imp 18927 89
imp 18928 89
all 18929
imp 18930 89
imp 18875 18931
imp 18932 89
imp 18870 18933
imp 18934 89
= 4643 18790
imp 18936 89
all 18937
imp 18938 89
imp 18939 206
= 18796 4641
imp 18941 89
all 18942
imp 18943 89
= 18801 4414
imp 18841 905
imp 18946 89
imp 18947 89
imp 4690 18948
imp 18949 89
imp 18950 89
imp 18945 18951
imp 18952 89
imp 18953 89
all 18954
imp 18955 89
imp 18956 89
all 18957
imp 18958 89
imp 18959 89
all 18960
imp 18961 89
imp 18962 89
all 18963
imp 18964 89
imp 18944 18965
imp 18966 89
imp 18940 18967
imp 18968 89
= 549 143
imp 18969 18970
imp 18935 18971
imp 18865 18972
= 14771 4461
imp 18974 89
all 18975
imp 18976 89
imp 18977 14698
+ 4461 1
= 18979 4422
imp 18980 89
all 18981
imp 18982 89
s 13385
+ 18984 127
= 18985 8871
+ 14823 3270
s 18987
= 184 18988
imp 18989 89
all 18990
imp 18991 89
imp 18992 795
all 18993
all 18994
s 18588
* 18996 5
s 18997
= 592 18998
imp 18999 89
all 19000
imp 19001 89
* 1 18998
+ 19003 142
= 17 19004
imp 19005 89
all 19006
imp 19007 89
imp 19008 89
imp 19002 19009
imp 19010 89
imp 19011 89
imp 18995 19012
imp 19013 89
imp 19014 89
imp 770 19015
imp 19016 89
imp 19017 89
all 19018
imp 19019 89
imp 19020 89
all 19021
imp 19022 89
imp 19023 14745
imp 19024 89
imp 19025 89
imp 14822 19026
imp 19027 89
imp 19028 89
imp 18986 19029
imp 19030 89
imp 19031 89
all 19032
imp 19033 89
imp 19034 89
all 19035
imp 19036 89
imp 19037 89
all 19038
imp 19039 89
imp 19040 89
all 19041
imp 19042 89
imp 18983 19043
imp 19044 89
imp 18978 19045
imp 19046 89
= 7659 4460
imp 19048 89
all 19049
imp 19050 89
imp 19051 1332
+ 4460 1
= 19053 4214
imp 19054 89
all 19055
imp 19056 89
+ 13385 127
= 19058 7675
= 184 18987
imp 19060 89
all 19061
imp 19062 89
imp 19063 795
all 19064
all 19065
* 18588 5
s 19067
= 592 19068
imp 19069 89
all 19070
imp 19071 89
* 1 19068
+ 19073 142
= 17 19074
imp 19075 89
all 19076
imp 19077 89
imp 19078 89
imp 19072 19079
imp 19080 89
imp 19081 89
imp 19066 19082
imp 19083 89
imp 19084 89
imp 770 19085
imp 19086 89
imp 19087 89
all 19088
imp 19089 89
imp 19090 89
all 19091
imp 19092 89
imp 19093 1404
imp 19094 89
imp 19095 89
imp 7714 19096
imp 19097 89
imp 19098 89
imp 19059 19099
imp 19100 89
imp 19101 89
all 19102
imp 19103 89
imp 19104 89
all 19105
imp 19106 89
imp 19107 89
all 19108
imp 19109 89
imp 19110 89
all 19111
imp 19112 89
imp 19057 19113
imp 19114 89
imp 19052 19115
imp 19116 89
= 7659 4461
imp 19118 89
all 19119
imp 19120 89
imp 19121 206
= 18979 4214
imp 19123 89
all 19124
imp 19125 89
= 18985 7675
imp 19023 905
imp 19128 89
imp 19129 89
imp 7714 19130
imp 19131 89
imp 19132 89
imp 19127 19133
imp 19134 89
imp 19135 89
all 19136
imp 19137 89
imp 19138 89
all 19139
imp 19140 89
imp 19141 89
all 19142
imp 19143 89
imp 19144 89
all 19145
imp 19146 89
imp 19126 19147
imp 19148 89
imp 19122 19149
imp 19150 89
= 720 8
imp 19151 19152
imp 19117 19153
imp 19047 19154
all 19155
= 15002 13394
imp 19157 89
all 19158
imp 19159 89
imp 19160 1588
+ 13394 1
= 19162 7905
imp 19163 89
all 19164
imp 19165 89
+ 18596 127
= 19167 4946
+ 15053 3269
s 19169
= 184 19170
imp 19171 89
all 19172
imp 19173 89
imp 19174 795
all 19175
all 19176
s 18804
* 19178 5
s 19179
= 592 19180
imp 19181 89
all 19182
imp 19183 89
* 1 19180
+ 19185 142
= 17 19186
imp 19187 89
all 19188
imp 19189 89
imp 19190 89
imp 19184 19191
imp 19192 89
imp 19193 89
imp 19177 19194
imp 19195 89
imp 19196 89
imp 770 19197
imp 19198 89
imp 19199 89
all 19200
imp 19201 89
imp 19202 89
all 19203
imp 19204 89
imp 19205 1684
imp 19206 89
imp 19207 89
imp 15052 19208
imp 19209 89
imp 19210 89
imp 19168 19211
imp 19212 89
imp 19213 89
all 19214
imp 19215 89
imp 19216 89
all 19217
imp 19218 89
imp 19219 89
all 19220
imp 19221 89
imp 19222 89
all 19223
imp 19224 89
imp 19166 19225
imp 19226 89
imp 19161 19227
imp 19228 89
= 7906 13393
imp 19230 89
all 19231
imp 19232 89
imp 19233 1332
+ 13393 1
= 19235 4935
imp 19236 89
all 19237
imp 19238 89
+ 7226 127
= 19240 4945
= 184 19169
imp 19242 89
all 19243
imp 19244 89
imp 19245 795
all 19246
all 19247
* 18804 5
s 19249
= 592 19250
imp 19251 89
all 19252
imp 19253 89
* 1 19250
+ 19255 142
= 17 19256
imp 19257 89
all 19258
imp 19259 89
imp 19260 89
imp 19254 19261
imp 19262 89
imp 19263 89
imp 19248 19264
imp 19265 89
imp 19266 89
imp 770 19267
imp 19268 89
imp 19269 89
all 19270
imp 19271 89
imp 19272 89
all 19273
imp 19274 89
imp 19275 1404
imp 19276 89
imp 19277 89
imp 7960 19278
imp 19279 89
imp 19280 89
imp 19241 19281
imp 19282 89
imp 19283 89
all 19284
imp 19285 89
imp 19286 89
all 19287
imp 19288 89
imp 19289 89
all 19290
imp 19291 89
imp 19292 89
all 19293
imp 19294 89
imp 19239 19295
imp 19296 89
imp 19234 19297
imp 19298 89
= 7906 13394
imp 19300 89
all 19301
imp 19302 89
imp 19303 206
= 19162 4935
imp 19305 89
all 19306
imp 19307 89
= 19167 4945
imp 19205 905
imp 19310 89
imp 19311 89
imp 7960 19312
imp 19313 89
imp 19314 89
imp 19309 19315
imp 19316 89
imp 19317 89
all 19318
imp 19319 89
imp 19320 89
all 19321
imp 19322 89
imp 19323 89
all 19324
imp 19325 89
imp 19326 89
all 19327
imp 19328 89
imp 19308 19329
imp 19330 89
imp 19304 19331
imp 19332 89
imp 19333 2429
imp 19299 19334
imp 19229 19335
all 19336
all 19337
= 15231 591
imp 19339 89
all 19340
imp 19341 89
imp 19342 1588
= 592 8379
imp 19344 89
all 19345
imp 19346 89
= 2061 4663
imp 15278 2407
imp 19349 89
imp 19350 89
imp 19348 19351
imp 19352 89
imp 19353 89
all 19354
imp 19355 89
imp 19356 89
all 19357
imp 19358 89
imp 19359 89
all 19360
imp 19361 89
imp 19362 89
all 19363
imp 19364 89
imp 19347 19365
imp 19366 89
imp 19343 19367
imp 19368 89
= 8380 142
imp 19370 89
all 19371
imp 19372 89
imp 19373 1332
= 143 4414
imp 19375 89
all 19376
imp 19377 89
= 1718 4662
imp 8434 1770
imp 19380 89
imp 19381 89
imp 19379 19382
imp 19383 89
imp 19384 89
all 19385
imp 19386 89
imp 19387 89
all 19388
imp 19389 89
imp 19390 89
all 19391
imp 19392 89
imp 19393 89
all 19394
imp 19395 89
imp 19378 19396
imp 19397 89
imp 19374 19398
imp 19399 89
= 8380 591
imp 19401 89
all 19402
imp 19403 89
imp 19404 206
= 592 4414
imp 19406 89
all 19407
imp 19408 89
= 2061 4662
imp 8434 2100
imp 19411 89
imp 19412 89
imp 19410 19413
imp 19414 89
imp 19415 89
all 19416
imp 19417 89
imp 19418 89
all 19419
imp 19420 89
imp 19421 89
all 19422
imp 19423 89
imp 19424 89
all 19425
imp 19426 89
imp 19409 19427
imp 19428 89
imp 19405 19429
imp 19430 89
imp 19431 2429
imp 19400 19432
imp 19369 19433
all 19434
all 19435
all 19436
spec 2436 4412 5350
spec 19437 4409 19438
spec 19338 542 19439
spec 19156 127 19440
spec 18973 17 19441
= 14693 5
imp 19443 89
all 19444
imp 19445 89
imp 19446 16553
= 8 4642
imp 19448 89
all 19449
imp 19450 89
= 1912 8379
imp 1961 16560
imp 19453 89
imp 19454 89
imp 14739 19455
imp 19456 89
imp 19457 89
imp 19452 19458
imp 19459 89
imp 19460 89
all 19461
imp 19462 89
imp 19463 89
all 19464
imp 19465 89
imp 19466 89
all 19467
imp 19468 89
imp 19469 89
all 19470
imp 19471 89
imp 19451 19472
imp 19473 89
imp 19447 19474
imp 19475 89
s 4409
+ 7536 837
= 19478 1
* 720 771
+ 549 19480
+ 51 19481
= 1 18574
= 18574 1
+ 19481 51
+ 720 15635
+ 19486 51
= 19487 1
+ 51 19480
+ 549 19489
+ 720 246
+ 51 6181
= 19491 19492
+ 800 8
+ 5 6379
= 19494 19495
all 19496
spec 34 549 5350
spec 19497 51 19498
spec 19493 19480 19499
+ 19480 51
+ 549 19501
+ 720 15657
= 19503 6181
+ 15635 1
+ 1 15635
= 19505 19506
spec 15 19480 5350
spec 19507 51 19508
refl 19502
law 19510
subst 19504 19501 19489 19509 19511
+ 19486 1
+ 720 19505
= 19513 19514
+ 800 5
+ 19516 1
= 19517 19494
all 19518
spec 23 549 5350
spec 19519 19480 19520
spec 19515 51 19521
subst 19488 19502 19490 19512 19522
subst 19488 19490 19482 19500 19523
s 19481
= 1 19487
+ 19481 0
s 19527
+ 19486 0
s 19529
= 19530 208
add0 19481
law 19532
refl 19528
law 19534
subst 19531 19527 19481 19533 19535
addS 19481 0
law 19537
subst 19488 19528 19525 19536 19538
refl 19485
law 19540
subst 19526 19485 19525 19539 19541
= 18574 208
= 13382 1
+ 19480 549
spec 19507 549 19508
+ 1 720
= 13382 19547
* 1 1257
= 6436 19549
spec 66 771 5350
spec 19550 720 19551
refl 4409
law 19553
subst 19548 4408 19480 19552 19554
subst 19544 19545 19481 19546 19555
refl 19477
law 19557
subst 19543 4409 19481 19556 19558
subst 19484 19525 19485 19542 19559
subst 19484 19485 19482 19524 19560
subst 19483 19477 19482 19561 19558
+ 51 549
+ 19480 19563
+ 51 720
+ 15635 19565
= 19566 1
+ 51 19545
+ 15635 720
+ 51 19569
= 19570 246
refl 19568
law 19572
subst 19571 19545 19481 19546 19573
+ 15635 246
+ 51 19505
= 19575 19576
+ 15641 8
+ 5 15662
= 19578 19579
all 19580
spec 34 19480 5350
spec 19581 51 19582
spec 19577 549 19583
subst 19567 19568 19482 19574 19584
+ 19480 1197
+ 15635 837
= 19587 19505
= 837 1
+ 549 51
= 6181 19547
spec 15 549 5350
spec 19591 51 19592
+ 720 51
= 1 19594
= 19594 1
+ 549 0
s 19597
+ 720 0
s 19599
= 19600 208
add0 549
law 19602
refl 19598
law 19604
subst 19601 19597 549 19603 19605
addS 549 0
law 19607
subst 19596 19598 1197 19606 19608
refl 19590
law 19610
subst 19595 19590 1197 19609 19611
subst 19589 19590 19563 19593 19612
refl 19586
law 19614
subst 19588 1197 19563 19613 19615
+ 1 837
= 19478 19617
refl 4774
law 19619
subst 19618 4408 19480 19552 19620
subst 19479 19586 19564 19616 19621
subst 19479 19564 19482 19585 19622
subst 19479 19482 19477 19562 19623
= 7 7351
imp 19625 89
all 19626
imp 19627 89
imp 19628 16553
+ 7351 1
= 19630 5
imp 19631 89
all 19632
imp 19633 89
+ 4815 127
= 19635 142
+ 9639 3913
= 184 19637
imp 19638 89
all 19639
imp 19640 89
imp 19641 795
all 19642
all 19643
+ 8681 5371
s 19645
* 19646 5
s 19647
= 592 19648
imp 19649 89
all 19650
imp 19651 89
* 1 19648
+ 19653 142
= 17 19654
imp 19655 89
all 19656
imp 19657 89
imp 19658 89
imp 19652 19659
imp 19660 89
imp 19661 89
imp 19644 19662
imp 19663 89
imp 19664 89
imp 770 19665
imp 19666 89
imp 19667 89
all 19668
imp 19669 89
imp 19670 89
all 19671
imp 19672 89
imp 19673 16560
imp 19674 89
imp 19675 89
imp 1513 19676
imp 19677 89
imp 19678 89
imp 19636 19679
imp 19680 89
imp 19681 89
all 19682
imp 19683 89
imp 19684 89
all 19685
imp 19686 89
imp 19687 89
all 19688
imp 19689 89
imp 19690 89
all 19691
imp 19692 89
imp 19634 19693
imp 19694 89
imp 19629 19695
imp 19696 89
= 7539 1
* 829 771
+ 800 19699
+ 51 19700
= 1 4223
= 4223 1
+ 19700 51
= 15964 1
+ 51 19699
+ 800 19706
+ 829 246
+ 51 9772
= 19708 19709
+ 771 8
+ 5 15972
= 19711 19712
all 19713
spec 34 800 5350
spec 19714 51 19715
spec 19710 19699 19716
+ 19699 51
+ 800 19718
= 15984 9772
+ 15959 1
+ 1 15959
= 19721 19722
spec 15 19699 5350
spec 19723 51 19724
refl 19719
law 19726
subst 19720 19718 19706 19725 19727
+ 15960 1
+ 829 19721
= 19729 19730
+ 771 5
+ 19732 1
= 19733 19711
all 19734
spec 23 800 5350
spec 19735 19699 19736
spec 19731 51 19737
subst 19705 19719 19707 19728 19738
subst 19705 19707 19701 19717 19739
s 19700
= 1 15964
+ 19700 0
s 19743
= 16011 208
add0 19700
law 19746
refl 19744
law 19748
subst 19745 19743 19700 19747 19749
addS 19700 0
law 19751
subst 19705 19744 19741 19750 19752
refl 19704
law 19754
subst 19742 19704 19741 19753 19755
= 4223 208
= 4222 1
+ 19699 800
spec 19723 800 19724
= 4222 15845
spec 19550 829 19551
refl 4412
law 19763
subst 19761 4411 19699 19762 19764
subst 19758 19759 19700 19760 19765
refl 13921
law 19767
subst 19757 4412 19700 19766 19768
subst 19703 19741 19704 19756 19769
subst 19703 19704 19701 19740 19770
subst 19702 13921 19701 19771 19768
+ 19699 15802
= 16043 1
+ 51 19759
= 16047 246
refl 19775
law 19777
subst 19776 19759 19700 19760 19778
+ 15959 246
+ 51 19721
= 19780 19781
+ 15965 8
+ 5 15988
= 19783 19784
all 19785
spec 34 19699 5350
spec 19786 51 19787
spec 19782 800 19788
subst 19774 19775 19701 19779 19789
+ 19699 801
= 16067 19721
refl 19791
law 19793
subst 19792 801 15802 15868 19794
+ 1 1347
= 7539 19796
refl 4776
law 19798
subst 19797 4411 19699 19762 19799
subst 19698 19791 19773 19795 19800
subst 19698 19773 19701 19790 19801
subst 19698 19701 13921 19772 19802
subst 19697 4776 13921 19803 5350
subst 19476 4774 19477 19624 19804
mp 18789 19442 19805
mp 18718 19806 5350
= 4643 5
imp 19808 89
all 19809
imp 19810 89
imp 19811 2800
= 8 4641
imp 19813 89
all 19814
imp 19815 89
= 1912 4414
imp 4690 11054
imp 19818 89
imp 19819 89
imp 19817 19820
imp 19821 89
imp 19822 89
all 19823
imp 19824 89
imp 19825 89
all 19826
imp 19827 89
imp 19828 89
all 19829
imp 19830 89
imp 19831 89
all 19832
imp 19833 89
imp 19816 19834
imp 19835 89
imp 19812 19836
imp 19837 89
imp 19628 2800
imp 19673 5625
imp 19840 89
imp 19841 89
imp 1513 19842
imp 19843 89
imp 19844 89
imp 19636 19845
imp 19846 89
imp 19847 89
all 19848
imp 19849 89
imp 19850 89
all 19851
imp 19852 89
imp 19853 89
all 19854
imp 19855 89
imp 19856 89
all 19857
imp 19858 89
imp 19634 19859
imp 19860 89
imp 19839 19861
imp 19862 89
subst 19863 4412 4412 19764 5350
subst 19838 4774 19477 19624 19864
mp 18648 19807 19865
mp 18338 18573 19866
= 4192 1
* 8 142
* 18 394
= 19870 1
+ 18335 18334
* 5 394
+ 2883 19873
= 1 19874
+ 2883 1
+ 1 2883
= 19876 19877
spec 15 18334 5350
spec 19878 18335 19879
refl 18336
law 19881
subst 19875 18336 19872 19880 19882
* 13 142
+ 5 17
* 19885 1
+ 59 70
= 19886 19887
spec 80 1 5350
spec 79 5 19889
spec 19888 142 19890
* 1 394
= 19870 19892
= 25 42
spec 15 5 5350
spec 19894 1 19895
refl 19869
law 19897
subst 19893 8 13 19896 19898
subst 19871 19884 19872 19891 19899
subst 19871 19872 18336 19883 19900
= 4192 19892
imp 8820 1332
imp 5039 16989
imp 19904 89
imp 19905 89
imp 8826 19906
imp 19907 89
imp 19908 89
all 19909
imp 19910 89
imp 19911 89
all 19912
imp 19913 89
imp 19914 89
all 19915
imp 19916 89
imp 19917 89
all 19918
imp 19919 89
imp 8825 19920
imp 19921 89
imp 19903 19922
imp 19923 89
= 9109 837
imp 19925 89
all 19926
imp 19927 89
imp 19928 8635
= 5719 1347
imp 19930 89
all 19931
imp 19932 89
= 18253 1221
imp 18278 8723
imp 19935 89
imp 19936 89
imp 9273 19937
imp 19938 89
imp 19939 89
imp 19934 19940
imp 19941 89
imp 19942 89
all 19943
imp 19944 89
imp 19945 89
all 19946
imp 19947 89
imp 19948 89
all 19949
imp 19950 89
imp 19951 89
all 19952
imp 19953 89
imp 19933 19954
imp 19955 89
imp 19929 19956
imp 19957 89
= 9579 801
imp 19959 89
all 19960
imp 19961 89
imp 19962 13605
= 5987 1835
imp 19964 89
all 19965
imp 19966 89
+ 1258 127
= 19968 3481
= 592 8767
imp 19970 89
all 19971
imp 19972 89
+ 8772 142
= 17 19974
imp 19975 89
all 19976
imp 19977 89
imp 19978 89
imp 19973 19979
imp 19980 89
imp 19981 89
imp 8764 19982
imp 19983 89
imp 19984 89
imp 770 19985
imp 19986 89
imp 19987 89
all 19988
imp 19989 89
imp 19990 89
all 19991
imp 19992 89
imp 19993 16952
imp 19994 89
imp 19995 89
imp 9745 19996
imp 19997 89
imp 19998 89
imp 19969 19999
imp 20000 89
imp 20001 89
all 20002
imp 20003 89
imp 20004 89
all 20005
imp 20006 89
imp 20007 89
all 20008
imp 20009 89
imp 20010 89
all 20011
imp 20012 89
imp 19967 20013
imp 20014 89
imp 19963 20015
imp 20016 89
imp 9298 1588
imp 6409 1684
imp 20019 89
imp 20020 89
imp 3940 20021
imp 20022 89
imp 20023 89
imp 9304 20024
imp 20025 89
imp 20026 89
all 20027
imp 20028 89
imp 20029 89
all 20030
imp 20031 89
imp 20032 89
all 20033
imp 20034 89
imp 20035 89
all 20036
imp 20037 89
imp 9303 20038
imp 20039 89
imp 20018 20040
imp 20041 89
= 3895 801
imp 20043 89
all 20044
imp 20045 89
imp 20046 206
= 5987 771
imp 20048 89
all 20049
imp 20050 89
= 19968 1249
imp 19993 905
imp 20053 89
imp 20054 89
imp 3940 20055
imp 20056 89
imp 20057 89
imp 20052 20058
imp 20059 89
imp 20060 89
all 20061
imp 20062 89
imp 20063 89
all 20064
imp 20065 89
imp 20066 89
all 20067
imp 20068 89
imp 20069 89
all 20070
imp 20071 89
imp 20051 20072
imp 20073 89
imp 20047 20074
imp 20075 89
= 542 25
imp 20076 20077
imp 20042 20078
imp 20017 20079
= 10081 1347
imp 20081 89
all 20082
imp 20083 89
imp 20084 16553
= 4920 1258
imp 20086 89
all 20087
imp 20088 89
= 17404 5371
imp 17429 16560
imp 20091 89
imp 20092 89
imp 10246 20093
imp 20094 89
imp 20095 89
imp 20090 20096
imp 20097 89
imp 20098 89
all 20099
imp 20100 89
imp 20101 89
all 20102
imp 20103 89
imp 20104 89
all 20105
imp 20106 89
imp 20107 89
all 20108
imp 20109 89
imp 20089 20110
imp 20111 89
imp 20085 20112
imp 20113 89
imp 9770 1332
imp 9802 1404
imp 20116 89
imp 20117 89
imp 3409 20118
imp 20119 89
imp 20120 89
imp 9778 20121
imp 20122 89
imp 20123 89
all 20124
imp 20125 89
imp 20126 89
all 20127
imp 20128 89
imp 20129 89
all 20130
imp 20131 89
imp 20132 89
all 20133
imp 20134 89
imp 9776 20135
imp 20136 89
imp 20115 20137
imp 20138 89
imp 17402 206
imp 17429 905
imp 20141 89
imp 20142 89
imp 3409 20143
imp 20144 89
imp 20145 89
imp 17405 20146
imp 20147 89
imp 20148 89
all 20149
imp 20150 89
imp 20151 89
all 20152
imp 20153 89
imp 20154 89
all 20155
imp 20156 89
imp 20157 89
all 20158
imp 20159 89
imp 4924 20160
imp 20161 89
imp 20140 20162
imp 20163 89
= 549 8
imp 20164 20165
imp 20139 20166
imp 20114 20167
all 20168
= 16644 1835
imp 20170 89
all 20171
imp 20172 89
imp 20173 1588
= 3895 1221
imp 20175 89
all 20176
imp 20177 89
= 17565 5012
imp 17590 1684
imp 20180 89
imp 20181 89
imp 16689 20182
imp 20183 89
imp 20184 89
imp 20179 20185
imp 20186 89
imp 20187 89
all 20188
imp 20189 89
imp 20190 89
all 20191
imp 20192 89
imp 20193 89
all 20194
imp 20195 89
imp 20196 89
all 20197
imp 20198 89
imp 20178 20199
imp 20200 89
imp 20174 20201
imp 20202 89
imp 16873 1332
imp 16904 1404
imp 20205 89
imp 20206 89
imp 7854 20207
imp 20208 89
imp 20209 89
imp 16880 20210
imp 20211 89
imp 20212 89
all 20213
imp 20214 89
imp 20215 89
all 20216
imp 20217 89
imp 20218 89
all 20219
imp 20220 89
imp 20221 89
all 20222
imp 20223 89
imp 16878 20224
imp 20225 89
imp 20204 20226
imp 20227 89
imp 17614 2429
imp 20228 20229
imp 20203 20230
all 20231
all 20232
= 16736 591
imp 20234 89
all 20235
imp 20236 89
imp 20237 1588
= 592 3481
imp 20239 89
all 20240
imp 20241 89
= 2061 3913
imp 16781 2407
imp 20244 89
imp 20245 89
imp 20243 20246
imp 20247 89
imp 20248 89
all 20249
imp 20250 89
imp 20251 89
all 20252
imp 20253 89
imp 20254 89
all 20255
imp 20256 89
imp 20257 89
all 20258
imp 20259 89
imp 20242 20260
imp 20261 89
imp 20238 20262
imp 20263 89
= 8055 591
imp 20265 89
all 20266
imp 20267 89
imp 20268 206
= 2061 3801
imp 8100 2100
imp 20271 89
imp 20272 89
imp 20270 20273
imp 20274 89
imp 20275 89
all 20276
imp 20277 89
imp 20278 89
all 20279
imp 20280 89
imp 20281 89
all 20282
imp 20283 89
imp 20284 89
all 20285
imp 20286 89
imp 7658 20287
imp 20288 89
imp 20269 20289
imp 20290 89
imp 20291 2429
imp 8528 20292
imp 20264 20293
all 20294
all 20295
all 20296
spec 2436 800 5350
spec 20297 549 20298
spec 20233 394 20299
spec 20169 5 20300
spec 20080 1 20301
mp 19958 20302 5350
mp 19924 20303 5350
mp 18302 20304 5350
refl 3704
law 20306
subst 19902 394 8 20305 20307
subst 19868 19869 18336 19901 20308
mp 18337 19867 20309
imp 9298 1203
imp 6409 1291
imp 20312 89
imp 20313 89
imp 3940 20314
imp 20315 89
imp 20316 89
imp 9304 20317
imp 20318 89
imp 20319 89
all 20320
imp 20321 89
imp 20322 89
all 20323
imp 20324 89
imp 20325 89
all 20326
imp 20327 89
imp 20328 89
all 20329
imp 20330 89
imp 9303 20331
imp 20332 89
imp 20311 20333
imp 20334 89
= 5719 1257
imp 20336 89
all 20337
imp 20338 89
= 5987 1220
imp 20340 89
all 20341
imp 20342 89
imp 9826 14193
imp 20042 20344
imp 18935 20345
imp 20343 20346
imp 4640 20347
= 4920 1249
imp 20349 89
all 20350
imp 20351 89
imp 19051 8635
imp 19093 8723
imp 20354 89
imp 20355 89
imp 7714 20356
imp 20357 89
imp 20358 89
imp 19059 20359
imp 20360 89
imp 20361 89
all 20362
imp 20363 89
imp 20364 89
all 20365
imp 20366 89
imp 20367 89
all 20368
imp 20369 89
imp 20370 89
all 20371
imp 20372 89
imp 19057 20373
imp 20374 89
imp 20353 20375
imp 20376 89
= 14201 7879
imp 20378 89
all 20379
imp 20380 89
imp 20381 89
all 20382
imp 20383 89
imp 16928 20384
imp 20139 20385
imp 20377 20386
imp 20352 20387
imp 7654 20388
all 20389
= 3895 1212
imp 20391 89
all 20392
imp 20393 89
imp 19233 1588
imp 19275 1684
imp 20396 89
imp 20397 89
imp 7960 20398
imp 20399 89
imp 20400 89
imp 19241 20401
imp 20402 89
imp 20403 89
all 20404
imp 20405 89
imp 20406 89
all 20407
imp 20408 89
imp 20409 89
all 20410
imp 20411 89
imp 20412 89
all 20413
imp 20414 89
imp 19239 20415
imp 20416 89
imp 20395 20417
imp 20418 89
imp 17069 8132
imp 20228 20420
imp 20419 20421
imp 20394 20422
imp 7900 20423
all 20424
all 20425
+ 4450 142
= 8380 20427
imp 20428 89
all 20429
imp 20430 89
imp 20431 1588
+ 20427 1
= 20433 4414
imp 20434 89
all 20435
imp 20436 89
+ 8681 549
+ 20438 127
= 20439 4662
+ 15279 1257
= 184 20441
imp 20442 89
all 20443
imp 20444 89
imp 20445 795
all 20446
all 20447
+ 14823 829
s 20449
* 20450 5
s 20451
= 592 20452
imp 20453 89
all 20454
imp 20455 89
* 1 20452
+ 20457 142
= 17 20458
imp 20459 89
all 20460
imp 20461 89
imp 20462 89
imp 20456 20463
imp 20464 89
imp 20465 89
imp 20448 20466
imp 20467 89
imp 20468 89
imp 770 20469
imp 20470 89
imp 20471 89
all 20472
imp 20473 89
imp 20474 89
all 20475
imp 20476 89
imp 20477 1684
imp 20478 89
imp 20479 89
imp 8434 20480
imp 20481 89
imp 20482 89
imp 20440 20483
imp 20484 89
imp 20485 89
all 20486
imp 20487 89
imp 20488 89
all 20489
imp 20490 89
imp 20491 89
all 20492
imp 20493 89
imp 20494 89
all 20495
imp 20496 89
imp 20437 20497
imp 20498 89
imp 20432 20499
imp 20500 89
imp 8528 17205
imp 20501 20502
imp 8378 20503
imp 8374 20504
all 20505
all 20506
all 20507
spec 9107 720 5350
spec 20508 549 20509
spec 20426 127 20510
spec 20390 5 20511
spec 20348 142 20512
= 4920 2070
imp 20514 89
all 20515
imp 20516 89
= 9579 5
imp 20518 89
all 20519
imp 20520 89
= 3895 5
imp 20522 89
all 20523
imp 20524 89
imp 20521 20525
imp 17364 20526
= 3364 17
imp 20528 89
all 20529
imp 20530 89
imp 123 16492
imp 20531 20532
all 20533
spec 140 801 5350
spec 20534 2249 20535
spec 20527 771 20536
spec 117 801 5350
mp 20517 20537 20538
mp 9113 20539 5350
mp 4924 20513 20540
= 7031 1257
imp 20542 89
all 20543
imp 20544 89
= 5719 7030
imp 20546 89
all 20547
imp 20548 89
= 5987 2249
imp 20550 89
all 20551
imp 20552 89
= 8617 5
imp 20554 89
all 20555
imp 20556 89
imp 20557 12495
imp 20553 20558
= 4920 5
imp 20560 89
all 20561
imp 20562 89
imp 123 20563
imp 14039 20564
all 20565
spec 140 1197 5350
spec 20566 5431 20567
spec 20559 771 20568
spec 117 1197 5350
mp 20549 20569 20570
mp 20545 20571 5350
mp 20339 20541 20572
mp 18718 20573 5350
mp 19924 20574 5350
mp 20335 20575 5350
mp 18333 20310 20576
= 4925 19478
imp 20578 89
all 20579
imp 20580 89
imp 20581 1588
+ 19478 1
= 20583 4222
imp 20584 89
all 20585
imp 20586 89
+ 7587 1835
+ 20588 127
= 20589 4935
+ 9168 5012
= 184 20591
imp 20592 89
all 20593
imp 20594 89
imp 20595 795
all 20596
all 20597
s 7353
* 20599 5
s 20600
= 592 20601
imp 20602 89
all 20603
imp 20604 89
* 1 20601
+ 20606 142
= 17 20607
imp 20608 89
all 20609
imp 20610 89
imp 20611 89
imp 20605 20612
imp 20613 89
imp 20614 89
imp 20598 20615
imp 20616 89
imp 20617 89
imp 770 20618
imp 20619 89
imp 20620 89
all 20621
imp 20622 89
imp 20623 89
all 20624
imp 20625 89
imp 20626 1684
imp 20627 89
imp 20628 89
imp 4973 20629
imp 20630 89
imp 20631 89
imp 20590 20632
imp 20633 89
imp 20634 89
all 20635
imp 20636 89
imp 20637 89
all 20638
imp 20639 89
imp 20640 89
all 20641
imp 20642 89
imp 20643 89
all 20644
imp 20645 89
imp 20587 20646
imp 20647 89
imp 20582 20648
imp 20649 89
= 8617 1220
imp 20651 89
all 20652
imp 20653 89
= 4643 7351
imp 20655 89
all 20656
imp 20657 89
imp 20658 2800
= 19630 4641
imp 20660 89
all 20661
imp 20662 89
= 19635 4414
imp 4690 19842
imp 20665 89
imp 20666 89
imp 20664 20667
imp 20668 89
imp 20669 89
all 20670
imp 20671 89
imp 20672 89
all 20673
imp 20674 89
imp 20675 89
all 20676
imp 20677 89
imp 20678 89
all 20679
imp 20680 89
imp 20663 20681
imp 20682 89
imp 20659 20683
imp 20684 89
imp 20046 1332
imp 19993 1404
imp 20687 89
imp 20688 89
imp 3940 20689
imp 20690 89
imp 20691 89
imp 20052 20692
imp 20693 89
imp 20694 89
all 20695
imp 20696 89
imp 20697 89
all 20698
imp 20699 89
imp 20700 89
all 20701
imp 20702 89
imp 20703 89
all 20704
imp 20705 89
imp 20051 20706
imp 20707 89
imp 20686 20708
imp 20709 89
imp 9826 18357
imp 20710 20711
imp 20685 20712
imp 20654 20713
imp 4640 20714
= 9109 1249
imp 20716 89
all 20717
imp 20718 89
= 7659 4823
imp 20720 89
all 20721
imp 20722 89
imp 20723 1203
+ 4823 1
= 20725 4214
imp 20726 89
all 20727
imp 20728 89
+ 7578 1221
+ 20730 127
= 20731 7675
+ 14823 3382
= 184 20733
imp 20734 89
all 20735
imp 20736 89
imp 20737 795
all 20738
all 20739
s 20591
* 20741 5
s 20742
= 592 20743
imp 20744 89
all 20745
imp 20746 89
* 1 20743
+ 20748 142
= 17 20749
imp 20750 89
all 20751
imp 20752 89
imp 20753 89
imp 20747 20754
imp 20755 89
imp 20756 89
imp 20740 20757
imp 20758 89
imp 20759 89
imp 770 20760
imp 20761 89
imp 20762 89
all 20763
imp 20764 89
imp 20765 89
all 20766
imp 20767 89
imp 20768 1291
imp 20769 89
imp 20770 89
imp 7714 20771
imp 20772 89
imp 20773 89
imp 20732 20774
imp 20775 89
imp 20776 89
all 20777
imp 20778 89
imp 20779 89
all 20780
imp 20781 89
imp 20782 89
all 20783
imp 20784 89
imp 20785 89
all 20786
imp 20787 89
imp 20729 20788
imp 20789 89
imp 20724 20790
imp 20791 89
imp 17402 1332
imp 17429 1404
imp 20794 89
imp 20795 89
imp 3409 20796
imp 20797 89
imp 20798 89
imp 17405 20799
imp 20800 89
imp 20801 89
all 20802
imp 20803 89
imp 20804 89
all 20805
imp 20806 89
imp 20807 89
all 20808
imp 20809 89
imp 20810 89
all 20811
imp 20812 89
imp 4924 20813
imp 20814 89
imp 20793 20815
imp 20816 89
imp 16928 18388
imp 20817 20818
imp 20792 20819
imp 20719 20820
imp 7654 20821
all 20822
= 9579 1212
imp 20824 89
all 20825
imp 20826 89
= 7906 20588
imp 20828 89
all 20829
imp 20830 89
imp 20831 1588
+ 20588 1
= 20833 4935
imp 20834 89
all 20835
imp 20836 89
+ 7353 127
= 20838 4945
+ 15053 7827
= 184 20840
imp 20841 89
all 20842
imp 20843 89
imp 20844 795
all 20845
all 20846
s 19637
* 20848 5
s 20849
= 592 20850
imp 20851 89
all 20852
imp 20853 89
* 1 20850
+ 20855 142
= 17 20856
imp 20857 89
all 20858
imp 20859 89
imp 20860 89
imp 20854 20861
imp 20862 89
imp 20863 89
imp 20847 20864
imp 20865 89
imp 20866 89
imp 770 20867
imp 20868 89
imp 20869 89
all 20870
imp 20871 89
imp 20872 89
all 20873
imp 20874 89
imp 20875 1684
imp 20876 89
imp 20877 89
imp 7960 20878
imp 20879 89
imp 20880 89
imp 20839 20881
imp 20882 89
imp 20883 89
all 20884
imp 20885 89
imp 20886 89
all 20887
imp 20888 89
imp 20889 89
all 20890
imp 20891 89
imp 20892 89
all 20893
imp 20894 89
imp 20837 20895
imp 20896 89
imp 20832 20897
imp 20898 89
imp 17563 1332
imp 17590 1404
imp 20901 89
imp 20902 89
imp 7854 20903
imp 20904 89
imp 20905 89
imp 17566 20906
imp 20907 89
imp 20908 89
all 20909
imp 20910 89
imp 20911 89
all 20912
imp 20913 89
imp 20914 89
all 20915
imp 20916 89
imp 20917 89
all 20918
imp 20919 89
imp 4640 20920
imp 20921 89
imp 20900 20922
imp 20923 89
imp 20924 20420
imp 20899 20925
imp 20827 20926
imp 7900 20927
all 20928
all 20929
spec 20508 1197 20509
spec 20930 17 20931
spec 20823 1 20932
spec 20715 142 20933
mp 4924 20934 20540
mp 20545 20935 5350
mp 20650 20936 5350
mp 18302 20937 5350
mp 20335 20938 5350
mp 18323 20577 20939
mp 18314 5350 20940
intro 20941
gen 20942
mp 18304 18305 20943
intro 20944
dne 20945
mp 18243 5350 20946
intro 20947
gen 20948
mp 18234 18235 20949
intro 20950
dne 20951
mp 18232 5350 20952
intro 20953
gen 20954
mp 18224 18225 20955
intro 20956
dne 20957
mp 7451 5350 20958
intro 20959
gen 20960
mp 18161 18162 20961
intro 20962
dne 20963
intro 20964
intro 20965
intro 20966
intro 20967
intro 20968
intro 20969
gen 20970
gen 20971
gen 20972
gen 20973
gen 20974
gen 20975
gen 20976
gen 20977
mp 4919 18125 20978
intro 20979
= 5432 542
imp 20981 89
all 20982
imp 20983 89
imp 20984 1332
= 1205 1197
imp 20986 89
all 20987
imp 20988 89
= 1210 1347
imp 5477 5892
imp 20991 89
imp 20992 89
imp 20990 20993
imp 20994 89
imp 20995 89
all 20996
imp 20997 89
imp 20998 89
all 20999
imp 21000 89
imp 21001 89
all 21002
imp 21003 89
imp 21004 89
all 21005
imp 21006 89
imp 20989 21007
imp 21008 89
imp 20985 21009
imp 21010 89
imp 250 1588
= 7461 0
imp 1827 7499
imp 21014 89
imp 21015 89
imp 21013 21016
imp 21017 89
imp 21018 89
all 21019
imp 21020 89
imp 21021 89
all 21022
imp 21023 89
imp 21024 89
all 21025
imp 21026 89
imp 21027 89
all 21028
imp 21029 89
imp 1475 21030
imp 21031 89
imp 21012 21032
imp 21033 89
+ 5355 0
s 21035
+ 21036 1
+ 5525 6
= 21037 21038
imp 21039 89
all 21040
imp 21041 89
imp 21042 2800
+ 21038 1
= 21044 21035
imp 21045 89
all 21046
imp 21047 89
+ 5537 591
+ 21049 127
+ 5368 0
= 21050 21051
+ 5372 0
= 184 21053
imp 21054 89
all 21055
imp 21056 89
imp 21057 795
all 21058
all 21059
s 4011
* 21061 5
s 21062
= 799 21063
imp 21064 89
all 21065
imp 21066 89
* 1 21063
+ 21068 394
= 17 21069
imp 21070 89
all 21071
imp 21072 89
imp 21073 89
imp 21067 21074
imp 21075 89
imp 21076 89
imp 21060 21077
imp 21078 89
imp 21079 89
imp 770 21080
imp 21081 89
imp 21082 89
all 21083
imp 21084 89
imp 21085 89
all 21086
imp 21087 89
+ 5581 801
= 184 21089
imp 21090 89
all 21091
imp 21092 89
imp 21093 795
all 21094
all 21095
+ 5590 1197
s 21097
* 21098 5
s 21099
= 592 21100
imp 21101 89
all 21102
imp 21103 89
* 1 21100
+ 21105 142
= 17 21106
imp 21107 89
all 21108
imp 21109 89
imp 21110 89
imp 21104 21111
imp 21112 89
imp 21113 89
imp 21096 21114
imp 21115 89
imp 21116 89
imp 770 21117
imp 21118 89
imp 21119 89
all 21120
imp 21121 89
imp 21122 89
all 21123
imp 21124 89
imp 21125 5625
imp 21126 89
imp 21127 89
imp 21088 21128
imp 21129 89
imp 21130 89
imp 21052 21131
imp 21132 89
imp 21133 89
all 21134
imp 21135 89
imp 21136 89
all 21137
imp 21138 89
imp 21139 89
all 21140
imp 21141 89
imp 21142 89
all 21143
imp 21144 89
imp 21048 21145
imp 21146 89
imp 21043 21147
imp 21148 89
= 7642 720
imp 21150 89
all 21151
imp 21152 89
= 1569 1249
imp 21154 89
all 21155
imp 21156 89
+ 4213 542
s 21158
+ 21159 1
= 21160 7661
imp 21161 89
all 21162
imp 21163 89
imp 21164 1588
= 7667 21158
imp 21166 89
all 21167
imp 21168 89
+ 7541 800
= 7674 21170
+ 7678 1249
= 184 21172
imp 21173 89
all 21174
imp 21175 89
imp 21176 795
all 21177
all 21178
s 13079
* 21180 5
s 21181
= 799 21182
imp 21183 89
all 21184
imp 21185 89
* 1 21182
+ 21187 394
= 17 21188
imp 21189 89
all 21190
imp 21191 89
imp 21192 89
imp 21186 21193
imp 21194 89
imp 21195 89
imp 21179 21196
imp 21197 89
imp 21198 89
imp 770 21199
imp 21200 89
imp 21201 89
all 21202
imp 21203 89
imp 21204 89
all 21205
imp 21206 89
imp 21207 7756
imp 21208 89
imp 21209 89
imp 21171 21210
imp 21211 89
imp 21212 89
all 21213
imp 21214 89
imp 21215 89
all 21216
imp 21217 89
imp 21218 89
all 21219
imp 21220 89
imp 21221 89
all 21222
imp 21223 89
imp 21169 21224
imp 21225 89
imp 21165 21226
imp 21227 89
imp 1791 7887
imp 21228 21229
imp 7658 21230
imp 21157 21231
all 21232
all 21233
all 21234
all 21235
all 21236
all 21237
= 755 720
imp 21239 89
all 21240
imp 21241 89
= 59 800
imp 21243 89
all 21244
imp 21245 89
= 1 720
imp 2968 21247
imp 21246 21248
all 21249
imp 21250 89
imp 21242 21251
imp 21252 89
= 1569 1212
imp 21254 89
all 21255
imp 21256 89
+ 3789 542
s 21258
+ 21259 1
= 21260 7908
imp 21261 89
all 21262
imp 21263 89
imp 21264 1588
= 7914 21258
imp 21266 89
all 21267
imp 21268 89
+ 3802 800
= 7921 21270
= 184 10303
imp 21272 89
all 21273
imp 21274 89
imp 21275 795
all 21276
all 21277
+ 3260 1257
s 21279
* 21280 5
s 21281
= 799 21282
imp 21283 89
all 21284
imp 21285 89
* 1 21282
+ 21287 394
= 17 21288
imp 21289 89
all 21290
imp 21291 89
imp 21292 89
imp 21286 21293
imp 21294 89
imp 21295 89
imp 21278 21296
imp 21297 89
imp 21298 89
imp 770 21299
imp 21300 89
imp 21301 89
all 21302
imp 21303 89
imp 21304 89
all 21305
imp 21306 89
imp 21307 8002
imp 21308 89
imp 21309 89
imp 21271 21310
imp 21311 89
imp 21312 89
all 21313
imp 21314 89
imp 21315 89
all 21316
imp 21317 89
imp 21318 89
all 21319
imp 21320 89
imp 21321 89
all 21322
imp 21323 89
imp 21269 21324
imp 21325 89
imp 21265 21326
imp 21327 89
imp 1791 8133
imp 21328 21329
imp 7904 21330
imp 21257 21331
all 21332
all 21333
all 21334
all 21335
all 21336
all 21337
= 8147 800
imp 21339 89
all 21340
imp 21341 89
s 4008
+ 21343 1
+ 5731 183
= 21344 21345
imp 21346 89
all 21347
imp 21348 89
imp 21349 1203
+ 21345 1
= 21351 4008
imp 21352 89
all 21353
imp 21354 89
+ 5743 593
+ 21356 127
= 21357 4020
+ 6971 0
= 184 21359
imp 21360 89
all 21361
imp 21362 89
imp 21363 795
all 21364
all 21365
s 3483
* 21367 5
s 21368
= 799 21369
imp 21370 89
all 21371
imp 21372 89
* 1 21369
+ 21374 394
= 17 21375
imp 21376 89
all 21377
imp 21378 89
imp 21379 89
imp 21373 21380
imp 21381 89
imp 21382 89
imp 21366 21383
imp 21384 89
imp 21385 89
imp 770 21386
imp 21387 89
imp 21388 89
all 21389
imp 21390 89
imp 21391 89
all 21392
imp 21393 89
+ 5785 1347
= 184 21395
imp 21396 89
all 21397
imp 21398 89
imp 21399 795
all 21400
all 21401
+ 1640 837
s 21403
* 21404 5
s 21405
= 592 21406
imp 21407 89
all 21408
imp 21409 89
* 1 21406
+ 21411 142
= 17 21412
imp 21413 89
all 21414
imp 21415 89
imp 21416 89
imp 21410 21417
imp 21418 89
imp 21419 89
imp 21402 21420
imp 21421 89
imp 21422 89
imp 770 21423
imp 21424 89
imp 21425 89
all 21426
imp 21427 89
imp 21428 89
all 21429
imp 21430 89
imp 21431 1291
imp 21432 89
imp 21433 89
imp 21394 21434
imp 21435 89
imp 21436 89
imp 21358 21437
imp 21438 89
imp 21439 89
all 21440
imp 21441 89
imp 21442 89
all 21443
imp 21444 89
imp 21445 89
all 21446
imp 21447 89
imp 21448 89
all 21449
imp 21450 89
imp 21355 21451
imp 21452 89
imp 21350 21453
imp 21454 89
= 246 183
imp 21456 89
all 21457
imp 21458 89
imp 21459 2800
= 8274 0
imp 1827 8312
imp 21462 89
imp 21463 89
imp 21461 21464
imp 21465 89
imp 21466 89
all 21467
imp 21468 89
imp 21469 89
all 21470
imp 21471 89
imp 21472 89
all 21473
imp 21474 89
imp 21475 89
all 21476
imp 21477 89
imp 953 21478
imp 21479 89
imp 21460 21480
imp 21481 89
= 7031 549
imp 21483 89
all 21484
imp 21485 89
imp 21486 206
= 5915 837
imp 21488 89
all 21489
imp 21490 89
= 5920 1835
imp 7076 5948
imp 21493 89
imp 21494 89
imp 21492 21495
imp 21496 89
imp 21497 89
all 21498
imp 21499 89
imp 21500 89
all 21501
imp 21502 89
imp 21503 89
all 21504
imp 21505 89
imp 21506 89
all 21507
imp 21508 89
imp 21491 21509
imp 21510 89
imp 21487 21511
imp 21512 89
+ 8356 5972
= 5971 21514
imp 21515 89
all 21516
imp 21517 89
imp 21518 89
all 21519
imp 21520 89
imp 21513 21521
imp 21482 21522
imp 21455 21523
imp 21342 21524
imp 6377 21525
imp 21338 21526
imp 11291 21527
= 1569 3251
imp 21529 89
all 21530
imp 21531 89
+ 3255 542
s 21533
+ 21534 1
= 21535 8382
imp 21536 89
all 21537
imp 21538 89
imp 21539 1588
= 8388 21533
imp 21541 89
all 21542
imp 21543 89
+ 3271 800
= 8395 21545
+ 8398 1249
= 184 21547
imp 21548 89
all 21549
imp 21550 89
imp 21551 795
all 21552
all 21553
+ 7678 1257
s 21555
* 21556 5
s 21557
= 799 21558
imp 21559 89
all 21560
imp 21561 89
* 1 21558
+ 21563 394
= 17 21564
imp 21565 89
all 21566
imp 21567 89
imp 21568 89
imp 21562 21569
imp 21570 89
imp 21571 89
imp 21554 21572
imp 21573 89
imp 21574 89
imp 770 21575
imp 21576 89
imp 21577 89
all 21578
imp 21579 89
imp 21580 89
all 21581
imp 21582 89
imp 21583 8476
imp 21584 89
imp 21585 89
imp 21546 21586
imp 21587 89
imp 21588 89
all 21589
imp 21590 89
imp 21591 89
all 21592
imp 21593 89
imp 21594 89
all 21595
imp 21596 89
imp 21597 89
all 21598
imp 21599 89
imp 21544 21600
imp 21601 89
imp 21540 21602
imp 21603 89
imp 1791 8607
imp 21604 21605
imp 8378 21606
imp 21532 21607
all 21608
all 21609
all 21610
all 21611
all 21612
all 21613
= 8623 829
imp 21615 89
all 21616
imp 21617 89
s 3479
+ 21619 1
+ 1595 313
= 21620 21621
imp 21622 89
all 21623
imp 21624 89
imp 21625 8635
+ 21621 1
= 21627 3479
imp 21628 89
all 21629
imp 21630 89
+ 1649 872
+ 21632 127
= 21633 3492
* 3270 3913
+ 21635 0
= 184 21636
imp 21637 89
all 21638
imp 21639 89
imp 21640 795
all 21641
all 21642
s 21053
* 21644 5
s 21645
= 799 21646
imp 21647 89
all 21648
imp 21649 89
* 1 21646
+ 21651 394
= 17 21652
imp 21653 89
all 21654
imp 21655 89
imp 21656 89
imp 21650 21657
imp 21658 89
imp 21659 89
imp 21643 21660
imp 21661 89
imp 21662 89
imp 770 21663
imp 21664 89
imp 21665 89
all 21666
imp 21667 89
imp 21668 89
all 21669
imp 21670 89
+ 6047 1835
= 184 21672
imp 21673 89
all 21674
imp 21675 89
imp 21676 795
all 21677
all 21678
s 21089
* 21680 5
s 21681
= 592 21682
imp 21683 89
all 21684
imp 21685 89
* 1 21682
+ 21687 142
= 17 21688
imp 21689 89
all 21690
imp 21691 89
imp 21692 89
imp 21686 21693
imp 21694 89
imp 21695 89
imp 21679 21696
imp 21697 89
imp 21698 89
imp 770 21699
imp 21700 89
imp 21701 89
all 21702
imp 21703 89
imp 21704 89
all 21705
imp 21706 89
imp 21707 8723
imp 21708 89
imp 21709 89
imp 21671 21710
imp 21711 89
imp 21712 89
imp 21634 21713
imp 21714 89
imp 21715 89
all 21716
imp 21717 89
imp 21718 89
all 21719
imp 21720 89
imp 21721 89
all 21722
imp 21723 89
imp 21724 89
all 21725
imp 21726 89
imp 21631 21727
imp 21728 89
imp 21626 21729
imp 21730 89
= 246 313
imp 21732 89
all 21733
imp 21734 89
imp 21735 1332
= 695 0
imp 21737 89
all 21738
imp 21739 89
= 2240 0
imp 1827 8795
imp 21742 89
imp 21743 89
imp 21741 21744
imp 21745 89
imp 21746 89
all 21747
imp 21748 89
imp 21749 89
all 21750
imp 21751 89
imp 21752 89
all 21753
imp 21754 89
imp 21755 89
all 21756
imp 21757 89
imp 21740 21758
imp 21759 89
imp 21736 21760
imp 21761 89
= 8617 720
imp 21763 89
all 21764
imp 21765 89
imp 21766 206
= 6181 801
imp 21768 89
all 21769
imp 21770 89
= 6186 1258
imp 8792 6214
imp 21773 89
imp 21774 89
imp 21772 21775
imp 21776 89
imp 21777 89
all 21778
imp 21779 89
imp 21780 89
all 21781
imp 21782 89
imp 21783 89
all 21784
imp 21785 89
imp 21786 89
all 21787
imp 21788 89
imp 21771 21789
imp 21790 89
imp 21767 21791
imp 21792 89
= 3703 3715
imp 21794 89
all 21795
imp 21796 89
imp 21797 89
all 21798
imp 21799 89
imp 21793 21800
imp 21762 21801
imp 21731 21802
imp 21618 21803
imp 11310 21804
imp 21614 21805
imp 11306 21806
all 21807
= 1569 3801
imp 21809 89
all 21810
imp 21811 89
+ 7541 542
s 21813
+ 21814 1
= 21815 8874
imp 21816 89
all 21817
imp 21818 89
imp 21819 1588
= 8880 21813
imp 21821 89
all 21822
imp 21823 89
+ 3792 800
= 8887 21825
+ 8890 1249
= 184 21827
imp 21828 89
all 21829
imp 21830 89
imp 21831 795
all 21832
all 21833
+ 7924 1257
s 21835
* 21836 5
s 21837
= 799 21838
imp 21839 89
all 21840
imp 21841 89
* 1 21838
+ 21843 394
= 17 21844
imp 21845 89
all 21846
imp 21847 89
imp 21848 89
imp 21842 21849
imp 21850 89
imp 21851 89
imp 21834 21852
imp 21853 89
imp 21854 89
imp 770 21855
imp 21856 89
imp 21857 89
all 21858
imp 21859 89
imp 21860 89
all 21861
imp 21862 89
imp 21863 8968
imp 21864 89
imp 21865 89
imp 21826 21866
imp 21867 89
imp 21868 89
all 21869
imp 21870 89
imp 21871 89
all 21872
imp 21873 89
imp 21874 89
all 21875
imp 21876 89
imp 21877 89
all 21878
imp 21879 89
imp 21824 21880
imp 21881 89
imp 21820 21882
imp 21883 89
imp 1791 9099
imp 21884 21885
imp 8870 21886
imp 21812 21887
all 21888
all 21889
all 21890
all 21891
all 21892
all 21893
= 2301 771
imp 21895 89
all 21896
imp 21897 89
s 21051
+ 21899 1
= 21900 21049
imp 21901 89
all 21902
imp 21903 89
imp 21904 1588
+ 21049 1
= 21906 21051
imp 21907 89
all 21908
imp 21909 89
+ 21097 127
= 21911 4011
* 3269 3382
+ 21913 0
= 184 21914
imp 21915 89
all 21916
imp 21917 89
imp 21918 795
all 21919
all 21920
s 21359
* 21922 5
s 21923
= 799 21924
imp 21925 89
all 21926
imp 21927 89
* 1 21924
+ 21929 394
= 17 21930
imp 21931 89
all 21932
imp 21933 89
imp 21934 89
imp 21928 21935
imp 21936 89
imp 21937 89
imp 21921 21938
imp 21939 89
imp 21940 89
imp 770 21941
imp 21942 89
imp 21943 89
all 21944
imp 21945 89
imp 21946 89
all 21947
imp 21948 89
+ 6312 1258
= 184 21950
imp 21951 89
all 21952
imp 21953 89
imp 21954 795
all 21955
all 21956
s 21395
* 21958 5
s 21959
= 592 21960
imp 21961 89
all 21962
imp 21963 89
* 1 21960
+ 21965 142
= 17 21966
imp 21967 89
all 21968
imp 21969 89
imp 21970 89
imp 21964 21971
imp 21972 89
imp 21973 89
imp 21957 21974
imp 21975 89
imp 21976 89
imp 770 21977
imp 21978 89
imp 21979 89
all 21980
imp 21981 89
imp 21982 89
all 21983
imp 21984 89
imp 21985 1684
imp 21986 89
imp 21987 89
imp 21949 21988
imp 21989 89
imp 21990 89
imp 21912 21991
imp 21992 89
imp 21993 89
all 21994
imp 21995 89
imp 21996 89
all 21997
imp 21998 89
imp 21999 89
all 22000
imp 22001 89
imp 22002 89
all 22003
imp 22004 89
imp 21910 22005
imp 22006 89
imp 21905 22007
imp 22008 89
= 9109 800
imp 22010 89
all 22011
imp 22012 89
imp 22013 206
= 6379 1347
imp 22015 89
all 22016
imp 22017 89
= 6384 1221
imp 9273 6412
imp 22020 89
imp 22021 89
imp 22019 22022
imp 22023 89
imp 22024 89
all 22025
imp 22026 89
imp 22027 89
all 22028
imp 22029 89
imp 22030 89
all 22031
imp 22032 89
imp 22033 89
all 22034
imp 22035 89
imp 22018 22036
imp 22037 89
imp 22014 22038
imp 22039 89
imp 22040 6444
imp 3615 22041
imp 22009 22042
imp 21898 22043
imp 11479 22044
imp 21894 22045
imp 11475 22046
all 22047
all 22048
= 1569 3270
imp 22050 89
all 22051
imp 22052 89
+ 3802 542
s 22054
+ 22055 1
= 22056 9344
imp 22057 89
all 22058
imp 22059 89
imp 22060 1588
= 9350 22054
imp 22062 89
all 22063
imp 22064 89
+ 3260 800
= 9357 22066
+ 9360 1249
= 184 22068
imp 22069 89
all 22070
imp 22071 89
imp 22072 795
all 22073
all 22074
+ 8398 1257
s 22076
* 22077 5
s 22078
= 799 22079
imp 22080 89
all 22081
imp 22082 89
* 1 22079
+ 22084 394
= 17 22085
imp 22086 89
all 22087
imp 22088 89
imp 22089 89
imp 22083 22090
imp 22091 89
imp 22092 89
imp 22075 22093
imp 22094 89
imp 22095 89
imp 770 22096
imp 22097 89
imp 22098 89
all 22099
imp 22100 89
imp 22101 89
all 22102
imp 22103 89
imp 22104 9438
imp 22105 89
imp 22106 89
imp 22067 22107
imp 22108 89
imp 22109 89
all 22110
imp 22111 89
imp 22112 89
all 22113
imp 22114 89
imp 22115 89
all 22116
imp 22117 89
imp 22118 89
all 22119
imp 22120 89
imp 22065 22121
imp 22122 89
imp 22061 22123
imp 22124 89
imp 1791 9569
imp 22125 22126
imp 9341 22127
imp 22053 22128
all 22129
all 22130
all 22131
all 22132
all 22133
all 22134
+ 4021 1
+ 5743 591
= 22136 22137
imp 22138 89
all 22139
imp 22140 89
imp 22141 1588
+ 22137 1
= 22143 4020
imp 22144 89
all 22145
imp 22146 89
+ 1640 1197
+ 22148 127
= 22149 3483
* 3259 7827
+ 22151 0
= 184 22152
imp 22153 89
all 22154
imp 22155 89
imp 22156 795
all 22157
all 22158
s 21636
* 22160 5
s 22161
= 799 22162
imp 22163 89
all 22164
imp 22165 89
* 1 22162
+ 22167 394
= 17 22168
imp 22169 89
all 22170
imp 22171 89
imp 22172 89
imp 22166 22173
imp 22174 89
imp 22175 89
imp 22159 22176
imp 22177 89
imp 22178 89
imp 770 22179
imp 22180 89
imp 22181 89
all 22182
imp 22183 89
imp 22184 89
all 22185
imp 22186 89
* 3259 3270
+ 22188 1258
= 184 22189
imp 22190 89
all 22191
imp 22192 89
imp 22193 795
all 22194
all 22195
+ 6047 1347
s 22197
* 22198 5
s 22199
= 592 22200
imp 22201 89
all 22202
imp 22203 89
* 1 22200
+ 22205 142
= 17 22206
imp 22207 89
all 22208
imp 22209 89
imp 22210 89
imp 22204 22211
imp 22212 89
imp 22213 89
imp 22196 22214
imp 22215 89
imp 22216 89
imp 770 22217
imp 22218 89
imp 22219 89
all 22220
imp 22221 89
imp 22222 89
all 22223
imp 22224 89
imp 22225 1684
imp 22226 89
imp 22227 89
imp 22187 22228
imp 22229 89
imp 22230 89
imp 22150 22231
imp 22232 89
imp 22233 89
all 22234
imp 22235 89
imp 22236 89
all 22237
imp 22238 89
imp 22239 89
all 22240
imp 22241 89
imp 22242 89
all 22243
imp 22244 89
imp 22147 22245
imp 22246 89
imp 22142 22247
imp 22248 89
= 9579 829
imp 22250 89
all 22251
imp 22252 89
imp 22253 206
= 9772 1835
imp 22255 89
all 22256
imp 22257 89
= 9777 3481
imp 9745 9805
imp 22260 89
imp 22261 89
imp 22259 22262
imp 22263 89
imp 22264 89
all 22265
imp 22266 89
imp 22267 89
all 22268
imp 22269 89
imp 22270 89
all 22271
imp 22272 89
imp 22273 89
all 22274
imp 22275 89
imp 22258 22276
imp 22277 89
imp 22254 22278
imp 22279 89
imp 22280 3972
imp 3615 22281
imp 22249 22282
imp 9117 22283
imp 11645 22284
imp 22135 22285
imp 11641 22286
all 22287
all 22288
all 22289
= 1569 3269
imp 22291 89
all 22292
imp 22293 89
+ 3271 542
s 22295
+ 22296 1
= 22297 9846
imp 22298 89
all 22299
imp 22300 89
imp 22301 1588
= 9852 22295
imp 22303 89
all 22304
imp 22305 89
+ 7678 800
= 9859 22307
+ 9862 1249
= 184 22309
imp 22310 89
all 22311
imp 22312 89
imp 22313 795
all 22314
all 22315
+ 8890 1257
s 22317
* 22318 5
s 22319
= 799 22320
imp 22321 89
all 22322
imp 22323 89
* 1 22320
+ 22325 394
= 17 22326
imp 22327 89
all 22328
imp 22329 89
imp 22330 89
imp 22324 22331
imp 22332 89
imp 22333 89
imp 22316 22334
imp 22335 89
imp 22336 89
imp 770 22337
imp 22338 89
imp 22339 89
all 22340
imp 22341 89
imp 22342 89
all 22343
imp 22344 89
imp 22345 9940
imp 22346 89
imp 22347 89
imp 22308 22348
imp 22349 89
imp 22350 89
all 22351
imp 22352 89
imp 22353 89
all 22354
imp 22355 89
imp 22356 89
all 22357
imp 22358 89
imp 22359 89
all 22360
imp 22361 89
imp 22306 22362
imp 22363 89
imp 22302 22364
imp 22365 89
imp 1791 10071
imp 22366 22367
imp 9843 22368
imp 22294 22369
all 22370
all 22371
all 22372
all 22373
all 22374
all 22375
+ 3493 1
+ 3239 591
= 22377 22378
imp 22379 89
all 22380
imp 22381 89
imp 22382 1588
+ 22378 1
= 22384 3492
imp 22385 89
all 22386
imp 22387 89
+ 3252 1197
+ 22389 127
= 22390 21053
* 3258 8073
+ 22392 0
= 184 22393
imp 22394 89
all 22395
imp 22396 89
imp 22397 795
all 22398
all 22399
s 21914
* 22401 5
s 22402
= 799 22403
imp 22404 89
all 22405
imp 22406 89
* 1 22403
+ 22408 394
= 17 22409
imp 22410 89
all 22411
imp 22412 89
imp 22413 89
imp 22407 22414
imp 22415 89
imp 22416 89
imp 22400 22417
imp 22418 89
imp 22419 89
imp 770 22420
imp 22421 89
imp 22422 89
all 22423
imp 22424 89
imp 22425 89
all 22426
imp 22427 89
+ 3301 1258
= 184 22429
imp 22430 89
all 22431
imp 22432 89
imp 22433 795
all 22434
all 22435
+ 3310 1347
s 22437
* 22438 5
s 22439
= 592 22440
imp 22441 89
all 22442
imp 22443 89
* 1 22440
+ 22445 142
= 17 22446
imp 22447 89
all 22448
imp 22449 89
imp 22450 89
imp 22444 22451
imp 22452 89
imp 22453 89
imp 22436 22454
imp 22455 89
imp 22456 89
imp 770 22457
imp 22458 89
imp 22459 89
all 22460
imp 22461 89
imp 22462 89
all 22463
imp 22464 89
imp 22465 1684
imp 22466 89
imp 22467 89
imp 22428 22468
imp 22469 89
imp 22470 89
imp 22391 22471
imp 22472 89
imp 22473 89
all 22474
imp 22475 89
imp 22476 89
all 22477
imp 22478 89
imp 22479 89
all 22480
imp 22481 89
imp 22482 89
all 22483
imp 22484 89
imp 22388 22485
imp 22486 89
imp 22383 22487
imp 22488 89
= 10081 394
imp 22490 89
all 22491
imp 22492 89
imp 22493 206
= 1797 1258
imp 22495 89
all 22496
imp 22497 89
= 1802 5371
imp 10246 1865
imp 22500 89
imp 22501 89
imp 22499 22502
imp 22503 89
imp 22504 89
all 22505
imp 22506 89
imp 22507 89
all 22508
imp 22509 89
imp 22510 89
all 22511
imp 22512 89
imp 22513 89
all 22514
imp 22515 89
imp 22498 22516
imp 22517 89
imp 22494 22518
imp 22519 89
imp 22520 3441
imp 3615 22521
imp 22489 22522
imp 9587 22523
imp 11804 22524
imp 22376 22525
imp 11800 22526
all 22527
all 22528
all 22529
all 22530
= 1569 3259
imp 22532 89
all 22533
imp 22534 89
* 3259 1257
+ 22536 542
s 22537
+ 22538 1
= 22539 10289
imp 22540 89
all 22541
imp 22542 89
imp 22543 1588
= 10295 22537
imp 22545 89
all 22546
imp 22547 89
* 7923 1212
+ 22549 800
= 10302 22550
* 10305 3259
+ 22552 1249
= 184 22553
imp 22554 89
all 22555
imp 22556 89
imp 22557 795
all 22558
all 22559
* 9359 3270
+ 22561 1257
s 22562
* 22563 5
s 22564
= 799 22565
imp 22566 89
all 22567
imp 22568 89
* 1 22565
+ 22570 394
= 17 22571
imp 22572 89
all 22573
imp 22574 89
imp 22575 89
imp 22569 22576
imp 22577 89
imp 22578 89
imp 22560 22579
imp 22580 89
imp 22581 89
imp 770 22582
imp 22583 89
imp 22584 89
all 22585
imp 22586 89
imp 22587 89
all 22588
imp 22589 89
imp 22590 10385
imp 22591 89
imp 22592 89
imp 22551 22593
imp 22594 89
imp 22595 89
all 22596
imp 22597 89
imp 22598 89
all 22599
imp 22600 89
imp 22601 89
all 22602
imp 22603 89
imp 22604 89
all 22605
imp 22606 89
imp 22548 22607
imp 22608 89
imp 22544 22609
imp 22610 89
imp 3430 10484
imp 1791 22612
imp 22611 22613
imp 10284 22614
imp 22535 22615
all 22616
all 22617
all 22618
all 22619
all 22620
all 22621
s 11493
+ 22623 1
= 22624 10091
imp 22625 89
all 22626
imp 22627 89
imp 22628 1588
= 10097 11493
imp 22630 89
all 22631
imp 22632 89
= 10103 11215
* 7677 3481
+ 22635 0
= 184 22636
imp 22637 89
all 22638
imp 22639 89
imp 22640 795
all 22641
all 22642
s 11659
* 22644 5
s 22645
= 799 22646
imp 22647 89
all 22648
imp 22649 89
* 1 22646
+ 22651 394
= 17 22652
imp 22653 89
all 22654
imp 22655 89
imp 22656 89
imp 22650 22657
imp 22658 89
imp 22659 89
imp 22643 22660
imp 22661 89
imp 22662 89
imp 770 22663
imp 22664 89
imp 22665 89
all 22666
imp 22667 89
imp 22668 89
all 22669
imp 22670 89
imp 22671 10180
imp 22672 89
imp 22673 89
imp 22634 22674
imp 22675 89
imp 22676 89
all 22677
imp 22678 89
imp 22679 89
all 22680
imp 22681 89
imp 22682 89
all 22683
imp 22684 89
imp 22685 89
all 22686
imp 22687 89
imp 22633 22688
imp 22689 89
imp 22629 22690
imp 22691 89
imp 3683 7886
imp 3615 22693
imp 22692 22694
imp 10089 22695
imp 12059 22696
imp 22622 22697
imp 11966 22698
all 22699
all 22700
all 22701
all 22702
all 22703
spec 3696 549 5350
spec 22704 542 22705
spec 22531 394 22706
spec 22290 1 22707
spec 22049 127 22708
spec 21808 17 22709
spec 21528 5 22710
mp 21253 22711 5350
mp 21238 22712 5350
mp 6179 22713 5350
= 7 800
imp 22715 89
all 22716
imp 22717 89
subst 22718 142 208 5350 5350
mp 21153 22714 22719
= 21344 5
imp 22721 89
all 22722
imp 22723 89
imp 22724 1203
= 8 4008
imp 22726 89
all 22727
imp 22728 89
= 1912 4020
imp 21394 10948
imp 22731 89
imp 22732 89
imp 22730 22733
imp 22734 89
imp 22735 89
all 22736
imp 22737 89
imp 22738 89
all 22739
imp 22740 89
imp 22741 89
all 22742
imp 22743 89
imp 22744 89
all 22745
imp 22746 89
imp 22729 22747
imp 22748 89
imp 22725 22749
imp 22750 89
+ 1582 208
+ 5525 1
= 5526 22753
refl 1583
law 22755
subst 22754 142 208 5350 22756
= 7 5732
imp 22758 89
all 22759
imp 22760 89
imp 22761 1203
= 5738 5
imp 22763 89
all 22764
imp 22765 89
= 5745 142
imp 1513 5824
imp 22768 89
imp 22769 89
imp 22767 22770
imp 22771 89
imp 22772 89
all 22773
imp 22774 89
imp 22775 89
all 22776
imp 22777 89
imp 22778 89
all 22779
imp 22780 89
imp 22781 89
all 22782
imp 22783 89
imp 22766 22784
imp 22785 89
imp 22762 22786
imp 22787 89
refl 3462
law 22789
subst 22788 3462 3462 22790 5350
subst 22751 1583 22752 22757 22791
mp 21149 22720 22792
imp 259 2800
= 1912 0
imp 1827 11054
imp 22796 89
imp 22797 89
imp 22795 22798
imp 22799 89
imp 22800 89
all 22801
imp 22802 89
imp 22803 89
all 22804
imp 22805 89
imp 22806 89
all 22807
imp 22808 89
imp 22809 89
all 22810
imp 22811 89
imp 2546 22812
imp 22813 89
imp 22794 22814
imp 22815 89
refl 0
law 22817
subst 11109 0 0 22818 5350
subst 22816 142 208 5350 22819
mp 21034 22793 22820
mp 21011 22821 5350
mp 13647 5350 22822
intro 22823
gen 22824
mp 7440 7442 22825
intro 22826
dne 22827
mp 1897 5350 22828
intro 22829
imp 7455 1332
imp 5477 11142
imp 22832 89
imp 22833 89
imp 7462 22834
imp 22835 89
imp 22836 89
all 22837
imp 22838 89
imp 22839 89
all 22840
imp 22841 89
imp 22842 89
all 22843
imp 22844 89
imp 22845 89
all 22846
imp 22847 89
imp 7460 22848
imp 22849 89
imp 22831 22850
imp 22851 89
imp 4115 1588
imp 1827 11176
imp 22854 89
imp 22855 89
imp 4121 22856
imp 22857 89
imp 22858 89
all 22859
imp 22860 89
imp 22861 89
all 22862
imp 22863 89
imp 22864 89
all 22865
imp 22866 89
imp 22867 89
all 22868
imp 22869 89
imp 4120 22870
imp 22871 89
imp 22853 22872
imp 22873 89
* 720 6
+ 22875 0
= 21037 22876
imp 22877 89
all 22878
imp 22879 89
imp 22880 2800
+ 22876 1
= 22882 21035
imp 22883 89
all 22884
imp 22885 89
* 771 591
+ 22887 0
+ 22888 127
= 22889 21051
* 3251 801
+ 22891 0
= 184 22892
imp 22893 89
all 22894
imp 22895 89
imp 22896 795
all 22897
all 22898
* 1249 1197
+ 22900 0
s 22901
* 22902 5
s 22903
= 592 22904
imp 22905 89
all 22906
imp 22907 89
* 1 22904
+ 22909 142
= 17 22910
imp 22911 89
all 22912
imp 22913 89
imp 22914 89
imp 22908 22915
imp 22916 89
imp 22917 89
imp 22899 22918
imp 22919 89
imp 22920 89
imp 770 22921
imp 22922 89
imp 22923 89
all 22924
imp 22925 89
imp 22926 89
all 22927
imp 22928 89
imp 22929 5625
imp 22930 89
imp 22931 89
imp 21088 22932
imp 22933 89
imp 22934 89
imp 22890 22935
imp 22936 89
imp 22937 89
all 22938
imp 22939 89
imp 22940 89
all 22941
imp 22942 89
imp 22943 89
all 22944
imp 22945 89
imp 22946 89
all 22947
imp 22948 89
imp 22886 22949
imp 22950 89
imp 22881 22951
imp 22952 89
* 800 183
+ 22954 0
= 21344 22955
imp 22956 89
all 22957
imp 22958 89
imp 22959 1203
+ 22955 1
= 22961 4008
imp 22962 89
all 22963
imp 22964 89
* 1257 593
+ 22966 0
+ 22967 127
= 22968 4020
* 3801 1347
+ 22970 0
= 184 22971
imp 22972 89
all 22973
imp 22974 89
imp 22975 795
all 22976
all 22977
* 1212 837
+ 22979 0
s 22980
* 22981 5
s 22982
= 592 22983
imp 22984 89
all 22985
imp 22986 89
* 1 22983
+ 22988 142
= 17 22989
imp 22990 89
all 22991
imp 22992 89
imp 22993 89
imp 22987 22994
imp 22995 89
imp 22996 89
imp 22978 22997
imp 22998 89
imp 22999 89
imp 770 23000
imp 23001 89
imp 23002 89
all 23003
imp 23004 89
imp 23005 89
all 23006
imp 23007 89
imp 23008 1291
imp 23009 89
imp 23010 89
imp 21394 23011
imp 23012 89
imp 23013 89
imp 22969 23014
imp 23015 89
imp 23016 89
all 23017
imp 23018 89
imp 23019 89
all 23020
imp 23021 89
imp 23022 89
all 23023
imp 23024 89
imp 23025 89
all 23026
imp 23027 89
imp 22965 23028
imp 23029 89
imp 22960 23030
imp 23031 89
imp 4115 2800
imp 1827 11402
imp 23034 89
imp 23035 89
imp 4121 23036
imp 23037 89
imp 23038 89
all 23039
imp 23040 89
imp 23041 89
all 23042
imp 23043 89
imp 23044 89
all 23045
imp 23046 89
imp 23047 89
all 23048
imp 23049 89
imp 4120 23050
imp 23051 89
imp 23033 23052
imp 23053 89
imp 8268 206
imp 7076 11432
imp 23056 89
imp 23057 89
imp 8275 23058
imp 23059 89
imp 23060 89
all 23061
imp 23062 89
imp 23063 89
all 23064
imp 23065 89
imp 23066 89
all 23067
imp 23068 89
imp 23069 89
all 23070
imp 23071 89
imp 8273 23072
imp 23073 89
imp 23055 23074
imp 23075 89
imp 23076 21521
imp 23054 23077
imp 23032 23078
imp 6377 23079
imp 6377 23080
imp 21338 23081
imp 11291 23082
* 829 313
+ 23084 0
= 21620 23085
imp 23086 89
all 23087
imp 23088 89
imp 23089 8635
+ 23085 1
= 23091 3479
imp 23092 89
all 23093
imp 23094 89
* 1220 872
+ 23096 0
+ 23097 127
= 23098 3492
* 3270 1835
+ 23100 0
= 184 23101
imp 23102 89
all 23103
imp 23104 89
imp 23105 795
all 23106
all 23107
s 22892
* 23109 5
s 23110
= 592 23111
imp 23112 89
all 23113
imp 23114 89
* 1 23111
+ 23116 142
= 17 23117
imp 23118 89
all 23119
imp 23120 89
imp 23121 89
imp 23115 23122
imp 23123 89
imp 23124 89
imp 23108 23125
imp 23126 89
imp 23127 89
imp 770 23128
imp 23129 89
imp 23130 89
all 23131
imp 23132 89
imp 23133 89
all 23134
imp 23135 89
imp 23136 8723
imp 23137 89
imp 23138 89
imp 21671 23139
imp 23140 89
imp 23141 89
imp 23099 23142
imp 23143 89
imp 23144 89
all 23145
imp 23146 89
imp 23147 89
all 23148
imp 23149 89
imp 23150 89
all 23151
imp 23152 89
imp 23153 89
all 23154
imp 23155 89
imp 23095 23156
imp 23157 89
imp 23090 23158
imp 23159 89
imp 8751 206
imp 8792 2279
imp 23162 89
imp 23163 89
imp 8757 23164
imp 23165 89
imp 23166 89
all 23167
imp 23168 89
imp 23169 89
all 23170
imp 23171 89
imp 23172 89
all 23173
imp 23174 89
imp 23175 89
all 23176
imp 23177 89
imp 8756 23178
imp 23179 89
imp 23161 23180
imp 23181 89
imp 23182 21800
imp 4145 23183
imp 23160 23184
imp 11310 23185
imp 11310 23186
imp 21614 23187
imp 11306 23188
all 23189
= 21900 22888
imp 23191 89
all 23192
imp 23193 89
imp 23194 1588
+ 22888 1
= 23196 21051
imp 23197 89
all 23198
imp 23199 89
+ 22901 127
= 23201 4011
* 3269 1258
+ 23203 0
= 184 23204
imp 23205 89
all 23206
imp 23207 89
imp 23208 795
all 23209
all 23210
s 22971
* 23212 5
s 23213
= 592 23214
imp 23215 89
all 23216
imp 23217 89
* 1 23214
+ 23219 142
= 17 23220
imp 23221 89
all 23222
imp 23223 89
imp 23224 89
imp 23218 23225
imp 23226 89
imp 23227 89
imp 23211 23228
imp 23229 89
imp 23230 89
imp 770 23231
imp 23232 89
imp 23233 89
all 23234
imp 23235 89
imp 23236 89
all 23237
imp 23238 89
imp 23239 1684
imp 23240 89
imp 23241 89
imp 21949 23242
imp 23243 89
imp 23244 89
imp 23202 23245
imp 23246 89
imp 23247 89
all 23248
imp 23249 89
imp 23250 89
all 23251
imp 23252 89
imp 23253 89
all 23254
imp 23255 89
imp 23256 89
all 23257
imp 23258 89
imp 23200 23259
imp 23260 89
imp 23195 23261
imp 23262 89
imp 9232 206
imp 9273 2100
imp 23265 89
imp 23266 89
imp 9238 23267
imp 23268 89
imp 23269 89
all 23270
imp 23271 89
imp 23272 89
all 23273
imp 23274 89
imp 23275 89
all 23276
imp 23277 89
imp 23278 89
all 23279
imp 23280 89
imp 9237 23281
imp 23282 89
imp 23264 23283
imp 23284 89
imp 23285 6444
imp 4145 23286
imp 23263 23287
imp 11479 23288
imp 11479 23289
imp 21894 23290
imp 11475 23291
all 23292
all 23293
= 22136 11211
imp 23295 89
all 23296
imp 23297 89
imp 23298 1588
= 11651 4020
imp 23300 89
all 23301
imp 23302 89
= 11656 3483
imp 22187 11697
imp 23305 89
imp 23306 89
imp 23304 23307
imp 23308 89
imp 23309 89
all 23310
imp 23311 89
imp 23312 89
all 23313
imp 23314 89
imp 23315 89
all 23316
imp 23317 89
imp 23318 89
all 23319
imp 23320 89
imp 23303 23321
imp 23322 89
imp 23299 23323
imp 23324 89
imp 9704 206
imp 9745 2100
imp 23327 89
imp 23328 89
imp 9710 23329
imp 23330 89
imp 23331 89
all 23332
imp 23333 89
imp 23334 89
all 23335
imp 23336 89
imp 23337 89
all 23338
imp 23339 89
imp 23340 89
all 23341
imp 23342 89
imp 9709 23343
imp 23344 89
imp 23326 23345
imp 23346 89
imp 23347 3972
imp 4145 23348
imp 23325 23349
imp 11645 23350
imp 11645 23351
imp 22135 23352
imp 11641 23353
all 23354
all 23355
all 23356
+ 3310 542
s 23358
+ 23359 1
= 23360 9846
imp 23361 89
all 23362
imp 23363 89
imp 23364 1588
= 9852 23358
imp 23366 89
all 23367
imp 23368 89
* 7677 1249
+ 23370 800
= 9859 23371
* 9861 3269
+ 23373 1249
= 184 23374
imp 23375 89
all 23376
imp 23377 89
imp 23378 795
all 23379
all 23380
* 8889 3801
+ 23382 1257
s 23383
* 23384 5
s 23385
= 799 23386
imp 23387 89
all 23388
imp 23389 89
* 1 23386
+ 23391 394
= 17 23392
imp 23393 89
all 23394
imp 23395 89
imp 23396 89
imp 23390 23397
imp 23398 89
imp 23399 89
imp 23381 23400
imp 23401 89
imp 23402 89
imp 770 23403
imp 23404 89
imp 23405 89
all 23406
imp 23407 89
imp 23408 89
all 23409
imp 23410 89
imp 23411 9940
imp 23412 89
imp 23413 89
imp 23372 23414
imp 23415 89
imp 23416 89
all 23417
imp 23418 89
imp 23419 89
all 23420
imp 23421 89
imp 23422 89
all 23423
imp 23424 89
imp 23425 89
all 23426
imp 23427 89
imp 23369 23428
imp 23429 89
imp 23365 23430
imp 23431 89
imp 3961 10070
imp 1791 23433
imp 23432 23434
imp 9843 23435
imp 22294 23436
all 23437
all 23438
all 23439
all 23440
all 23441
all 23442
s 11324
+ 23444 1
= 23445 11806
imp 23446 89
all 23447
imp 23448 89
imp 23449 1588
= 11812 11324
imp 23451 89
all 23452
imp 23453 89
= 11819 11337
* 3258 1221
+ 23456 0
= 184 23457
imp 23458 89
all 23459
imp 23460 89
imp 23461 795
all 23462
all 23463
s 11497
* 23465 5
s 23466
= 799 23467
imp 23468 89
all 23469
imp 23470 89
* 1 23467
+ 23472 394
= 17 23473
imp 23474 89
all 23475
imp 23476 89
imp 23477 89
imp 23471 23478
imp 23479 89
imp 23480 89
imp 23464 23481
imp 23482 89
imp 23483 89
imp 770 23484
imp 23485 89
imp 23486 89
all 23487
imp 23488 89
imp 23489 89
all 23490
imp 23491 89
imp 23492 11862
imp 23493 89
imp 23494 89
imp 23455 23495
imp 23496 89
imp 23497 89
all 23498
imp 23499 89
imp 23500 89
all 23501
imp 23502 89
imp 23503 89
all 23504
imp 23505 89
imp 23506 89
all 23507
imp 23508 89
imp 23454 23509
imp 23510 89
imp 23450 23511
imp 23512 89
imp 4167 3441
imp 4145 23514
imp 23513 23515
imp 11804 23516
imp 11804 23517
imp 23443 23518
imp 11800 23519
all 23520
all 23521
all 23522
all 23523
spec 4190 549 5350
spec 23524 542 23525
spec 23357 1 23526
spec 23294 127 23527
spec 23190 17 23528
spec 23083 5 23529
mp 21253 23530 5350
mp 21238 23531 5350
mp 6179 23532 5350
subst 22718 142 0 5350 5350
mp 6179 23533 23534
* 549 208
+ 23536 0
= 5526 1
+ 23536 142
+ 22875 394
+ 22875 1
= 23540 23541
refl 23539
law 23543
subst 23542 142 0 5350 23544
+ 1889 394
= 5526 23546
subst 23547 394 208 5350 22756
subst 23538 23539 23537 23545 23548
subst 22751 1583 23537 23549 22791
mp 22953 23535 23550
subst 22816 142 0 5350 22819
mp 22874 23551 23552
imp 11045 1588
imp 7076 12504
imp 23555 89
imp 23556 89
imp 11051 23557
imp 23558 89
imp 23559 89
all 23560
imp 23561 89
imp 23562 89
all 23563
imp 23564 89
imp 23565 89
all 23566
imp 23567 89
imp 23568 89
all 23569
imp 23570 89
imp 11050 23571
imp 23572 89
imp 23554 23573
imp 23574 89
subst 12559 872 872 11111 5350
subst 23575 394 208 5350 23576
mp 22852 23553 23577
mp 13647 5350 23578
intro 23579
gen 23580
mp 11127 11129 23581
intro 23582
dne 23583
mp 1897 5350 23584
intro 23585
imp 12607 206
imp 3662 4353
imp 23588 89
imp 23589 89
imp 12613 23590
imp 23591 89
imp 23592 89
all 23593
imp 23594 89
imp 23595 89
all 23596
imp 23597 89
imp 23598 89
all 23599
imp 23600 89
imp 23601 89
all 23602
imp 23603 89
imp 12612 23604
imp 23605 89
imp 23587 23606
imp 23607 89
= 3464 13357
imp 23609 89
all 23610
imp 23611 89
imp 23612 1588
+ 13357 1
= 23614 3462
imp 23615 89
all 23616
imp 23617 89
+ 12824 127
= 23619 3479
= 184 12729
imp 23621 89
all 23622
imp 23623 89
imp 23624 795
all 23625
all 23626
s 12835
* 23628 5
s 23629
= 592 23630
imp 23631 89
all 23632
imp 23633 89
* 1 23630
+ 23635 142
= 17 23636
imp 23637 89
all 23638
imp 23639 89
imp 23640 89
imp 23634 23641
imp 23642 89
imp 23643 89
imp 23627 23644
imp 23645 89
imp 23646 89
imp 770 23647
imp 23648 89
imp 23649 89
all 23650
imp 23651 89
imp 23652 89
all 23653
imp 23654 89
imp 23655 1684
imp 23656 89
imp 23657 89
imp 3520 23658
imp 23659 89
imp 23660 89
imp 23620 23661
imp 23662 89
imp 23663 89
all 23664
imp 23665 89
imp 23666 89
all 23667
imp 23668 89
imp 23669 89
all 23670
imp 23671 89
imp 23672 89
all 23673
imp 23674 89
imp 23618 23675
imp 23676 89
imp 23613 23677
imp 23678 89
= 21037 12635
imp 23680 89
all 23681
imp 23682 89
imp 23683 2800
= 12641 21035
imp 23685 89
all 23686
imp 23687 89
= 12647 21051
imp 12684 5625
imp 23690 89
imp 23691 89
imp 21088 23692
imp 23693 89
imp 23694 89
imp 23689 23695
imp 23696 89
imp 23697 89
all 23698
imp 23699 89
imp 23700 89
all 23701
imp 23702 89
imp 23703 89
all 23704
imp 23705 89
imp 23706 89
all 23707
imp 23708 89
imp 23688 23709
imp 23710 89
imp 23684 23711
imp 23712 89
imp 11167 206
imp 5477 4353
imp 23715 89
imp 23716 89
imp 11173 23717
imp 23718 89
imp 23719 89
all 23720
imp 23721 89
imp 23722 89
all 23723
imp 23724 89
imp 23725 89
all 23726
imp 23727 89
imp 23728 89
all 23729
imp 23730 89
imp 11172 23731
imp 23732 89
imp 23714 23733
imp 23734 89
imp 23735 5713
imp 22874 23736
imp 23713 23737
= 21344 4209
imp 23739 89
all 23740
imp 23741 89
imp 23742 1203
= 12714 4008
imp 23744 89
all 23745
imp 23746 89
= 12719 4020
imp 12757 1291
imp 23749 89
imp 23750 89
imp 21394 23751
imp 23752 89
imp 23753 89
imp 23748 23754
imp 23755 89
imp 23756 89
all 23757
imp 23758 89
imp 23759 89
all 23760
imp 23761 89
imp 23762 89
all 23763
imp 23764 89
imp 23765 89
all 23766
imp 23767 89
imp 23747 23768
imp 23769 89
imp 23743 23770
imp 23771 89
imp 11393 206
imp 7076 4353
imp 23774 89
imp 23775 89
imp 11399 23776
imp 23777 89
imp 23778 89
all 23779
imp 23780 89
imp 23781 89
all 23782
imp 23783 89
imp 23784 89
all 23785
imp 23786 89
imp 23787 89
all 23788
imp 23789 89
imp 11398 23790
imp 23791 89
imp 23773 23792
imp 23793 89
imp 23794 5980
imp 4145 23795
imp 23772 23796
all 23797
= 21620 12824
imp 23799 89
all 23800
imp 23801 89
imp 23802 1588
= 12830 3479
imp 23804 89
all 23805
imp 23806 89
= 12836 3492
imp 12873 1684
imp 23809 89
imp 23810 89
imp 21671 23811
imp 23812 89
imp 23813 89
imp 23808 23814
imp 23815 89
imp 23816 89
all 23817
imp 23818 89
imp 23819 89
all 23820
imp 23821 89
imp 23822 89
all 23823
imp 23824 89
imp 23825 89
all 23826
imp 23827 89
imp 23807 23828
imp 23829 89
imp 23803 23830
imp 23831 89
imp 11560 206
imp 8792 4353
imp 23834 89
imp 23835 89
imp 11566 23836
imp 23837 89
imp 23838 89
all 23839
imp 23840 89
imp 23841 89
all 23842
imp 23843 89
imp 23844 89
all 23845
imp 23846 89
imp 23847 89
all 23848
imp 23849 89
imp 11565 23850
imp 23851 89
imp 23833 23852
imp 23853 89
imp 23854 6243
imp 4145 23855
imp 23832 23856
all 23857
all 23858
+ 5368 142
s 23860
+ 23861 1
= 23862 12646
imp 23863 89
all 23864
imp 23865 89
imp 23866 1588
= 12960 23860
imp 23868 89
all 23869
imp 23870 89
+ 4010 549
= 12965 23872
+ 21913 1257
= 184 23874
imp 23875 89
all 23876
imp 23877 89
imp 23878 795
all 23879
all 23880
+ 6971 829
s 23882
* 23883 5
s 23884
= 799 23885
imp 23886 89
all 23887
imp 23888 89
* 1 23885
+ 23890 394
= 17 23891
imp 23892 89
all 23893
imp 23894 89
imp 23895 89
imp 23889 23896
imp 23897 89
imp 23898 89
imp 23881 23899
imp 23900 89
imp 23901 89
imp 770 23902
imp 23903 89
imp 23904 89
all 23905
imp 23906 89
imp 23907 89
all 23908
imp 23909 89
imp 23910 13005
imp 23911 89
imp 23912 89
imp 23873 23913
imp 23914 89
imp 23915 89
all 23916
imp 23917 89
imp 23918 89
all 23919
imp 23920 89
imp 23921 89
all 23922
imp 23923 89
imp 23924 89
all 23925
imp 23926 89
imp 23871 23927
imp 23928 89
imp 23867 23929
imp 23930 89
imp 11722 206
imp 9273 4353
imp 23933 89
imp 23934 89
imp 11728 23935
imp 23936 89
imp 23937 89
all 23938
imp 23939 89
imp 23940 89
all 23941
imp 23942 89
imp 23943 89
all 23944
imp 23945 89
imp 23946 89
all 23947
imp 23948 89
imp 11727 23949
imp 23950 89
imp 23932 23951
imp 23952 89
imp 23953 6444
imp 4340 23954
imp 23931 23955
all 23956
all 23957
all 23958
s 3775
+ 23960 1
= 23961 4261
imp 23962 89
all 23963
imp 23964 89
imp 23965 1588
= 13071 3775
imp 23967 89
all 23968
imp 23969 89
= 13076 3787
= 799 3845
imp 23972 89
all 23973
imp 23974 89
+ 3850 394
= 17 23976
imp 23977 89
all 23978
imp 23979 89
imp 23980 89
imp 23975 23981
imp 23982 89
imp 23983 89
imp 3840 23984
imp 23985 89
imp 23986 89
imp 770 23987
imp 23988 89
imp 23989 89
all 23990
imp 23991 89
imp 23992 89
all 23993
imp 23994 89
imp 23995 13154
imp 23996 89
imp 23997 89
imp 23971 23998
imp 23999 89
imp 24000 89
all 24001
imp 24002 89
imp 24003 89
all 24004
imp 24005 89
imp 24006 89
all 24007
imp 24008 89
imp 24009 89
all 24010
imp 24011 89
imp 23970 24012
imp 24013 89
imp 23966 24014
imp 24015 89
imp 4374 3972
imp 4340 24017
imp 24016 24018
all 24019
all 24020
all 24021
all 24022
spec 4382 542 5350
spec 24023 593 24024
spec 23959 0 24025
spec 23859 17 24026
spec 23798 5 24027
spec 23738 1 24028
= 21037 5
imp 24030 89
all 24031
imp 24032 89
imp 24033 2800
= 8 21035
imp 24035 89
all 24036
imp 24037 89
= 1912 21051
imp 21088 11054
imp 24040 89
imp 24041 89
imp 24039 24042
imp 24043 89
imp 24044 89
all 24045
imp 24046 89
imp 24047 89
all 24048
imp 24049 89
imp 24050 89
all 24051
imp 24052 89
imp 24053 89
all 24054
imp 24055 89
imp 24038 24056
imp 24057 89
imp 24034 24058
imp 24059 89
+ 14238 127
= 1583 1
+ 4196 127
+ 1578 142
+ 1578 1
= 24064 24065
refl 24063
law 24067
subst 24066 127 0 5350 24068
+ 4170 142
= 1583 24070
refl 24061
law 24072
subst 24071 142 0 5350 24073
subst 24062 24063 4197 24069 24074
= 7 5526
imp 24076 89
all 24077
imp 24078 89
imp 24079 2800
= 5532 5
imp 24081 89
all 24082
imp 24083 89
= 5539 142
imp 1513 5628
imp 24086 89
imp 24087 89
imp 24085 24088
imp 24089 89
imp 24090 89
all 24091
imp 24092 89
imp 24093 89
all 24094
imp 24095 89
imp 24096 89
all 24097
imp 24098 89
imp 24099 89
all 24100
imp 24101 89
imp 24084 24102
imp 24103 89
imp 24080 24104
imp 24105 89
refl 3989
law 24107
subst 24106 3989 3989 24108 5350
subst 24060 24061 4197 24075 24109
mp 23679 24029 24110
imp 259 1588
imp 1827 12504
imp 24113 89
imp 24114 89
imp 22795 24115
imp 24116 89
imp 24117 89
all 24118
imp 24119 89
imp 24120 89
all 24121
imp 24122 89
imp 24123 89
all 24124
imp 24125 89
imp 24126 89
all 24127
imp 24128 89
imp 2546 24129
imp 24130 89
imp 24112 24131
imp 24132 89
subst 13508 0 0 22818 5350
subst 24133 127 0 5350 24134
mp 4145 24111 24135
imp 13454 1332
imp 5477 13526
imp 24138 89
imp 24139 89
imp 13460 24140
imp 24141 89
imp 24142 89
all 24143
imp 24144 89
imp 24145 89
all 24146
imp 24147 89
imp 24148 89
all 24149
imp 24150 89
imp 24151 89
all 24152
imp 24153 89
imp 13459 24154
imp 24155 89
imp 24137 24156
imp 24157 89
subst 13569 593 593 13510 5350
subst 24158 142 0 5350 24159
mp 23608 24136 24160
mp 1897 5350 24161
intro 24162
mp 11124 23586 24163
intro 24164
dne 24165
mp 1897 5350 24166
intro 24167
mp 7437 22830 24168
intro 24169
dne 24170
intro 24171
intro 24172
intro 24173
intro 24174
intro 24175
gen 24176
gen 24177
gen 24178
gen 24179
gen 24180
intro 24181
intro 24182
gen 24183
gen 24184
mp 4636 20980 24185
intro 24186
+ 394 1887
+ 17 1889
= 24188 24189
imp 24190 89
all 24191
imp 24192 89
imp 24193 89
all 24194
imp 24195 89
= 127 1
= 51 1
* 51 51
= 24199 1
* 5 51
* 17 51
= 24202 70
imp 4344 1476
imp 2030 1546
imp 24205 89
imp 24206 89
imp 4350 24207
imp 24208 89
imp 24209 89
all 24210
imp 24211 89
imp 24212 89
all 24213
imp 24214 89
imp 24215 89
all 24216
imp 24217 89
imp 24218 89
all 24219
imp 24220 89
imp 4349 24221
imp 24222 89
imp 24204 24223
imp 24224 89
= 1569 0
imp 24226 89
all 24227
imp 24228 89
imp 24229 1332
= 2 542
imp 24231 89
all 24232
imp 24233 89
= 1478 800
imp 1743 4124
imp 24236 89
imp 24237 89
imp 24235 24238
imp 24239 89
imp 24240 89
all 24241
imp 24242 89
imp 24243 89
all 24244
imp 24245 89
imp 24246 89
all 24247
imp 24248 89
imp 24249 89
all 24250
imp 24251 89
imp 24234 24252
imp 24253 89
imp 24230 24254
imp 24255 89
imp 24229 206
imp 1743 4353
imp 24258 89
imp 24259 89
imp 24235 24260
imp 24261 89
imp 24262 89
all 24263
imp 24264 89
imp 24265 89
all 24266
imp 24267 89
imp 24268 89
all 24269
imp 24270 89
imp 24271 89
all 24272
imp 24273 89
imp 24234 24274
imp 24275 89
imp 24257 24276
imp 24277 89
imp 24278 119
imp 24256 24279
imp 12576 1332
imp 1248 4124
imp 24282 89
imp 24283 89
imp 12582 24284
imp 24285 89
imp 24286 89
all 24287
imp 24288 89
imp 24289 89
all 24290
imp 24291 89
imp 24292 89
all 24293
imp 24294 89
imp 24295 89
all 24296
imp 24297 89
imp 12581 24298
imp 24299 89
imp 24281 24300
imp 24301 89
imp 12603 119
imp 24302 24303
all 24304
= 5719 127
imp 24306 89
all 24307
imp 24308 89
imp 24309 1332
= 128 720
imp 24311 89
all 24312
imp 24313 89
= 1338 771
imp 5889 1407
imp 24316 89
imp 24317 89
imp 24315 24318
imp 24319 89
imp 24320 89
all 24321
imp 24322 89
imp 24323 89
all 24324
imp 24325 89
imp 24326 89
all 24327
imp 24328 89
imp 24329 89
all 24330
imp 24331 89
imp 24314 24332
imp 24333 89
imp 24310 24334
imp 24335 89
imp 24309 206
imp 5889 1432
imp 24338 89
imp 24339 89
imp 24315 24340
imp 24341 89
imp 24342 89
all 24343
imp 24344 89
imp 24345 89
all 24346
imp 24347 89
imp 24348 89
all 24349
imp 24350 89
imp 24351 89
all 24352
imp 24353 89
imp 24314 24354
imp 24355 89
imp 24337 24356
imp 24357 89
imp 24358 119
imp 24336 24359
all 24360
all 24361
spec 1458 142 5350
spec 24362 0 24363
spec 24305 1 24364
spec 24280 51 24365
mp 4374 24366 5350
spec 1567 142 5350
mp 24225 24367 24368
refl 1
law 24370
subst 2969 1 51 24369 24371
refl 24201
law 24373
subst 24203 51 1 24372 24374
= 24199 52
imp 3590 1476
imp 1374 1546
imp 24378 89
imp 24379 89
imp 4319 24380
imp 24381 89
imp 24382 89
all 24383
imp 24384 89
imp 24385 89
all 24386
imp 24387 89
imp 24388 89
all 24389
imp 24390 89
imp 24391 89
all 24392
imp 24393 89
imp 4318 24394
imp 24395 89
imp 24377 24396
imp 24397 89
imp 4344 1588
imp 2030 11176
imp 24400 89
imp 24401 89
imp 4350 24402
imp 24403 89
imp 24404 89
all 24405
imp 24406 89
imp 24407 89
all 24408
imp 24409 89
imp 24410 89
all 24411
imp 24412 89
imp 24413 89
all 24414
imp 24415 89
imp 4349 24416
imp 24417 89
imp 24399 24418
imp 24419 89
imp 4374 2763
imp 24420 24421
all 24280
= 1198 127
imp 24424 89
all 24425
imp 24426 89
imp 24427 1332
= 128 549
imp 24429 89
all 24430
imp 24431 89
= 1338 829
imp 1248 1407
imp 24434 89
imp 24435 89
imp 24433 24436
imp 24437 89
imp 24438 89
all 24439
imp 24440 89
imp 24441 89
all 24442
imp 24443 89
imp 24444 89
all 24445
imp 24446 89
imp 24447 89
all 24448
imp 24449 89
imp 24432 24450
imp 24451 89
imp 24428 24452
imp 24453 89
imp 24427 206
imp 1248 1432
imp 24456 89
imp 24457 89
imp 24433 24458
imp 24459 89
imp 24460 89
all 24461
imp 24462 89
imp 24463 89
all 24464
imp 24465 89
imp 24466 89
all 24467
imp 24468 89
imp 24469 89
all 24470
imp 24471 89
imp 24432 24472
imp 24473 89
imp 24455 24474
imp 24475 89
imp 24476 119
imp 24454 24477
all 24478
all 24479
spec 1458 127 5350
spec 24480 0 24481
spec 24423 5 24482
spec 24422 51 24483
mp 4340 24484 5350
spec 1567 127 5350
mp 24398 24485 24486
subst 2592 5 51 24487 16401
refl 24199
law 24489
subst 24376 51 5 24488 24490
subst 24200 24201 59 24375 24491
= 1 24199
spec 56 51 5350
subst 24493 24199 51 24494 24490
subst 24198 24199 59 24492 24495
= 4195 0
imp 24497 89
all 24498
imp 24499 89
imp 24500 1476
= 2 4193
imp 24502 89
all 24503
imp 24504 89
= 1478 4211
imp 4250 1546
imp 24507 89
imp 24508 89
imp 24506 24509
imp 24510 89
imp 24511 89
all 24512
imp 24513 89
imp 24514 89
all 24515
imp 24516 89
imp 24517 89
all 24518
imp 24519 89
imp 24520 89
all 24521
imp 24522 89
imp 24505 24523
imp 24524 89
imp 24501 24525
imp 24526 89
imp 24500 1588
imp 4250 11176
imp 24529 89
imp 24530 89
imp 24506 24531
imp 24532 89
imp 24533 89
all 24534
imp 24535 89
imp 24536 89
all 24537
imp 24538 89
imp 24539 89
all 24540
imp 24541 89
imp 24542 89
all 24543
imp 24544 89
imp 24505 24545
imp 24546 89
imp 24528 24547
imp 24548 89
s 13833
+ 24550 1
= 24551 0
imp 24552 89
all 24553
imp 24554 89
imp 24555 2800
= 2 13833
imp 24557 89
all 24558
imp 24559 89
= 1478 13761
= 184 4935
imp 24562 89
all 24563
imp 24564 89
imp 24565 795
all 24566
all 24567
* 4642 5
s 24569
= 799 24570
imp 24571 89
all 24572
imp 24573 89
* 1 24570
+ 24575 394
= 17 24576
imp 24577 89
all 24578
imp 24579 89
imp 24580 89
imp 24574 24581
imp 24582 89
imp 24583 89
imp 24568 24584
imp 24585 89
imp 24586 89
imp 770 24587
imp 24588 89
imp 24589 89
all 24590
imp 24591 89
imp 24592 89
all 24593
imp 24594 89
imp 24595 11402
imp 24596 89
imp 24597 89
imp 24561 24598
imp 24599 89
imp 24600 89
all 24601
imp 24602 89
imp 24603 89
all 24604
imp 24605 89
imp 24606 89
all 24607
imp 24608 89
imp 24609 89
all 24610
imp 24611 89
imp 24560 24612
imp 24613 89
imp 24556 24614
imp 24615 89
imp 24555 206
imp 24595 4353
imp 24618 89
imp 24619 89
imp 24561 24620
imp 24621 89
imp 24622 89
all 24623
imp 24624 89
imp 24625 89
all 24626
imp 24627 89
imp 24628 89
all 24629
imp 24630 89
imp 24631 89
all 24632
imp 24633 89
imp 24560 24634
imp 24635 89
imp 24617 24636
imp 24637 89
imp 24638 24197
imp 24616 24639
= 4395 0
imp 24641 89
all 24642
imp 24643 89
imp 24644 1332
= 2 4393
imp 24646 89
all 24647
imp 24648 89
= 1478 4412
imp 4449 4124
imp 24651 89
imp 24652 89
imp 24650 24653
imp 24654 89
imp 24655 89
all 24656
imp 24657 89
imp 24658 89
all 24659
imp 24660 89
imp 24661 89
all 24662
imp 24663 89
imp 24664 89
all 24665
imp 24666 89
imp 24649 24667
imp 24668 89
imp 24645 24669
imp 24670 89
imp 24644 206
imp 4449 4353
imp 24673 89
imp 24674 89
imp 24650 24675
imp 24676 89
imp 24677 89
all 24678
imp 24679 89
imp 24680 89
all 24681
imp 24682 89
imp 24683 89
all 24684
imp 24685 89
imp 24686 89
all 24687
imp 24688 89
imp 24649 24689
imp 24690 89
imp 24672 24691
imp 24692 89
imp 24693 119
imp 24671 24694
all 24695
= 13649 127
imp 24697 89
all 24698
imp 24699 89
imp 24700 1332
= 128 4211
imp 24702 89
all 24703
imp 24704 89
= 1338 4222
imp 13697 1407
imp 24707 89
imp 24708 89
imp 24706 24709
imp 24710 89
imp 24711 89
all 24712
imp 24713 89
imp 24714 89
all 24715
imp 24716 89
imp 24717 89
all 24718
imp 24719 89
imp 24720 89
all 24721
imp 24722 89
imp 24705 24723
imp 24724 89
imp 24701 24725
imp 24726 89
imp 24700 206
imp 13697 1432
imp 24729 89
imp 24730 89
imp 24706 24731
imp 24732 89
imp 24733 89
all 24734
imp 24735 89
imp 24736 89
all 24737
imp 24738 89
imp 24739 89
all 24740
imp 24741 89
imp 24742 89
all 24743
imp 24744 89
imp 24705 24745
imp 24746 89
imp 24728 24747
imp 24748 89
imp 24749 119
imp 24727 24750
all 24751
all 24752
+ 3704 127
spec 1458 24754 5350
spec 24753 0 24755
spec 24696 17 24756
spec 24640 51 24757
= 24551 5
imp 24759 89
all 24760
imp 24761 89
imp 24762 2800
= 8 13833
imp 24764 89
all 24765
imp 24766 89
= 1912 13761
imp 24595 11054
imp 24769 89
imp 24770 89
imp 24768 24771
imp 24772 89
imp 24773 89
all 24774
imp 24775 89
imp 24776 89
all 24777
imp 24778 89
imp 24779 89
all 24780
imp 24781 89
imp 24782 89
all 24783
imp 24784 89
imp 24767 24785
imp 24786 89
imp 24763 24787
imp 24788 89
* 394 0
+ 24790 0
= 4197 1
+ 0 0
add0 0
law 24794
= 4197 15799
mul0 394
law 24797
refl 24791
law 24799
subst 24796 24790 0 24798 24800
subst 24792 24793 0 24795 24801
= 7 13357
imp 24803 89
all 24804
imp 24805 89
imp 24806 2800
= 23614 5
imp 24808 89
all 24809
imp 24810 89
= 23619 142
imp 23655 5625
imp 24813 89
imp 24814 89
imp 1513 24815
imp 24816 89
imp 24817 89
imp 24812 24818
imp 24819 89
imp 24820 89
all 24821
imp 24822 89
imp 24823 89
all 24824
imp 24825 89
imp 24826 89
all 24827
imp 24828 89
imp 24829 89
all 24830
imp 24831 89
imp 24811 24832
imp 24833 89
imp 24807 24834
imp 24835 89
refl 24754
law 24837
subst 24836 24754 24754 24838 5350
subst 24789 24791 0 24802 24839
mp 24549 24758 24840
spec 1567 24754 5350
mp 24527 24841 24842
subst 24197 51 59 24496 24843
+ 17 1887
= 24845 24189
imp 24846 89
all 24847
imp 24848 89
imp 24849 89
all 24850
imp 24851 89
spec 944 394 5350
spec 24852 17 24853
subst 24196 17 59 24844 24854
intro 24855
intro 24856
intro 24857
gen 24858
gen 24859
gen 24860
gen 24861
gen 24862
gen 24863
mp 4383 24187 24864
intro 24865
= 542 208
imp 24867 89
all 24868
imp 8635 89
spec 213 394 5350
= 0 394
spec 13611 394 13612
spec 13619 394 13624
mp 13617 24874 13626
mp 3750 5350 5350
intro 24876
intro 24877
mp 3760 5350 24878
intro 24879
dne 24880
mp 3750 24875 24881
mp 3987 24873 24882
refl 394
law 24884
subst 3755 394 0 5350 24885
mp 24872 24883 24886
intro 24887
mp 24870 24871 24888
+ 2747 1889
= 24188 24890
imp 24891 89
all 24892
imp 24893 89
imp 24894 89
all 24895
imp 24896 89
+ 4392 17
s 24898
+ 24899 1
+ 5525 17
= 24900 24901
imp 24902 89
all 24903
imp 24904 89
imp 24905 206
+ 24901 1
= 24907 24898
imp 24908 89
all 24909
imp 24910 89
+ 5537 394
+ 24912 127
+ 4411 394
= 24913 24914
+ 3255 829
= 184 24916
imp 24917 89
all 24918
imp 24919 89
imp 24920 795
all 24921
all 24922
+ 4213 720
s 24924
* 24925 5
s 24926
= 799 24927
imp 24928 89
all 24929
imp 24930 89
* 1 24927
+ 24932 394
= 17 24933
imp 24934 89
all 24935
imp 24936 89
imp 24937 89
imp 24931 24938
imp 24939 89
imp 24940 89
imp 24923 24941
imp 24942 89
imp 24943 89
imp 770 24944
imp 24945 89
imp 24946 89
all 24947
imp 24948 89
imp 24949 89
all 24950
imp 24951 89
+ 5581 829
= 184 24953
imp 24954 89
all 24955
imp 24956 89
imp 24957 795
all 24958
all 24959
+ 5590 720
s 24961
* 24962 5
s 24963
= 592 24964
imp 24965 89
all 24966
imp 24967 89
* 1 24964
+ 24969 142
= 17 24970
imp 24971 89
all 24972
imp 24973 89
imp 24974 89
imp 24968 24975
imp 24976 89
imp 24977 89
imp 24960 24978
imp 24979 89
imp 24980 89
imp 770 24981
imp 24982 89
imp 24983 89
all 24984
imp 24985 89
imp 24986 89
all 24987
imp 24988 89
imp 24989 905
imp 24990 89
imp 24991 89
imp 24952 24992
imp 24993 89
imp 24994 89
imp 24915 24995
imp 24996 89
imp 24997 89
all 24998
imp 24999 89
imp 25000 89
all 25001
imp 25002 89
imp 25003 89
all 25004
imp 25005 89
imp 25006 89
all 25007
imp 25008 89
imp 24911 25009
imp 25010 89
imp 24906 25011
imp 25012 89
imp 25013 89
all 25014
+ 3724 127
s 25016
+ 25017 1
= 25018 17
imp 25019 89
all 25020
imp 25021 89
imp 25022 206
= 25 25016
imp 25024 89
all 25025
imp 25026 89
= 752 3771
+ 7541 771
= 184 25029
imp 25030 89
all 25031
imp 25032 89
imp 25033 795
all 25034
all 25035
s 3790
* 25037 5
s 25038
= 799 25039
imp 25040 89
all 25041
imp 25042 89
* 1 25039
+ 25044 394
= 17 25045
imp 25046 89
all 25047
imp 25048 89
imp 25049 89
imp 25043 25050
imp 25051 89
imp 25052 89
imp 25036 25053
imp 25054 89
imp 25055 89
imp 770 25056
imp 25057 89
imp 25058 89
all 25059
imp 25060 89
imp 25061 89
all 25062
imp 25063 89
imp 25064 908
imp 25065 89
imp 25066 89
imp 25028 25067
imp 25068 89
imp 25069 89
all 25070
imp 25071 89
imp 25072 89
all 25073
imp 25074 89
imp 25075 89
all 25076
imp 25077 89
imp 25078 89
all 25079
imp 25080 89
imp 25027 25081
imp 25082 89
imp 25023 25083
imp 25084 89
imp 25085 89
all 25086
imp 25087 89
+ 14238 1
+ 4192 1
spec 2369 25090 5350
spec 25088 25089 25091
+ 542 4544
+ 3704 4546
= 25093 25094
imp 25095 89
all 25096
imp 25097 89
imp 25098 89
all 25099
imp 25100 89
= 25018 4005
imp 25102 89
all 25103
imp 25104 89
imp 25105 206
+ 4005 1
= 25107 25016
imp 25108 89
all 25109
imp 25110 89
+ 4059 127
= 25112 3771
* 3801 5371
+ 25114 0
= 184 25115
imp 25116 89
all 25117
imp 25118 89
imp 25119 795
all 25120
all 25121
* 1212 1221
+ 25123 0
s 25124
* 25125 5
s 25126
= 592 25127
imp 25128 89
all 25129
imp 25130 89
* 1 25127
+ 25132 142
= 17 25133
imp 25134 89
all 25135
imp 25136 89
imp 25137 89
imp 25131 25138
imp 25139 89
imp 25140 89
imp 25122 25141
imp 25142 89
imp 25143 89
imp 770 25144
imp 25145 89
imp 25146 89
all 25147
imp 25148 89
imp 25149 89
all 25150
imp 25151 89
imp 25152 905
imp 25153 89
imp 25154 89
imp 25064 25155
imp 25156 89
imp 25157 89
imp 25113 25158
imp 25159 89
imp 25160 89
all 25161
imp 25162 89
imp 25163 89
all 25164
imp 25165 89
imp 25166 89
all 25167
imp 25168 89
imp 25169 89
all 25170
imp 25171 89
imp 25111 25172
imp 25173 89
imp 25106 25174
imp 25175 89
imp 25176 89
all 25177
+ 5092 142
s 25179
+ 25180 1
= 25181 17
imp 25182 89
all 25183
imp 25184 89
imp 25185 206
= 25 25179
imp 25187 89
all 25188
imp 25189 89
+ 3235 549
= 752 25191
= 184 3803
imp 25193 89
all 25194
imp 25195 89
imp 25196 795
all 25197
all 25198
s 24916
* 25200 5
s 25201
= 799 25202
imp 25203 89
all 25204
imp 25205 89
* 1 25202
+ 25207 394
= 17 25208
imp 25209 89
all 25210
imp 25211 89
imp 25212 89
imp 25206 25213
imp 25214 89
imp 25215 89
imp 25199 25216
imp 25217 89
imp 25218 89
imp 770 25219
imp 25220 89
imp 25221 89
all 25222
imp 25223 89
imp 25224 89
all 25225
imp 25226 89
imp 25227 908
imp 25228 89
imp 25229 89
imp 25192 25230
imp 25231 89
imp 25232 89
all 25233
imp 25234 89
imp 25235 89
all 25236
imp 25237 89
imp 25238 89
all 25239
imp 25240 89
imp 25241 89
all 25242
imp 25243 89
imp 25190 25244
imp 25245 89
imp 25186 25246
imp 25247 89
imp 25248 89
all 25249
imp 25250 89
* 549 593
+ 25252 0
+ 3699 5
spec 2369 25254 5350
spec 25251 25253 25255
+ 549 5970
+ 4192 5972
= 25257 25258
imp 25259 89
all 25260
imp 25261 89
imp 25262 89
all 25263
imp 25264 89
= 592 142
imp 25266 89
all 25267
imp 25268 89
imp 25269 206
= 143 142
imp 25271 89
all 25272
imp 25273 89
= 1718 549
imp 1374 3105
imp 25276 89
imp 25277 89
imp 25275 25278
imp 25279 89
imp 25280 89
all 25281
imp 25282 89
imp 25283 89
all 25284
imp 25285 89
imp 25286 89
all 25287
imp 25288 89
imp 25289 89
all 25290
imp 25291 89
imp 25274 25292
imp 25293 89
imp 25270 25294
imp 25295 89
imp 25296 89
all 25297
= 799 17
imp 25299 89
all 25300
imp 25301 89
imp 25302 206
= 25 394
imp 25304 89
all 25305
imp 25306 89
= 752 720
imp 2030 908
imp 25309 89
imp 25310 89
imp 25308 25311
imp 25312 89
imp 25313 89
all 25314
imp 25315 89
imp 25316 89
all 25317
imp 25318 89
imp 25319 89
all 25320
imp 25321 89
imp 25322 89
all 25323
imp 25324 89
imp 25307 25325
imp 25326 89
imp 25303 25327
imp 25328 89
imp 25329 89
all 25330
imp 25331 89
spec 2369 17 5350
spec 25332 17 25333
+ 720 3702
+ 3699 3705
= 25335 25336
imp 25337 89
all 25338
imp 25339 89
imp 25340 89
all 25341
imp 25342 89
imp 4374 89
all 25344
= 1569 17
imp 25346 89
all 25347
imp 25348 89
imp 25349 206
= 25 542
imp 25351 89
all 25352
imp 25353 89
= 752 800
imp 1743 908
imp 25356 89
imp 25357 89
imp 25355 25358
imp 25359 89
imp 25360 89
all 25361
imp 25362 89
imp 25363 89
all 25364
imp 25365 89
imp 25366 89
all 25367
imp 25368 89
imp 25369 89
all 25370
imp 25371 89
imp 25354 25372
imp 25373 89
imp 25350 25374
imp 25375 89
imp 25376 89
all 25377
imp 25378 89
spec 2369 127 5350
spec 25379 0 25380
+ 800 6434
+ 4392 6436
= 25382 25383
imp 25384 89
all 25385
imp 25386 89
imp 25387 89
all 25388
imp 25389 89
= 3895 829
imp 25391 89
all 25392
imp 25393 89
imp 25394 206
= 9772 771
imp 25396 89
all 25397
imp 25398 89
= 9777 1249
imp 3940 9805
imp 25401 89
imp 25402 89
imp 25400 25403
imp 25404 89
imp 25405 89
all 25406
imp 25407 89
imp 25408 89
all 25409
imp 25410 89
imp 25411 89
all 25412
imp 25413 89
imp 25414 89
all 25415
imp 25416 89
imp 25399 25417
imp 25418 89
imp 25395 25419
imp 25420 89
imp 25421 89
all 25422
imp 20531 206
= 25 1257
imp 25425 89
all 25426
imp 25427 89
= 752 1212
imp 3409 908
imp 25430 89
imp 25431 89
imp 25429 25432
imp 25433 89
imp 25434 89
all 25435
imp 25436 89
imp 25437 89
all 25438
imp 25439 89
imp 25440 89
all 25441
imp 25442 89
imp 25443 89
all 25444
imp 25445 89
imp 25428 25446
imp 25447 89
imp 25424 25448
imp 25449 89
imp 25450 89
all 25451
imp 25452 89
spec 2369 800 5350
spec 25453 720 25454
+ 829 3962
+ 3724 3964
= 25456 25457
imp 25458 89
all 25459
imp 25460 89
imp 25461 89
all 25462
imp 25463 89
= 3364 1835
imp 25465 89
all 25466
imp 25467 89
imp 25468 206
= 17565 1212
imp 3409 17593
imp 25471 89
imp 25472 89
imp 25470 25473
imp 25474 89
imp 25475 89
all 25476
imp 25477 89
imp 25478 89
all 25479
imp 25480 89
imp 25481 89
all 25482
imp 25483 89
imp 25484 89
all 25485
imp 25486 89
imp 6456 25487
imp 25488 89
imp 25469 25489
imp 25490 89
imp 25491 89
all 25492
spec 14163 801 14164
+ 771 3431
+ 5092 3433
= 25495 25496
imp 25497 89
all 25498
imp 25499 89
imp 25500 89
all 25501
imp 25502 89
+ 549 3431
+ 14202 3433
= 25504 25505
imp 25506 89
all 25507
imp 25508 89
imp 25509 89
all 25510
imp 25511 89
+ 161 268
= 3724 25513
+ 720 7876
+ 14238 7878
= 25515 25516
imp 25517 89
all 25518
imp 25519 89
imp 25520 89
all 25521
imp 25522 89
+ 1257 7876
+ 4411 7878
= 25524 25525
imp 25526 89
all 25527
imp 25528 89
imp 25529 89
all 25530
imp 25531 89
imp 16936 25532
imp 25523 25533
imp 25514 25534
imp 14234 25535
+ 14202 59
= 5092 25537
+ 800 8122
+ 1582 8124
= 25539 25540
imp 25541 89
all 25542
imp 25543 89
imp 25544 89
all 25545
imp 25546 89
+ 1220 8122
+ 3770 8124
= 25548 25549
imp 25550 89
all 25551
imp 25552 89
imp 25553 89
all 25554
imp 25555 89
imp 17076 25556
imp 25547 25557
imp 25538 25558
imp 14270 25559
all 25560
* 542 17
+ 25562 59
= 4411 25563
+ 829 8596
* 720 142
+ 25566 8598
= 25565 25567
imp 25568 89
all 25569
imp 25570 89
imp 25571 89
all 25572
imp 25573 89
= 14273 8599
imp 25575 89
all 25576
imp 25577 89
imp 25578 89
all 25579
imp 25580 89
+ 1249 8596
+ 3235 8598
= 25582 25583
imp 25584 89
all 25585
imp 25586 89
imp 25587 89
all 25588
imp 25589 89
imp 25581 25590
imp 25574 25591
imp 25564 25592
imp 14306 25593
all 25594
all 25595
+ 800 720
= 1220 25597
+ 771 9088
= 25599 14309
imp 25600 89
all 25601
imp 25602 89
imp 25603 89
all 25604
imp 25605 89
= 14308 9091
imp 25607 89
all 25608
imp 25609 89
imp 25610 89
all 25611
imp 25612 89
+ 1212 9088
+ 4213 9090
= 25614 25615
imp 25616 89
all 25617
imp 25618 89
imp 25619 89
all 25620
imp 25621 89
imp 25613 25622
imp 25606 25623
imp 14343 25624
imp 25598 25625
all 25626
all 25627
all 25628
+ 829 142
= 1249 25630
+ 1257 9558
= 25632 14345
imp 25633 89
all 25634
imp 25635 89
imp 25636 89
all 25637
imp 25638 89
+ 3251 9558
+ 3789 9560
= 25640 25641
imp 25642 89
all 25643
imp 25644 89
imp 25645 89
all 25646
imp 25647 89
imp 14360 25648
imp 25639 25649
imp 14379 25650
imp 25631 25651
all 25652
all 25653
all 25654
all 25655
= 4213 3700
+ 3801 10060
+ 3255 10062
= 25658 25659
imp 25660 89
all 25661
imp 25662 89
imp 25663 89
all 25664
imp 25665 89
imp 14396 25666
imp 14388 25667
imp 25657 25668
imp 14415 25669
all 25670
all 25671
all 25672
all 25673
all 25674
= 12328 3700
+ 3270 10474
+ 7672 10476
= 25677 25678
imp 25679 89
all 25680
imp 25681 89
imp 25682 89
all 25683
imp 25684 89
imp 14434 25685
imp 14426 25686
imp 25676 25687
imp 14454 25688
all 25689
all 25690
all 25691
all 25692
all 25693
all 25694
= 3801 2165
+ 3269 10762
= 25697 14473
imp 25698 89
all 25699
imp 25700 89
imp 25701 89
all 25702
imp 25703 89
imp 14471 25704
imp 14463 25705
imp 3701 25706
imp 25696 25707
all 25708
all 25709
all 25710
all 25711
all 25712
all 25713
all 25714
spec 14532 800 14533
spec 25715 720 25716
spec 25695 549 25717
spec 25675 394 25718
spec 25656 142 25719
spec 25629 127 25720
spec 25596 5 25721
spec 25561 17 25722
spec 25536 1 25723
s 25191
+ 25725 1
+ 1649 549
s 25727
= 25726 25728
imp 25729 89
all 25730
imp 25731 89
imp 25732 1203
+ 25728 1
= 25734 25191
imp 25735 89
all 25736
imp 25737 89
s 24953
+ 25739 127
= 25740 24916
+ 3260 1212
= 184 25742
imp 25743 89
all 25744
imp 25745 89
imp 25746 795
all 25747
all 25748
+ 3271 1220
s 25750
* 25751 5
s 25752
= 799 25753
imp 25754 89
all 25755
imp 25756 89
* 1 25753
+ 25758 394
= 17 25759
imp 25760 89
all 25761
imp 25762 89
imp 25763 89
imp 25757 25764
imp 25765 89
imp 25766 89
imp 25749 25767
imp 25768 89
imp 25769 89
imp 770 25770
imp 25771 89
imp 25772 89
all 25773
imp 25774 89
imp 25775 89
all 25776
imp 25777 89
* 3258 3269
+ 25779 1212
s 25780
= 184 25781
imp 25782 89
all 25783
imp 25784 89
imp 25785 795
all 25786
all 25787
+ 6312 1220
s 25789
s 25790
* 25791 5
s 25792
= 592 25793
imp 25794 89
all 25795
imp 25796 89
* 1 25793
+ 25798 142
= 17 25799
imp 25800 89
all 25801
imp 25802 89
imp 25803 89
imp 25797 25804
imp 25805 89
imp 25806 89
imp 25788 25807
imp 25808 89
imp 25809 89
imp 770 25810
imp 25811 89
imp 25812 89
all 25813
imp 25814 89
imp 25815 89
all 25816
imp 25817 89
imp 25818 1291
imp 25819 89
imp 25820 89
imp 25778 25821
imp 25822 89
imp 25823 89
imp 25741 25824
imp 25825 89
imp 25826 89
all 25827
imp 25828 89
imp 25829 89
all 25830
imp 25831 89
imp 25832 89
all 25833
imp 25834 89
imp 25835 89
all 25836
imp 25837 89
imp 25738 25838
imp 25839 89
imp 25733 25840
imp 25841 89
= 25726 25727
imp 25843 89
all 25844
imp 25845 89
imp 25846 8635
+ 25727 1
= 25848 25191
imp 25849 89
all 25850
imp 25851 89
+ 24953 127
= 25853 24916
= 184 25780
imp 25855 89
all 25856
imp 25857 89
imp 25858 795
all 25859
all 25860
* 25790 5
s 25862
= 592 25863
imp 25864 89
all 25865
imp 25866 89
* 1 25863
+ 25868 142
= 17 25869
imp 25870 89
all 25871
imp 25872 89
imp 25873 89
imp 25867 25874
imp 25875 89
imp 25876 89
imp 25861 25877
imp 25878 89
imp 25879 89
imp 770 25880
imp 25881 89
imp 25882 89
all 25883
imp 25884 89
imp 25885 89
all 25886
imp 25887 89
imp 25888 8723
imp 25889 89
imp 25890 89
imp 25778 25891
imp 25892 89
imp 25893 89
imp 25854 25894
imp 25895 89
imp 25896 89
all 25897
imp 25898 89
imp 25899 89
all 25900
imp 25901 89
imp 25902 89
all 25903
imp 25904 89
imp 25905 89
all 25906
imp 25907 89
imp 25852 25908
imp 25909 89
imp 25847 25910
imp 25911 89
s 25725
+ 25913 1
= 25914 25728
imp 25915 89
all 25916
imp 25917 89
imp 25918 14778
= 25734 25725
imp 25920 89
all 25921
imp 25922 89
= 25740 25200
s 25742
= 184 25925
imp 25926 89
all 25927
imp 25928 89
imp 25929 795
all 25930
all 25931
s 25751
* 25933 5
s 25934
= 799 25935
imp 25936 89
all 25937
imp 25938 89
* 1 25935
+ 25940 394
= 17 25941
imp 25942 89
all 25943
imp 25944 89
imp 25945 89
imp 25939 25946
imp 25947 89
imp 25948 89
imp 25932 25949
imp 25950 89
imp 25951 89
imp 770 25952
imp 25953 89
imp 25954 89
all 25955
imp 25956 89
imp 25957 89
all 25958
imp 25959 89
imp 25818 14868
imp 25961 89
imp 25962 89
imp 25960 25963
imp 25964 89
imp 25965 89
imp 25924 25966
imp 25967 89
imp 25968 89
all 25969
imp 25970 89
imp 25971 89
all 25972
imp 25973 89
imp 25974 89
all 25975
imp 25976 89
imp 25977 89
all 25978
imp 25979 89
imp 25923 25980
imp 25981 89
imp 25919 25982
imp 25983 89
s 24925
+ 25985 1
= 25986 24962
imp 25987 89
all 25988
imp 25989 89
imp 25990 15007
+ 24962 1
= 25992 24925
imp 25993 89
all 25994
imp 25995 89
+ 5785 771
s 25997
+ 25998 127
s 25029
= 25999 26000
+ 7678 3251
s 26002
= 184 26003
imp 26004 89
all 26005
imp 26006 89
imp 26007 795
all 26008
all 26009
s 3793
s 26011
* 26012 5
s 26013
= 799 26014
imp 26015 89
all 26016
imp 26017 89
* 1 26014
+ 26019 394
= 17 26020
imp 26021 89
all 26022
imp 26023 89
imp 26024 89
imp 26018 26025
imp 26026 89
imp 26027 89
imp 26010 26028
imp 26029 89
imp 26030 89
imp 770 26031
imp 26032 89
imp 26033 89
all 26034
imp 26035 89
imp 26036 89
all 26037
imp 26038 89
* 7677 3259
+ 26040 3251
s 26041
= 184 26042
imp 26043 89
all 26044
imp 26045 89
imp 26046 795
all 26047
all 26048
+ 22188 1249
s 26050
s 26051
* 26052 5
s 26053
= 592 26054
imp 26055 89
all 26056
imp 26057 89
* 1 26054
+ 26059 142
= 17 26060
imp 26061 89
all 26062
imp 26063 89
imp 26064 89
imp 26058 26065
imp 26066 89
imp 26067 89
imp 26049 26068
imp 26069 89
imp 26070 89
imp 770 26071
imp 26072 89
imp 26073 89
all 26074
imp 26075 89
imp 26076 89
all 26077
imp 26078 89
imp 26079 15096
imp 26080 89
imp 26081 89
imp 26039 26082
imp 26083 89
imp 26084 89
imp 26001 26085
imp 26086 89
imp 26087 89
all 26088
imp 26089 89
imp 26090 89
all 26091
imp 26092 89
imp 26093 89
all 26094
imp 26095 89
imp 26096 89
all 26097
imp 26098 89
imp 25996 26099
imp 26100 89
imp 25991 26101
imp 26102 89
+ 24925 1
= 26104 24961
imp 26105 89
all 26106
imp 26107 89
imp 26108 13605
+ 24961 1
= 26110 24924
imp 26111 89
all 26112
imp 26113 89
+ 25997 127
= 26115 25029
= 184 26002
imp 26117 89
all 26118
imp 26119 89
imp 26120 795
all 26121
all 26122
* 26011 5
s 26124
= 799 26125
imp 26126 89
all 26127
imp 26128 89
* 1 26125
+ 26130 394
= 17 26131
imp 26132 89
all 26133
imp 26134 89
imp 26135 89
imp 26129 26136
imp 26137 89
imp 26138 89
imp 26123 26139
imp 26140 89
imp 26141 89
imp 770 26142
imp 26143 89
imp 26144 89
all 26145
imp 26146 89
imp 26147 89
all 26148
imp 26149 89
= 184 26041
imp 26151 89
all 26152
imp 26153 89
imp 26154 795
all 26155
all 26156
* 26051 5
s 26158
= 592 26159
imp 26160 89
all 26161
imp 26162 89
* 1 26159
+ 26164 142
= 17 26165
imp 26166 89
all 26167
imp 26168 89
imp 26169 89
imp 26163 26170
imp 26171 89
imp 26172 89
imp 26157 26173
imp 26174 89
imp 26175 89
imp 770 26176
imp 26177 89
imp 26178 89
all 26179
imp 26180 89
imp 26181 89
all 26182
imp 26183 89
imp 26184 16952
imp 26185 89
imp 26186 89
imp 26150 26187
imp 26188 89
imp 26189 89
imp 26116 26190
imp 26191 89
imp 26192 89
all 26193
imp 26194 89
imp 26195 89
all 26196
imp 26197 89
imp 26198 89
all 26199
imp 26200 89
imp 26201 89
all 26202
imp 26203 89
imp 26114 26204
imp 26205 89
imp 26109 26206
imp 26207 89
= 26104 24962
imp 26209 89
all 26210
imp 26211 89
imp 26212 206
= 25992 24924
imp 26214 89
all 26215
imp 26216 89
= 25999 25029
imp 26079 905
imp 26219 89
imp 26220 89
imp 26150 26221
imp 26222 89
imp 26223 89
imp 26218 26224
imp 26225 89
imp 26226 89
all 26227
imp 26228 89
imp 26229 89
all 26230
imp 26231 89
imp 26232 89
all 26233
imp 26234 89
imp 26235 89
all 26236
imp 26237 89
imp 26217 26238
imp 26239 89
imp 26213 26240
imp 26241 89
= 829 1205
imp 26242 26243
imp 26208 26244
imp 26103 26245
s 25037
+ 26247 1
+ 1640 800
s 26249
= 26248 26250
imp 26251 89
all 26252
imp 26253 89
= 771 0
imp 26254 26255
+ 26250 1
= 26257 25037
imp 26258 89
all 26259
imp 26260 89
+ 6047 1257
s 26262
+ 26263 127
= 26264 3804
+ 7924 3801
s 26266
= 184 26267
imp 26268 89
all 26269
imp 26270 89
imp 26271 795
all 26272
all 26273
s 25925
* 26275 5
s 26276
= 799 26277
imp 26278 89
all 26279
imp 26280 89
* 1 26277
+ 26282 394
= 17 26283
imp 26284 89
all 26285
imp 26286 89
imp 26287 89
imp 26281 26288
imp 26289 89
imp 26290 89
imp 26274 26291
imp 26292 89
imp 26293 89
imp 770 26294
imp 26295 89
imp 26296 89
all 26297
imp 26298 89
imp 26299 89
all 26300
imp 26301 89
* 7923 3258
+ 26303 3801
s 26304
= 184 26305
imp 26306 89
all 26307
imp 26308 89
imp 26309 795
all 26310
all 26311
s 25781
* 26313 5
s 26314
= 592 26315
imp 26316 89
all 26317
imp 26318 89
* 1 26315
+ 26320 142
= 17 26321
imp 26322 89
all 26323
imp 26324 89
imp 26325 89
imp 26319 26326
imp 26327 89
imp 26328 89
imp 26312 26329
imp 26330 89
imp 26331 89
imp 770 26332
imp 26333 89
imp 26334 89
all 26335
imp 26336 89
imp 26337 89
all 26338
imp 26339 89
* 59 1212
= 26341 17
imp 26342 89
imp 899 26343
imp 26344 89
imp 26345 89
imp 26340 26346
imp 26347 89
imp 26348 89
imp 26302 26349
imp 26350 89
imp 26351 89
imp 26265 26352
imp 26353 89
imp 26354 89
all 26355
imp 26356 89
imp 26357 89
all 26358
imp 26359 89
imp 26360 89
all 26361
imp 26362 89
imp 26363 89
all 26364
imp 26365 89
imp 26261 26366
imp 26367 89
imp 26256 26368
imp 26369 89
+ 25037 1
= 26371 26249
imp 26372 89
all 26373
imp 26374 89
imp 26375 1332
+ 26249 1
= 26377 3790
imp 26378 89
all 26379
imp 26380 89
+ 26262 127
= 26382 3803
= 184 26266
imp 26384 89
all 26385
imp 26386 89
imp 26387 795
all 26388
all 26389
* 25925 5
s 26391
= 799 26392
imp 26393 89
all 26394
imp 26395 89
* 1 26392
+ 26397 394
= 17 26398
imp 26399 89
all 26400
imp 26401 89
imp 26402 89
imp 26396 26403
imp 26404 89
imp 26405 89
imp 26390 26406
imp 26407 89
imp 26408 89
imp 770 26409
imp 26410 89
imp 26411 89
all 26412
imp 26413 89
imp 26414 89
all 26415
imp 26416 89
= 184 26304
imp 26418 89
all 26419
imp 26420 89
imp 26421 795
all 26422
all 26423
* 25781 5
s 26425
= 592 26426
imp 26427 89
all 26428
imp 26429 89
* 1 26426
+ 26431 142
= 17 26432
imp 26433 89
all 26434
imp 26435 89
imp 26436 89
imp 26430 26437
imp 26438 89
imp 26439 89
imp 26424 26440
imp 26441 89
imp 26442 89
imp 770 26443
imp 26444 89
imp 26445 89
all 26446
imp 26447 89
imp 26448 89
all 26449
imp 26450 89
imp 26451 1404
imp 26452 89
imp 26453 89
imp 26417 26454
imp 26455 89
imp 26456 89
imp 26383 26457
imp 26458 89
imp 26459 89
all 26460
imp 26461 89
imp 26462 89
all 26463
imp 26464 89
imp 26465 89
all 26466
imp 26467 89
imp 26468 89
all 26469
imp 26470 89
imp 26381 26471
imp 26472 89
imp 26376 26473
imp 26474 89
= 26371 26250
imp 26476 89
all 26477
imp 26478 89
imp 26479 206
= 26257 3790
imp 26481 89
all 26482
imp 26483 89
= 26264 3803
imp 26340 905
imp 26486 89
imp 26487 89
imp 26417 26488
imp 26489 89
imp 26490 89
imp 26485 26491
imp 26492 89
imp 26493 89
all 26494
imp 26495 89
imp 26496 89
all 26497
imp 26498 89
imp 26499 89
all 26500
imp 26501 89
imp 26502 89
all 26503
imp 26504 89
imp 26484 26505
imp 26506 89
imp 26480 26507
imp 26508 89
= 771 8
imp 26509 26510
imp 26475 26511
imp 26370 26512
all 26513
s 25200
+ 26515 1
= 26516 25739
imp 26517 89
all 26518
imp 26519 89
imp 26520 1588
+ 25739 1
= 26522 25200
imp 26523 89
all 26524
imp 26525 89
+ 25790 127
= 26527 25751
+ 8398 3270
s 26529
= 184 26530
imp 26531 89
all 26532
imp 26533 89
imp 26534 795
all 26535
all 26536
s 26003
* 26538 5
s 26539
= 799 26540
imp 26541 89
all 26542
imp 26543 89
* 1 26540
+ 26545 394
= 17 26546
imp 26547 89
all 26548
imp 26549 89
imp 26550 89
imp 26544 26551
imp 26552 89
imp 26553 89
imp 26537 26554
imp 26555 89
imp 26556 89
imp 770 26557
imp 26558 89
imp 26559 89
all 26560
imp 26561 89
imp 26562 89
all 26563
imp 26564 89
* 8397 7677
+ 26566 3270
s 26567
= 184 26568
imp 26569 89
all 26570
imp 26571 89
imp 26572 795
all 26573
all 26574
s 26042
* 26576 5
s 26577
= 592 26578
imp 26579 89
all 26580
imp 26581 89
* 1 26578
+ 26583 142
= 17 26584
imp 26585 89
all 26586
imp 26587 89
imp 26588 89
imp 26582 26589
imp 26590 89
imp 26591 89
imp 26575 26592
imp 26593 89
imp 26594 89
imp 770 26595
imp 26596 89
imp 26597 89
all 26598
imp 26599 89
imp 26600 89
all 26601
imp 26602 89
imp 26603 1684
imp 26604 89
imp 26605 89
imp 26565 26606
imp 26607 89
imp 26608 89
imp 26528 26609
imp 26610 89
imp 26611 89
all 26612
imp 26613 89
imp 26614 89
all 26615
imp 26616 89
imp 26617 89
all 26618
imp 26619 89
imp 26620 89
all 26621
imp 26622 89
imp 26526 26623
imp 26624 89
imp 26521 26625
imp 26626 89
+ 25200 1
= 26628 24953
imp 26629 89
all 26630
imp 26631 89
imp 26632 1332
+ 24953 1
= 26634 24916
imp 26635 89
all 26636
imp 26637 89
+ 25789 127
= 26639 25750
= 184 26529
imp 26641 89
all 26642
imp 26643 89
imp 26644 795
all 26645
all 26646
* 26003 5
s 26648
= 799 26649
imp 26650 89
all 26651
imp 26652 89
* 1 26649
+ 26654 394
= 17 26655
imp 26656 89
all 26657
imp 26658 89
imp 26659 89
imp 26653 26660
imp 26661 89
imp 26662 89
imp 26647 26663
imp 26664 89
imp 26665 89
imp 770 26666
imp 26667 89
imp 26668 89
all 26669
imp 26670 89
imp 26671 89
all 26672
imp 26673 89
= 184 26567
imp 26675 89
all 26676
imp 26677 89
imp 26678 795
all 26679
all 26680
* 26042 5
s 26682
= 592 26683
imp 26684 89
all 26685
imp 26686 89
* 1 26683
+ 26688 142
= 17 26689
imp 26690 89
all 26691
imp 26692 89
imp 26693 89
imp 26687 26694
imp 26695 89
imp 26696 89
imp 26681 26697
imp 26698 89
imp 26699 89
imp 770 26700
imp 26701 89
imp 26702 89
all 26703
imp 26704 89
imp 26705 89
all 26706
imp 26707 89
imp 26708 1404
imp 26709 89
imp 26710 89
imp 26674 26711
imp 26712 89
imp 26713 89
imp 26640 26714
imp 26715 89
imp 26716 89
all 26717
imp 26718 89
imp 26719 89
all 26720
imp 26721 89
imp 26722 89
all 26723
imp 26724 89
imp 26725 89
all 26726
imp 26727 89
imp 26638 26728
imp 26729 89
imp 26633 26730
imp 26731 89
= 26628 25739
imp 26733 89
all 26734
imp 26735 89
imp 26736 206
= 26522 24916
imp 26738 89
all 26739
imp 26740 89
= 26527 25750
imp 26603 905
imp 26743 89
imp 26744 89
imp 26674 26745
imp 26746 89
imp 26747 89
imp 26742 26748
imp 26749 89
imp 26750 89
all 26751
imp 26752 89
imp 26753 89
all 26754
imp 26755 89
imp 26756 89
all 26757
imp 26758 89
imp 26759 89
all 26760
imp 26761 89
imp 26741 26762
imp 26763 89
imp 26737 26764
imp 26765 89
imp 26766 2429
imp 26732 26767
imp 26627 26768
all 26769
all 26770
s 26000
+ 26772 1
= 26773 591
imp 26774 89
all 26775
imp 26776 89
imp 26777 1588
= 592 26000
imp 26779 89
all 26780
imp 26781 89
= 2061 26011
+ 8890 3269
s 26784
= 184 26785
imp 26786 89
all 26787
imp 26788 89
imp 26789 795
all 26790
all 26791
s 26267
* 26793 5
s 26794
= 799 26795
imp 26796 89
all 26797
imp 26798 89
* 1 26795
+ 26800 394
= 17 26801
imp 26802 89
all 26803
imp 26804 89
imp 26805 89
imp 26799 26806
imp 26807 89
imp 26808 89
imp 26792 26809
imp 26810 89
imp 26811 89
imp 770 26812
imp 26813 89
imp 26814 89
all 26815
imp 26816 89
imp 26817 89
all 26818
imp 26819 89
imp 26820 2407
imp 26821 89
imp 26822 89
imp 26783 26823
imp 26824 89
imp 26825 89
all 26826
imp 26827 89
imp 26828 89
all 26829
imp 26830 89
imp 26831 89
all 26832
imp 26833 89
imp 26834 89
all 26835
imp 26836 89
imp 26782 26837
imp 26838 89
imp 26778 26839
imp 26840 89
+ 26000 1
= 26842 142
imp 26843 89
all 26844
imp 26845 89
imp 26846 1332
= 143 25029
imp 26848 89
all 26849
imp 26850 89
= 1718 3793
= 184 26784
imp 26853 89
all 26854
imp 26855 89
imp 26856 795
all 26857
all 26858
* 26267 5
s 26860
= 799 26861
imp 26862 89
all 26863
imp 26864 89
* 1 26861
+ 26866 394
= 17 26867
imp 26868 89
all 26869
imp 26870 89
imp 26871 89
imp 26865 26872
imp 26873 89
imp 26874 89
imp 26859 26875
imp 26876 89
imp 26877 89
imp 770 26878
imp 26879 89
imp 26880 89
all 26881
imp 26882 89
imp 26883 89
all 26884
imp 26885 89
imp 26886 1770
imp 26887 89
imp 26888 89
imp 26852 26889
imp 26890 89
imp 26891 89
all 26892
imp 26893 89
imp 26894 89
all 26895
imp 26896 89
imp 26897 89
all 26898
imp 26899 89
imp 26900 89
all 26901
imp 26902 89
imp 26851 26903
imp 26904 89
imp 26847 26905
imp 26906 89
= 26842 591
imp 26908 89
all 26909
imp 26910 89
imp 26911 206
= 592 25029
imp 26913 89
all 26914
imp 26915 89
= 2061 3793
imp 26886 2100
imp 26918 89
imp 26919 89
imp 26917 26920
imp 26921 89
imp 26922 89
all 26923
imp 26924 89
imp 26925 89
all 26926
imp 26927 89
imp 26928 89
all 26929
imp 26930 89
imp 26931 89
all 26932
imp 26933 89
imp 26916 26934
imp 26935 89
imp 26912 26936
imp 26937 89
imp 26938 2429
imp 26907 26939
imp 26841 26940
all 26941
all 26942
all 26943
+ 5743 542
spec 2436 3771 5350
spec 26944 26945 26946
spec 26771 800 26947
spec 26514 394 26948
spec 26246 142 26949
= 25986 5
imp 26951 89
all 26952
imp 26953 89
imp 26954 15007
= 8 24925
imp 26956 89
all 26957
imp 26958 89
= 1912 26000
imp 1961 15096
imp 26961 89
imp 26962 89
imp 26039 26963
imp 26964 89
imp 26965 89
imp 26960 26966
imp 26967 89
imp 26968 89
all 26969
imp 26970 89
imp 26971 89
all 26972
imp 26973 89
imp 26974 89
all 26975
imp 26976 89
imp 26977 89
all 26978
imp 26979 89
imp 26959 26980
imp 26981 89
imp 26955 26982
imp 26983 89
s 26945
* 1220 1835
+ 26986 0
= 26987 1
+ 5743 1257
+ 1649 1220
= 26990 1
+ 5743 872
+ 1649 1197
= 26993 1
* 829 1257
+ 542 26995
+ 51 26996
= 1 25728
= 25728 1
+ 26996 51
* 771 1220
+ 549 27001
+ 27002 51
= 27003 1
+ 51 26995
+ 542 27005
+ 549 246
+ 51 5915
= 27007 27008
+ 720 8
+ 5 6181
= 27010 27011
all 27012
spec 34 542 5350
spec 27013 51 27014
spec 27009 26995 27015
+ 26995 51
+ 542 27017
+ 27001 51
+ 549 27019
= 27020 5915
+ 27001 1
+ 1 27001
= 27022 27023
spec 15 26995 5350
spec 27024 51 27025
refl 27018
law 27027
subst 27021 27017 27005 27026 27028
+ 27002 1
+ 549 27022
= 27030 27031
+ 720 5
+ 27033 1
= 27034 27010
all 27035
spec 23 542 5350
spec 27036 26995 27037
spec 27032 51 27038
subst 27004 27018 27006 27029 27039
subst 27004 27006 26997 27016 27040
s 26996
= 1 27003
+ 26996 0
s 27044
+ 27002 0
s 27046
= 27047 208
add0 26996
law 27049
refl 27045
law 27051
subst 27048 27044 26996 27050 27052
addS 26996 0
law 27054
subst 27004 27045 27042 27053 27055
refl 27000
law 27057
subst 27043 27000 27042 27056 27058
= 25728 208
= 25727 1
+ 26995 542
spec 27024 542 27025
+ 1 549
= 25727 27064
spec 15707 829 15708
refl 26945
law 27067
subst 27065 5743 26995 27066 27068
subst 27061 27062 26996 27063 27069
refl 26985
law 27071
subst 27060 26945 26996 27070 27072
subst 26999 27042 27000 27059 27073
subst 26999 27000 26997 27041 27074
subst 26998 26985 26997 27075 27072
+ 26995 15722
+ 27001 19563
= 27078 1
+ 51 27062
+ 27001 549
+ 51 27081
= 27082 246
refl 27080
law 27084
subst 27083 27062 26996 27063 27085
+ 27001 246
+ 51 27022
= 27087 27088
* 1257 1249
+ 27090 8
+ 27090 1
+ 5 27092
= 27091 27093
all 27094
spec 34 26995 5350
spec 27095 51 27096
spec 27089 542 27097
subst 27079 27080 26997 27086 27098
+ 26995 872
+ 27001 1197
= 27101 27022
= 1197 1
= 5915 27064
spec 15 542 5350
spec 27104 51 27105
= 1 19590
= 19590 1
= 19598 208
add0 542
law 27110
refl 15759
law 27112
subst 27109 15758 542 27111 27113
addS 542 0
law 27115
subst 27108 15759 872 27114 27116
refl 15753
law 27118
subst 27107 15753 872 27117 27119
subst 27103 15753 15722 27106 27120
refl 27100
law 27122
subst 27102 872 15722 27121 27123
+ 1 1197
= 26993 27125
refl 26992
law 27127
subst 27126 5743 26995 27066 27128
subst 26994 27100 27077 27124 27129
subst 26994 27077 26997 27099 27130
subst 26994 26997 26985 27076 27131
+ 1649 1
= 26990 27133
refl 26989
law 27135
subst 27134 1257 872 5350 27136
subst 26991 26992 26985 27132 27137
+ 26995 1257
= 1 26990
= 26990 15792
subst 27141 5743 26995 27066 27136
subst 27140 26989 27139 27142 27136
+ 27139 0
add0 27139
law 27145
= 26987 15799
= 26986 1
* 1257 15804
* 1220 16044
= 27150 1
+ 1257 26995
spec 15809 26995 15810
+ 15812 5743
+ 15814 1649
= 27155 1
+ 1257 5743
+ 1220 1649
= 27158 15808
refl 27157
law 27160
subst 27159 5743 26995 27066 27161
+ 1 1649
= 27155 27163
refl 27154
law 27165
subst 27164 15812 1257 15825 27166
subst 27156 27157 27152 27162 27167
spec 15832 829 15838
subst 27151 27154 27152 27168 27169
subst 27151 27152 27139 27153 27170
= 26986 3964
refl 4058
law 27173
subst 27172 1347 15804 16091 27174
subst 27148 27149 27139 27171 27175
refl 4059
law 27177
subst 27147 4058 27139 27176 27178
subst 26988 27144 27139 27146 27179
subst 26988 27139 26989 27143 27180
subst 26988 26989 26985 27138 27181
= 7 4050
imp 27183 89
all 27184
imp 27185 89
imp 27186 15007
+ 4050 1
= 27188 5
imp 27189 89
all 27190
imp 27191 89
+ 25115 127
= 27193 142
* 7677 8073
+ 27195 0
= 184 27196
imp 27197 89
all 27198
imp 27199 89
imp 27200 795
all 27201
all 27202
* 3259 3382
+ 27204 0
s 27205
* 27206 5
s 27207
= 592 27208
imp 27209 89
all 27210
imp 27211 89
* 1 27208
+ 27213 142
= 17 27214
imp 27215 89
all 27216
imp 27217 89
imp 27218 89
imp 27212 27219
imp 27220 89
imp 27221 89
imp 27203 27222
imp 27223 89
imp 27224 89
imp 770 27225
imp 27226 89
imp 27227 89
all 27228
imp 27229 89
imp 27230 89
all 27231
imp 27232 89
imp 27233 15096
imp 27234 89
imp 27235 89
imp 1513 27236
imp 27237 89
imp 27238 89
imp 27194 27239
imp 27240 89
imp 27241 89
all 27242
imp 27243 89
imp 27244 89
all 27245
imp 27246 89
imp 27247 89
all 27248
imp 27249 89
imp 27250 89
all 27251
imp 27252 89
imp 27192 27253
imp 27254 89
imp 27187 27255
imp 27256 89
= 3492 1
+ 3770 1257
+ 3235 1220
= 27260 1
+ 3770 872
+ 3235 1197
= 27263 1
+ 542 15959
+ 51 27265
= 1 25725
= 25725 1
+ 27265 51
+ 549 15965
+ 27270 51
= 27271 1
+ 542 15969
spec 27009 15959 27015
+ 542 15983
+ 549 15985
= 27276 5915
refl 27275
law 27278
subst 27277 15983 15969 15992 27279
+ 27270 1
+ 549 15988
= 27281 27282
spec 27036 15959 27037
spec 27283 51 27284
subst 27272 27275 27273 27280 27285
subst 27272 27273 27266 27274 27286
s 27265
= 1 27271
+ 27265 0
s 27290
+ 27270 0
s 27292
= 27293 208
add0 27265
law 27295
refl 27291
law 27297
subst 27294 27290 27265 27296 27298
addS 27265 0
law 27300
subst 27272 27291 27288 27299 27301
refl 27269
law 27303
subst 27289 27269 27288 27302 27304
= 25725 208
= 25191 1
+ 15959 542
spec 15990 542 15991
= 25191 27064
refl 3771
law 27311
subst 27310 3770 15959 16032 27312
subst 27307 27308 27265 27309 27313
refl 3772
law 27315
subst 27306 3771 27265 27314 27316
subst 27268 27288 27269 27305 27317
subst 27268 27269 27266 27287 27318
subst 27267 3772 27266 27319 27316
+ 15959 15722
+ 15965 19563
= 27322 1
+ 51 27308
+ 15965 549
+ 51 27325
= 27326 246
refl 27324
law 27328
subst 27327 27308 27265 27309 27329
spec 16056 542 16064
subst 27323 27324 27266 27330 27331
+ 15959 872
+ 15965 1197
= 27334 15988
refl 27333
law 27336
subst 27335 872 15722 27121 27337
= 27263 27125
refl 27262
law 27340
subst 27339 3770 15959 16032 27341
subst 27264 27333 27321 27338 27342
subst 27264 27321 27266 27332 27343
subst 27264 27266 3772 27320 27344
+ 3235 1
= 27260 27346
refl 27259
law 27348
subst 27347 1257 872 5350 27349
subst 27261 27262 3772 27345 27350
+ 15959 1257
= 1 27260
= 27260 15792
subst 27354 3770 15959 16032 27349
subst 27353 27259 27352 27355 27349
+ 27352 0
add0 27352
law 27358
= 3492 15799
= 3491 1
* 1257 16044
+ 51 1257
* 1220 27363
= 27364 1
+ 1257 15959
spec 15809 15959 15810
+ 15812 3770
+ 15814 3235
= 27369 1
+ 1257 3770
+ 1220 3235
= 27372 15808
refl 27371
law 27374
subst 27373 3770 15959 16032 27375
+ 1 3235
= 27369 27377
refl 27368
law 27379
subst 27378 15812 1257 15825 27380
subst 27370 27371 27366 27376 27381
spec 15832 771 15838
subst 27365 27368 27366 27382 27383
subst 27365 27366 27352 27367 27384
= 3491 3964
= 1258 1
+ 1 1257
= 15976 27388
spec 15 771 5350
spec 27389 51 27390
+ 1257 51
= 1 27392
= 27392 1
+ 1257 0
s 27395
= 27396 208
add0 771
law 27398
refl 16078
law 27400
subst 27397 16077 771 27399 27401
addS 771 0
law 27403
subst 27394 16078 1835 27402 27404
refl 16074
law 27406
subst 27393 16074 1835 27405 27407
subst 27387 16074 16044 27391 27408
refl 4019
law 27410
subst 27386 1835 16044 27409 27411
subst 27361 27362 27352 27385 27412
refl 4020
law 27414
subst 27360 4019 27352 27413 27415
subst 27258 27357 27352 27359 27416
subst 27258 27352 27259 27356 27417
subst 27258 27259 3772 27351 27418
subst 27257 4020 3772 27419 5350
subst 26984 4059 26985 27182 27420
mp 25984 26950 27421
mp 25912 27422 5350
= 26104 5
imp 27424 89
all 27425
imp 27426 89
imp 27427 8635
= 8 24924
imp 27429 89
all 27430
imp 27431 89
= 1912 25029
imp 1961 8723
imp 27434 89
imp 27435 89
imp 26150 27436
imp 27437 89
imp 27438 89
imp 27433 27439
imp 27440 89
imp 27441 89
all 27442
imp 27443 89
imp 27444 89
all 27445
imp 27446 89
imp 27447 89
all 27448
imp 27449 89
imp 27450 89
all 27451
imp 27452 89
imp 27432 27453
imp 27454 89
imp 27428 27455
imp 27456 89
imp 27186 8635
imp 27233 8723
imp 27459 89
imp 27460 89
imp 1513 27461
imp 27462 89
imp 27463 89
imp 27194 27464
imp 27465 89
imp 27466 89
all 27467
imp 27468 89
imp 27469 89
all 27470
imp 27471 89
imp 27472 89
all 27473
imp 27474 89
imp 27475 89
all 27476
imp 27477 89
imp 27192 27478
imp 27479 89
imp 27458 27480
imp 27481 89
subst 27482 3771 3771 27312 5350
subst 27457 4059 26985 27182 27483
mp 25842 27423 27484
mp 14198 25724 27485
= 3724 1
* 51 720
= 27488 1
= 18 1
+ 756 55
* 51 17
+ 27492 756
= 27493 1
+ 163 55
+ 161 756
+ 161 64
= 27496 27497
imp 12576 1476
imp 1248 1546
imp 27500 89
imp 27501 89
imp 12582 27502
imp 27503 89
imp 27504 89
all 27505
imp 27506 89
imp 27507 89
all 27508
imp 27509 89
imp 27510 89
all 27511
imp 27512 89
imp 27513 89
all 27514
imp 27515 89
imp 12581 27516
imp 27517 89
imp 27499 27518
imp 27519 89
imp 12576 1588
imp 1248 11176
imp 27522 89
imp 27523 89
imp 12582 27524
imp 27525 89
imp 27526 89
all 27527
imp 27528 89
imp 27529 89
all 27530
imp 27531 89
imp 27532 89
all 27533
imp 27534 89
imp 27535 89
all 27536
imp 27537 89
imp 12581 27538
imp 27539 89
imp 27521 27540
imp 27541 89
imp 12785 2800
imp 5889 11402
imp 27544 89
imp 27545 89
imp 12791 27546
imp 27547 89
imp 27548 89
all 27549
imp 27550 89
imp 27551 89
all 27552
imp 27553 89
imp 27554 89
all 27555
imp 27556 89
imp 27557 89
all 27558
imp 27559 89
imp 12790 27560
imp 27561 89
imp 27543 27562
imp 27563 89
imp 12812 24197
imp 27564 27565
imp 12923 1332
imp 6151 4124
imp 27568 89
imp 27569 89
imp 12929 27570
imp 27571 89
imp 27572 89
all 27573
imp 27574 89
imp 27575 89
all 27576
imp 27577 89
imp 27578 89
all 27579
imp 27580 89
imp 27581 89
all 27582
imp 27583 89
imp 12928 27584
imp 27585 89
imp 27567 27586
imp 27587 89
imp 12950 119
imp 27588 27589
all 27590
= 4920 127
imp 27592 89
all 27593
imp 27594 89
imp 27595 1332
= 128 829
imp 27597 89
all 27598
imp 27599 89
= 1338 1220
imp 5039 1407
imp 27602 89
imp 27603 89
imp 27601 27604
imp 27605 89
imp 27606 89
all 27607
imp 27608 89
imp 27609 89
all 27610
imp 27611 89
imp 27612 89
all 27613
imp 27614 89
imp 27615 89
all 27616
imp 27617 89
imp 27600 27618
imp 27619 89
imp 27596 27620
imp 27621 89
imp 27595 206
imp 5039 1432
imp 27624 89
imp 27625 89
imp 27601 27626
imp 27627 89
imp 27628 89
all 27629
imp 27630 89
imp 27631 89
all 27632
imp 27633 89
imp 27634 89
all 27635
imp 27636 89
imp 27637 89
all 27638
imp 27639 89
imp 27600 27640
imp 27641 89
imp 27623 27642
imp 27643 89
imp 27644 119
imp 27622 27645
all 27646
all 27647
spec 1458 542 5350
spec 27648 0 27649
spec 27591 17 27650
spec 27566 51 27651
mp 27542 27652 5350
spec 1567 542 5350
mp 27520 27653 27654
subst 2573 17 51 27655 16505
refl 27495
law 27657
subst 27498 51 17 27656 27658
* 1 17
+ 27660 756
= 27493 27661
= 1198 549
imp 27663 89
all 27664
imp 27665 89
imp 27666 1476
= 5915 549
imp 27668 89
all 27669
imp 27670 89
= 5920 829
imp 5945 1543
imp 27673 89
imp 27674 89
imp 1248 27675
imp 27676 89
imp 27677 89
imp 27672 27678
imp 27679 89
imp 27680 89
all 27681
imp 27682 89
imp 27683 89
all 27684
imp 27685 89
imp 27686 89
all 27687
imp 27688 89
imp 27689 89
all 27690
imp 27691 89
imp 27671 27692
imp 27693 89
imp 27667 27694
imp 27695 89
imp 27666 2800
imp 1248 16848
imp 27698 89
imp 27699 89
imp 27672 27700
imp 27701 89
imp 27702 89
all 27703
imp 27704 89
imp 27705 89
all 27706
imp 27707 89
imp 27708 89
all 27709
imp 27710 89
imp 27711 89
all 27712
imp 27713 89
imp 27671 27714
imp 27715 89
imp 27697 27716
imp 27717 89
= 5719 720
imp 27719 89
all 27720
imp 27721 89
imp 27722 1203
= 6181 720
imp 27724 89
all 27725
imp 27726 89
= 6186 771
imp 6211 1291
imp 27729 89
imp 27730 89
imp 5889 27731
imp 27732 89
imp 27733 89
imp 27728 27734
imp 27735 89
imp 27736 89
all 27737
imp 27738 89
imp 27739 89
all 27740
imp 27741 89
imp 27742 89
all 27743
imp 27744 89
imp 27745 89
all 27746
imp 27747 89
imp 27727 27748
imp 27749 89
imp 27723 27750
imp 27751 89
imp 27722 206
imp 5889 6214
imp 27754 89
imp 27755 89
imp 27728 27756
imp 27757 89
imp 27758 89
all 27759
imp 27760 89
imp 27761 89
all 27762
imp 27763 89
imp 27764 89
all 27765
imp 27766 89
imp 27767 89
all 27768
imp 27769 89
imp 27727 27770
imp 27771 89
imp 27753 27772
imp 27773 89
= 142 1
imp 27774 27775
imp 27752 27776
= 5987 800
imp 27778 89
all 27779
imp 27780 89
imp 27781 1332
= 6379 800
imp 27783 89
all 27784
imp 27785 89
= 6384 1257
imp 6151 17124
imp 27788 89
imp 27789 89
imp 27787 27790
imp 27791 89
imp 27792 89
all 27793
imp 27794 89
imp 27795 89
all 27796
imp 27797 89
imp 27798 89
all 27799
imp 27800 89
imp 27801 89
all 27802
imp 27803 89
imp 27786 27804
imp 27805 89
imp 27782 27806
imp 27807 89
imp 27781 206
imp 6151 6412
imp 27810 89
imp 27811 89
imp 27787 27812
imp 27813 89
imp 27814 89
all 27815
imp 27816 89
imp 27817 89
all 27818
imp 27819 89
imp 27820 89
all 27821
imp 27822 89
imp 27823 89
all 27824
imp 27825 89
imp 27786 27826
imp 27827 89
imp 27809 27828
imp 27829 89
imp 27830 119
imp 27808 27831
all 27832
spec 27648 542 27649
spec 27833 127 27834
spec 27777 51 27835
mp 27718 27836 5350
spec 2229 542 5350
mp 27696 27837 27838
refl 127
law 27840
subst 6950 127 51 27839 27841
refl 27491
law 27843
subst 27662 51 127 27842 27844
subst 27494 27495 14199 27659 27845
= 1 27493
+ 5 55
+ 17 756
= 27849 25
spec 56 1 5350
refl 27848
law 27852
subst 27850 55 1 27851 27853
+ 1 756
= 27493 27855
spec 56 5 5350
subst 27856 756 5 27857 27844
subst 27494 27848 8 27854 27858
subst 27494 8 13 19896 27859
subst 27847 27491 13 27860 27844
subst 27490 13 27491 27861 19896
subst 27490 27491 14199 27846 27862
= 3364 771
imp 27864 89
all 27865
imp 27866 89
imp 27867 1332
= 15972 1257
imp 27869 89
all 27870
imp 27871 89
= 16879 1212
imp 3409 20207
imp 27874 89
imp 27875 89
imp 27873 27876
imp 27877 89
imp 27878 89
all 27879
imp 27880 89
imp 27881 89
all 27882
imp 27883 89
imp 27884 89
all 27885
imp 27886 89
imp 27887 89
all 27888
imp 27889 89
imp 27872 27890
imp 27891 89
imp 27868 27892
imp 27893 89
= 10081 1835
imp 27895 89
all 27896
imp 27897 89
imp 27898 16553
= 3895 1258
imp 27900 89
all 27901
imp 27902 89
= 17565 5371
imp 17590 16560
imp 27905 89
imp 27906 89
imp 10246 27907
imp 27908 89
imp 27909 89
imp 27904 27910
imp 27911 89
imp 27912 89
all 27913
imp 27914 89
imp 27915 89
all 27916
imp 27917 89
imp 27918 89
all 27919
imp 27920 89
imp 27921 89
all 27922
imp 27923 89
imp 27903 27924
imp 27925 89
imp 27899 27926
imp 27927 89
= 16644 1258
imp 27929 89
all 27930
imp 27931 89
imp 27932 14698
= 3364 1221
imp 27934 89
all 27935
imp 27936 89
= 17698 5012
imp 17723 14745
imp 27939 89
imp 27940 89
imp 16689 27941
imp 27942 89
imp 27943 89
imp 27938 27944
imp 27945 89
imp 27946 89
all 27947
imp 27948 89
imp 27949 89
all 27950
imp 27951 89
imp 27952 89
all 27953
imp 27954 89
imp 27955 89
all 27956
imp 27957 89
imp 27937 27958
imp 27959 89
imp 27933 27960
imp 27961 89
= 7809 1257
imp 27963 89
all 27964
imp 27965 89
imp 27966 1588
= 15976 1220
imp 27968 89
all 27969
imp 27970 89
= 17020 3251
imp 17045 1684
imp 27973 89
imp 27974 89
imp 7854 27975
imp 27976 89
imp 27977 89
imp 27972 27978
imp 27979 89
imp 27980 89
all 27981
imp 27982 89
imp 27983 89
all 27984
imp 27985 89
imp 27986 89
all 27987
imp 27988 89
imp 27989 89
all 27990
imp 27991 89
imp 27971 27992
imp 27993 89
imp 27967 27994
imp 27995 89
= 7809 1258
imp 27997 89
all 27998
imp 27999 89
imp 28000 206
= 3364 1220
imp 28002 89
all 28003
imp 28004 89
= 17698 3251
imp 7854 17726
imp 28007 89
imp 28008 89
imp 28006 28009
imp 28010 89
imp 28011 89
all 28012
imp 28013 89
imp 28014 89
all 28015
imp 28016 89
imp 28017 89
all 28018
imp 28019 89
imp 28020 89
all 28021
imp 28022 89
imp 28005 28023
imp 28024 89
imp 28001 28025
imp 28026 89
= 720 25
imp 28027 28028
imp 27996 28029
imp 27962 28030
= 16736 1221
imp 28032 89
all 28033
imp 28034 89
imp 28035 14778
= 7809 3481
imp 28037 89
all 28038
imp 28039 89
= 17867 3913
imp 17892 14868
imp 28042 89
imp 28043 89
imp 16781 28044
imp 28045 89
imp 28046 89
imp 28041 28047
imp 28048 89
imp 28049 89
all 28050
imp 28051 89
imp 28052 89
all 28053
imp 28054 89
imp 28055 89
all 28056
imp 28057 89
imp 28058 89
all 28059
imp 28060 89
imp 28040 28061
imp 28062 89
imp 28036 28063
imp 28064 89
= 8055 1220
imp 28066 89
all 28067
imp 28068 89
imp 28069 1332
= 15808 1249
imp 28071 89
all 28072
imp 28073 89
= 17155 3801
imp 17180 1404
imp 28076 89
imp 28077 89
imp 8100 28078
imp 28079 89
imp 28080 89
imp 28075 28081
imp 28082 89
imp 28083 89
all 28084
imp 28085 89
imp 28086 89
all 28087
imp 28088 89
imp 28089 89
all 28090
imp 28091 89
imp 28092 89
all 28093
imp 28094 89
imp 28074 28095
imp 28096 89
imp 28070 28097
imp 28098 89
= 8055 1221
imp 28100 89
all 28101
imp 28102 89
imp 28103 206
= 7809 1249
imp 28105 89
all 28106
imp 28107 89
= 17867 3801
imp 8100 17895
imp 28110 89
imp 28111 89
imp 28109 28112
imp 28113 89
imp 28114 89
all 28115
imp 28116 89
imp 28117 89
all 28118
imp 28119 89
imp 28120 89
all 28121
imp 28122 89
imp 28123 89
all 28124
imp 28125 89
imp 28108 28126
imp 28127 89
imp 28104 28128
imp 28129 89
= 800 8
imp 28130 28131
imp 28099 28132
imp 28065 28133
all 28134
+ 8765 1
= 28136 3481
imp 28137 89
all 28138
imp 28139 89
imp 28140 1588
= 8055 5371
imp 28142 89
all 28143
imp 28144 89
= 18005 3382
= 184 9509
imp 28147 89
all 28148
imp 28149 89
imp 28150 795
all 28151
all 28152
s 8547
* 28154 5
s 28155
= 799 28156
imp 28157 89
all 28158
imp 28159 89
* 1 28156
+ 28161 394
= 17 28162
imp 28163 89
all 28164
imp 28165 89
imp 28166 89
imp 28160 28167
imp 28168 89
imp 28169 89
imp 28153 28170
imp 28171 89
imp 28172 89
imp 770 28173
imp 28174 89
imp 28175 89
all 28176
imp 28177 89
imp 28178 89
all 28179
imp 28180 89
imp 18030 1684
imp 28182 89
imp 28183 89
imp 28181 28184
imp 28185 89
imp 28186 89
imp 28146 28187
imp 28188 89
imp 28189 89
all 28190
imp 28191 89
imp 28192 89
all 28193
imp 28194 89
imp 28195 89
all 28196
imp 28197 89
imp 28198 89
all 28199
imp 28200 89
imp 28145 28201
imp 28202 89
imp 28141 28203
imp 28204 89
= 8529 1249
imp 28206 89
all 28207
imp 28208 89
imp 28209 1332
= 17293 1212
imp 28211 89
all 28212
imp 28213 89
= 17298 3270
imp 17323 1404
imp 28216 89
imp 28217 89
imp 8574 28218
imp 28219 89
imp 28220 89
imp 28215 28221
imp 28222 89
imp 28223 89
all 28224
imp 28225 89
imp 28226 89
all 28227
imp 28228 89
imp 28229 89
all 28230
imp 28231 89
imp 28232 89
all 28233
imp 28234 89
imp 28214 28235
imp 28236 89
imp 28210 28237
imp 28238 89
= 8529 3481
imp 28240 89
all 28241
imp 28242 89
imp 28243 206
= 8055 1212
imp 28245 89
all 28246
imp 28247 89
= 18005 3270
imp 8574 18033
imp 28250 89
imp 28251 89
imp 28249 28252
imp 28253 89
imp 28254 89
all 28255
imp 28256 89
imp 28257 89
all 28258
imp 28259 89
imp 28260 89
all 28261
imp 28262 89
imp 28263 89
all 28264
imp 28265 89
imp 28248 28266
imp 28267 89
imp 28244 28268
imp 28269 89
imp 28270 2429
imp 28239 28271
imp 28205 28272
all 28273
all 28274
+ 9246 1
= 28276 591
imp 28277 89
all 28278
imp 28279 89
imp 28280 1588
= 592 5012
imp 28282 89
all 28283
imp 28284 89
= 2061 7827
= 184 10011
imp 28287 89
all 28288
imp 28289 89
imp 28290 795
all 28291
all 28292
s 9039
* 28294 5
s 28295
= 799 28296
imp 28297 89
all 28298
imp 28299 89
* 1 28296
+ 28301 394
= 17 28302
imp 28303 89
all 28304
imp 28305 89
imp 28306 89
imp 28300 28307
imp 28308 89
imp 28309 89
imp 28293 28310
imp 28311 89
imp 28312 89
imp 770 28313
imp 28314 89
imp 28315 89
all 28316
imp 28317 89
imp 28318 89
all 28319
imp 28320 89
imp 28321 2407
imp 28322 89
imp 28323 89
imp 28286 28324
imp 28325 89
imp 28326 89
all 28327
imp 28328 89
imp 28329 89
all 28330
imp 28331 89
imp 28332 89
all 28333
imp 28334 89
imp 28335 89
all 28336
imp 28337 89
imp 28285 28338
imp 28339 89
imp 28281 28340
imp 28341 89
= 9021 591
imp 28343 89
all 28344
imp 28345 89
imp 28346 206
= 2061 3269
imp 9066 2100
imp 28349 89
imp 28350 89
imp 28348 28351
imp 28352 89
imp 28353 89
all 28354
imp 28355 89
imp 28356 89
all 28357
imp 28358 89
imp 28359 89
all 28360
imp 28361 89
imp 28362 89
all 28363
imp 28364 89
imp 8378 28365
imp 28366 89
imp 28347 28367
imp 28368 89
imp 28369 2429
imp 9490 28370
imp 28342 28371
all 28372
all 28373
all 28374
spec 2436 771 5350
spec 28375 829 28376
spec 28275 549 28377
spec 28135 5 28378
spec 28031 1 28379
mp 27928 28380 5350
mp 27894 28381 5350
mp 25491 28382 5350
subst 16641 8 14199 27863 28383
spec 56 549 5350
subst 27489 549 14199 28384 28385
* 1 720
= 3724 28387
imp 4115 1476
imp 1827 1546
imp 28390 89
imp 28391 89
imp 4121 28392
imp 28393 89
imp 28394 89
all 28395
imp 28396 89
imp 28397 89
all 28398
imp 28399 89
imp 28400 89
all 28401
imp 28402 89
imp 28403 89
all 28404
imp 28405 89
imp 4120 28406
imp 28407 89
imp 28389 28408
imp 28409 89
imp 4115 14698
imp 1827 16597
imp 28412 89
imp 28413 89
imp 4121 28414
imp 28415 89
imp 28416 89
all 28417
imp 28418 89
imp 28419 89
all 28420
imp 28421 89
imp 28422 89
all 28423
imp 28424 89
imp 28425 89
all 28426
imp 28427 89
imp 4120 28428
imp 28429 89
imp 28411 28430
imp 28431 89
imp 4115 14778
imp 1537 14868
imp 28434 89
imp 28435 89
imp 1827 28436
imp 28437 89
imp 28438 89
imp 4121 28439
imp 28440 89
imp 28441 89
all 28442
imp 28443 89
imp 28444 89
all 28445
imp 28446 89
imp 28447 89
all 28448
imp 28449 89
imp 28450 89
all 28451
imp 28452 89
imp 4120 28453
imp 28454 89
imp 28433 28455
imp 28456 89
imp 4115 206
imp 1827 4353
imp 28459 89
imp 28460 89
imp 4121 28461
imp 28462 89
imp 28463 89
all 28464
imp 28465 89
imp 28466 89
all 28467
imp 28468 89
imp 28469 89
all 28470
imp 28471 89
imp 28472 89
all 28473
imp 28474 89
imp 4120 28475
imp 28476 89
imp 28458 28477
imp 28478 89
= 800 1
imp 28479 28480
imp 28457 28481
imp 28479 119
imp 4145 28483
all 28484
imp 523 1332
= 128 0
imp 28487 89
all 28488
imp 28489 89
= 1338 0
imp 1827 1407
imp 28492 89
imp 28493 89
imp 28491 28494
imp 28495 89
imp 28496 89
all 28497
imp 28498 89
imp 28499 89
all 28500
imp 28501 89
imp 28502 89
all 28503
imp 28504 89
imp 28505 89
all 28506
imp 28507 89
imp 28490 28508
imp 28509 89
imp 28486 28510
imp 28511 89
imp 523 206
imp 1827 1432
imp 28514 89
imp 28515 89
imp 28491 28516
imp 28517 89
imp 28518 89
all 28519
imp 28520 89
imp 28521 89
all 28522
imp 28523 89
imp 28524 89
all 28525
imp 28526 89
imp 28527 89
all 28528
imp 28529 89
imp 28490 28530
imp 28531 89
imp 28513 28532
imp 28533 89
imp 28534 119
imp 28512 28535
all 28536
all 28537
spec 1458 0 5350
spec 28538 0 28539
spec 28485 720 28540
spec 28482 51 28541
mp 28432 28542 5350
spec 1567 0 5350
mp 28410 28543 28544
refl 4392
law 28546
subst 28388 720 51 28545 28547
subst 27487 16169 14199 28386 28548
mp 14200 27486 28549
= 1198 1220
imp 28551 89
all 28552
imp 28553 89
= 5719 1249
imp 28555 89
all 28556
imp 28557 89
imp 27966 206
imp 7854 17048
imp 28560 89
imp 28561 89
imp 27972 28562
imp 28563 89
imp 28564 89
all 28565
imp 28566 89
imp 28567 89
all 28568
imp 28569 89
imp 28570 89
all 28571
imp 28572 89
imp 28573 89
all 28574
imp 28575 89
imp 27971 28576
imp 28577 89
imp 28559 28578
imp 28579 89
+ 25562 7878
= 25515 28581
imp 28582 89
all 28583
imp 28584 89
imp 28585 89
all 28586
imp 28587 89
imp 28580 28588
imp 27752 28589
imp 26208 28590
imp 28558 28591
imp 28558 28592
= 5987 1212
imp 28594 89
all 28595
imp 28596 89
imp 26375 16553
imp 26451 16560
imp 28599 89
imp 28600 89
imp 26417 28601
imp 28602 89
imp 28603 89
imp 26383 28604
imp 28605 89
imp 28606 89
all 28607
imp 28608 89
imp 28609 89
all 28610
imp 28611 89
imp 28612 89
all 28613
imp 28614 89
imp 28615 89
all 28616
imp 28617 89
imp 26381 28618
imp 28619 89
imp 28598 28620
imp 28621 89
imp 28069 206
imp 8100 17183
imp 28624 89
imp 28625 89
imp 28075 28626
imp 28627 89
imp 28628 89
all 28629
imp 28630 89
imp 28631 89
all 28632
imp 28633 89
imp 28634 89
all 28635
imp 28636 89
imp 28637 89
all 28638
imp 28639 89
imp 28074 28640
imp 28641 89
imp 28623 28642
imp 28643 89
= 25539 8125
imp 28645 89
all 28646
imp 28647 89
imp 28648 89
all 28649
imp 28650 89
imp 28644 28651
imp 27808 28652
imp 28622 28653
imp 28597 28654
imp 28597 28655
all 28656
= 4920 3251
imp 28658 89
all 28659
imp 28660 89
imp 26632 1588
imp 26708 1684
imp 28663 89
imp 28664 89
imp 26674 28665
imp 28666 89
imp 28667 89
imp 26640 28668
imp 28669 89
imp 28670 89
all 28671
imp 28672 89
imp 28673 89
all 28674
imp 28675 89
imp 28676 89
all 28677
imp 28678 89
imp 28679 89
all 28680
imp 28681 89
imp 26638 28682
imp 28683 89
imp 28662 28684
imp 28685 89
= 4920 829
imp 28687 89
all 28688
imp 28689 89
imp 28690 1332
= 9772 829
imp 28692 89
all 28693
imp 28694 89
= 9777 1220
imp 5039 20118
imp 28697 89
imp 28698 89
imp 28696 28699
imp 28700 89
imp 28701 89
all 28702
imp 28703 89
imp 28704 89
all 28705
imp 28706 89
imp 28707 89
all 28708
imp 28709 89
imp 28710 89
all 28711
imp 28712 89
imp 28695 28713
imp 28714 89
imp 28691 28715
imp 28716 89
imp 28209 206
imp 8574 17326
imp 28719 89
imp 28720 89
imp 28215 28721
imp 28722 89
imp 28723 89
all 28724
imp 28725 89
imp 28726 89
all 28727
imp 28728 89
imp 28729 89
all 28730
imp 28731 89
imp 28732 89
all 28733
imp 28734 89
imp 28214 28735
imp 28736 89
imp 28718 28737
imp 28738 89
imp 28739 8606
imp 28717 28740
imp 28686 28741
imp 28661 28742
imp 28661 28743
all 28744
all 28745
= 3895 3801
imp 28747 89
all 28748
imp 28749 89
+ 5785 142
= 26842 28751
imp 28752 89
all 28753
imp 28754 89
imp 28755 1588
+ 28751 1
= 28757 25029
imp 28758 89
all 28759
imp 28760 89
+ 22188 549
+ 28762 127
= 28763 3793
* 8889 7923
+ 28765 1257
= 184 28766
imp 28767 89
all 28768
imp 28769 89
imp 28770 795
all 28771
all 28772
+ 26303 829
s 28774
* 28775 5
s 28776
= 592 28777
imp 28778 89
all 28779
imp 28780 89
* 1 28777
+ 28782 142
= 17 28783
imp 28784 89
all 28785
imp 28786 89
imp 28787 89
imp 28781 28788
imp 28789 89
imp 28790 89
imp 28773 28791
imp 28792 89
imp 28793 89
imp 770 28794
imp 28795 89
imp 28796 89
all 28797
imp 28798 89
imp 28799 89
all 28800
imp 28801 89
imp 28802 1684
imp 28803 89
imp 28804 89
imp 26886 28805
imp 28806 89
imp 28807 89
imp 28764 28808
imp 28809 89
imp 28810 89
all 28811
imp 28812 89
imp 28813 89
all 28814
imp 28815 89
imp 28816 89
all 28817
imp 28818 89
imp 28819 89
all 28820
imp 28821 89
imp 28761 28822
imp 28823 89
imp 28756 28824
imp 28825 89
= 9021 1212
imp 28827 89
all 28828
imp 28829 89
imp 28830 206
+ 1212 1
= 28832 3251
imp 28833 89
all 28834
imp 28835 89
+ 3270 127
= 28837 3269
= 592 8549
imp 28839 89
all 28840
imp 28841 89
+ 8554 142
= 17 28843
imp 28844 89
all 28845
imp 28846 89
imp 28847 89
imp 28842 28848
imp 28849 89
imp 28850 89
imp 8546 28851
imp 28852 89
imp 28853 89
imp 770 28854
imp 28855 89
imp 28856 89
all 28857
imp 28858 89
imp 28859 89
all 28860
imp 28861 89
imp 28862 905
imp 28863 89
imp 28864 89
imp 9066 28865
imp 28866 89
imp 28867 89
imp 28838 28868
imp 28869 89
imp 28870 89
all 28871
imp 28872 89
imp 28873 89
all 28874
imp 28875 89
imp 28876 89
all 28877
imp 28878 89
imp 28879 89
all 28880
imp 28881 89
imp 28836 28882
imp 28883 89
imp 28831 28884
imp 28885 89
imp 28886 9098
imp 4742 28887
imp 28826 28888
imp 8870 28889
imp 28750 28890
all 28891
all 28892
all 28893
= 3364 3270
imp 28895 89
all 28896
imp 28897 89
+ 3804 1
= 28899 9344
imp 28900 89
all 28901
imp 28902 89
imp 28903 1588
= 9350 3803
imp 28905 89
all 28906
imp 28907 89
= 9357 25742
+ 9360 3259
= 184 28910
imp 28911 89
all 28912
imp 28913 89
imp 28914 795
all 28915
all 28916
* 26530 5
s 28918
= 799 28919
imp 28920 89
all 28921
imp 28922 89
* 1 28919
+ 28924 394
= 17 28925
imp 28926 89
all 28927
imp 28928 89
imp 28929 89
imp 28923 28930
imp 28931 89
imp 28932 89
imp 28917 28933
imp 28934 89
imp 28935 89
imp 770 28936
imp 28937 89
imp 28938 89
all 28939
imp 28940 89
imp 28941 89
all 28942
imp 28943 89
imp 28944 9438
imp 28945 89
imp 28946 89
imp 28909 28947
imp 28948 89
imp 28949 89
all 28950
imp 28951 89
imp 28952 89
all 28953
imp 28954 89
imp 28955 89
all 28956
imp 28957 89
imp 28958 89
all 28959
imp 28960 89
imp 28908 28961
imp 28962 89
imp 28904 28963
imp 28964 89
imp 7808 9569
imp 28965 28966
imp 9341 28967
imp 28898 28968
all 28969
all 28970
all 28971
all 28972
spec 22375 542 5350
spec 28973 829 28974
spec 28894 542 28975
spec 28746 394 28976
spec 28657 127 28977
spec 28593 5 28978
subst 11794 1257 872 5350 17390
spec 107 872 5350
subst 13517 872 1257 28980 28981
mp 28554 28979 28982
mp 28554 28983 28982
mp 25912 28984 5350
mp 27718 28985 5350
mp 27894 28986 5350
mp 25512 28550 28987
= 25726 26987
imp 28989 89
all 28990
imp 28991 89
imp 28992 1203
+ 26987 1
= 28994 25191
imp 28995 89
all 28996
imp 28997 89
+ 6872 127
= 28999 24916
* 3258 7827
+ 29001 0
= 184 29002
imp 29003 89
all 29004
imp 29005 89
imp 29006 795
all 29007
all 29008
* 3269 3913
+ 29010 0
s 29011
* 29012 5
s 29013
= 592 29014
imp 29015 89
all 29016
imp 29017 89
* 1 29014
+ 29019 142
= 17 29020
imp 29021 89
all 29022
imp 29023 89
imp 29024 89
imp 29018 29025
imp 29026 89
imp 29027 89
imp 29009 29028
imp 29029 89
imp 29030 89
imp 770 29031
imp 29032 89
imp 29033 89
all 29034
imp 29035 89
imp 29036 89
all 29037
imp 29038 89
imp 29039 1291
imp 29040 89
imp 29041 89
imp 25778 29042
imp 29043 89
imp 29044 89
imp 29000 29045
imp 29046 89
imp 29047 89
all 29048
imp 29049 89
imp 29050 89
all 29051
imp 29052 89
imp 29053 89
all 29054
imp 29055 89
imp 29056 89
all 29057
imp 29058 89
imp 28998 29059
imp 29060 89
imp 28993 29061
imp 29062 89
= 26104 4050
imp 29064 89
all 29065
imp 29066 89
imp 29067 8635
= 27188 24924
imp 29069 89
all 29070
imp 29071 89
= 27193 25029
imp 26150 27461
imp 29074 89
imp 29075 89
imp 29073 29076
imp 29077 89
imp 29078 89
all 29079
imp 29080 89
imp 29081 89
all 29082
imp 29083 89
imp 29084 89
all 29085
imp 29086 89
imp 29087 89
all 29088
imp 29089 89
imp 29072 29090
imp 29091 89
imp 29068 29092
imp 29093 89
imp 28027 16936
imp 27564 29095
imp 29094 29096
imp 12059 29097
imp 28558 29098
= 26371 25124
imp 29100 89
all 29101
imp 29102 89
imp 29103 13605
+ 25124 1
= 29105 3790
imp 29106 89
all 29107
imp 29108 89
* 3270 5012
+ 29110 0
+ 29111 127
= 29112 3803
* 7923 8547
+ 29114 0
= 184 29115
imp 29116 89
all 29117
imp 29118 89
imp 29119 795
all 29120
all 29121
s 29002
* 29123 5
s 29124
= 592 29125
imp 29126 89
all 29127
imp 29128 89
* 1 29125
+ 29130 142
= 17 29131
imp 29132 89
all 29133
imp 29134 89
imp 29135 89
imp 29129 29136
imp 29137 89
imp 29138 89
imp 29122 29139
imp 29140 89
imp 29141 89
imp 770 29142
imp 29143 89
imp 29144 89
all 29145
imp 29146 89
imp 29147 89
all 29148
imp 29149 89
imp 29150 16952
imp 29151 89
imp 29152 89
imp 26417 29153
imp 29154 89
imp 29155 89
imp 29113 29156
imp 29157 89
imp 29158 89
all 29159
imp 29160 89
imp 29161 89
all 29162
imp 29163 89
imp 29164 89
all 29165
imp 29166 89
imp 29167 89
all 29168
imp 29169 89
imp 29109 29170
imp 29171 89
imp 29104 29172
imp 29173 89
imp 28130 17076
imp 27588 29175
imp 29174 29176
imp 12327 29177
imp 28597 29178
all 29179
= 26628 6872
imp 29181 89
all 29182
imp 29183 89
imp 29184 1588
+ 6872 1
= 29186 24916
imp 29187 89
all 29188
imp 29189 89
+ 29011 127
= 29191 25750
* 8397 9039
+ 29193 0
= 184 29194
imp 29195 89
all 29196
imp 29197 89
imp 29198 795
all 29199
all 29200
s 27196
* 29202 5
s 29203
= 592 29204
imp 29205 89
all 29206
imp 29207 89
* 1 29204
+ 29209 142
= 17 29210
imp 29211 89
all 29212
imp 29213 89
imp 29214 89
imp 29208 29215
imp 29216 89
imp 29217 89
imp 29201 29218
imp 29219 89
imp 29220 89
imp 770 29221
imp 29222 89
imp 29223 89
all 29224
imp 29225 89
imp 29226 89
all 29227
imp 29228 89
imp 29229 1684
imp 29230 89
imp 29231 89
imp 26674 29232
imp 29233 89
imp 29234 89
imp 29192 29235
imp 29236 89
imp 29237 89
all 29238
imp 29239 89
imp 29240 89
all 29241
imp 29242 89
imp 29243 89
all 29244
imp 29245 89
imp 29246 89
all 29247
imp 29248 89
imp 29190 29249
imp 29250 89
imp 29185 29251
imp 29252 89
imp 13030 1332
imp 5039 4124
imp 29255 89
imp 29256 89
imp 13036 29257
imp 29258 89
imp 29259 89
all 29260
imp 29261 89
imp 29262 89
all 29263
imp 29264 89
imp 29265 89
all 29266
imp 29267 89
imp 29268 89
all 29269
imp 29270 89
imp 13035 29271
imp 29272 89
imp 29254 29273
imp 29274 89
imp 28270 8606
imp 29275 29276
imp 29253 29277
imp 17757 29278
imp 28661 29279
all 29280
all 29281
+ 25114 142
= 26842 29283
imp 29284 89
all 29285
imp 29286 89
imp 29287 1588
+ 29283 1
= 29289 25029
imp 29290 89
all 29291
imp 29292 89
+ 27204 549
+ 29294 127
= 29295 3793
* 8889 9509
+ 29297 1257
= 184 29298
imp 29299 89
all 29300
imp 29301 89
imp 29302 795
all 29303
all 29304
+ 29114 829
s 29306
* 29307 5
s 29308
= 592 29309
imp 29310 89
all 29311
imp 29312 89
* 1 29309
+ 29314 142
= 17 29315
imp 29316 89
all 29317
imp 29318 89
imp 29319 89
imp 29313 29320
imp 29321 89
imp 29322 89
imp 29305 29323
imp 29324 89
imp 29325 89
imp 770 29326
imp 29327 89
imp 29328 89
all 29329
imp 29330 89
imp 29331 89
all 29332
imp 29333 89
imp 29334 1684
imp 29335 89
imp 29336 89
imp 26886 29337
imp 29338 89
imp 29339 89
imp 29296 29340
imp 29341 89
imp 29342 89
all 29343
imp 29344 89
imp 29345 89
all 29346
imp 29347 89
imp 29348 89
all 29349
imp 29350 89
imp 29351 89
all 29352
imp 29353 89
imp 29293 29354
imp 29355 89
imp 29288 29356
imp 29357 89
= 9021 5371
imp 29359 89
all 29360
imp 29361 89
imp 29362 206
= 8529 3251
imp 29364 89
all 29365
imp 29366 89
+ 3382 127
= 29368 3269
= 592 28156
imp 29370 89
all 29371
imp 29372 89
+ 28161 142
= 17 29374
imp 29375 89
all 29376
imp 29377 89
imp 29378 89
imp 29373 29379
imp 29380 89
imp 29381 89
imp 28153 29382
imp 29383 89
imp 29384 89
imp 770 29385
imp 29386 89
imp 29387 89
all 29388
imp 29389 89
imp 29390 89
all 29391
imp 29392 89
imp 29393 905
imp 29394 89
imp 29395 89
imp 9066 29396
imp 29397 89
imp 29398 89
imp 29369 29399
imp 29400 89
imp 29401 89
all 29402
imp 29403 89
imp 29404 89
all 29405
imp 29406 89
imp 29407 89
all 29408
imp 29409 89
imp 29410 89
all 29411
imp 29412 89
imp 29367 29413
imp 29414 89
imp 29363 29415
imp 29416 89
imp 29417 9098
imp 4742 29418
imp 29358 29419
imp 8870 29420
imp 28750 29421
all 29422
all 29423
all 29424
spec 28973 1347 28974
spec 29425 0 29426
spec 29282 142 29427
spec 29180 17 29428
spec 29099 1 29429
mp 28554 29430 28982
mp 11804 29431 5350
mp 29063 29432 5350
mp 27542 29433 5350
mp 25491 29434 5350
mp 14193 28988 29435
mp 25503 5350 29436
intro 29437
gen 29438
mp 25493 25494 29439
intro 29440
dne 29441
mp 25464 5350 29442
intro 29443
gen 29444
mp 25423 25455 29445
intro 29446
dne 29447
mp 25390 5350 29448
intro 29449
gen 29450
mp 25345 25381 29451
intro 29452
dne 29453
mp 25343 5350 29454
intro 29455
gen 29456
mp 25298 25334 29457
intro 29458
dne 29459
mp 25265 5350 29460
intro 29461
gen 29462
mp 25178 25256 29463
intro 29464
dne 29465
mp 25101 5350 29466
intro 29467
gen 29468
mp 25015 25092 29469
intro 29470
dne 29471
mp 24897 5350 29472
intro 29473
gen 29474
mp 24869 24889 29475
intro 29476
dne 29477
intro 29478
intro 29479
intro 29480
intro 29481
intro 29482
intro 29483
intro 29484
gen 29485
gen 29486
gen 29487
gen 29488
gen 29489
gen 29490
mp 4191 24866 29491
intro 29492
+ 771 6434
+ 17 6436
= 29494 29495
imp 29496 89
all 29497
imp 29498 89
imp 29499 89
all 29500
imp 29501 89
= 1 4392
subst 29503 3699 3700 5350 16837
+ 17 6434
+ 4192 2747
+ 29506 6436
= 29505 29507
imp 29508 89
all 29509
imp 29510 89
imp 29511 89
all 29512
imp 29513 89
refl 720
law 29515
subst 11285 720 2165 5350 29516
= 14072 18236
imp 29518 89
all 29519
imp 29520 89
imp 29521 89
all 29522
imp 29523 89
= 8848 29495
imp 29525 89
all 29526
imp 29527 89
imp 29528 89
all 29529
imp 29530 89
+ 14305 6434
+ 4192 17
+ 29533 6436
= 29532 29534
imp 29535 89
all 29536
imp 29537 89
imp 29538 89
all 29539
imp 29540 89
imp 29531 29541
imp 29524 29542
= 14119 18307
imp 29544 89
all 29545
imp 29546 89
imp 29547 89
all 29548
imp 29549 89
+ 127 3962
+ 17 3964
= 29551 29552
imp 29553 89
all 29554
imp 29555 89
imp 29556 89
all 29557
imp 29558 89
+ 1210 3962
+ 3699 17
+ 29561 3964
= 29560 29562
imp 29563 89
all 29564
imp 29565 89
imp 29566 89
all 29567
imp 29568 89
imp 29559 29569
imp 29550 29570
all 29571
+ 142 3433
= 14166 29573
imp 29574 89
all 29575
imp 29576 89
imp 29577 89
all 29578
imp 29579 89
+ 127 3431
+ 17 3433
= 29581 29582
imp 29583 89
all 29584
imp 29585 89
imp 29586 89
all 29587
imp 29588 89
+ 5920 3431
+ 148 3433
= 29590 29591
imp 29592 89
all 29593
imp 29594 89
imp 29595 89
all 29596
imp 29597 89
imp 29589 29598
imp 29580 29599
all 29600
all 29601
+ 394 7876
+ 142 7878
= 29603 29604
imp 29605 89
all 29606
imp 29607 89
imp 29608 89
all 29609
imp 29610 89
+ 127 7876
+ 17 7878
= 29612 29613
imp 29614 89
all 29615
imp 29616 89
imp 29617 89
all 29618
imp 29619 89
+ 752 7876
+ 148 7878
= 29621 29622
imp 29623 89
all 29624
imp 29625 89
imp 29626 89
all 29627
imp 29628 89
imp 29620 29629
imp 29611 29630
all 29631
all 29632
all 29633
spec 2503 800 5350
spec 29634 394 29635
spec 29602 378 29636
spec 29572 142 29637
spec 29543 59 29638
mp 3713 29639 5350
mp 3722 29640 5350
subst 29514 2165 720 29517 29641
subst 29502 3700 3699 29504 29642
intro 29643
intro 29644
intro 29645
intro 29646
gen 29647
gen 29648
gen 29649
gen 29650
gen 29651
gen 29652
gen 29653
gen 29654
gen 29655
gen 29656
mp 3746 29493 29657
intro 29658
+ 3724 17
s 29660
+ 29661 1
= 29662 5732
imp 29663 89
all 29664
imp 29665 89
imp 29666 206
= 5738 29660
imp 29668 89
all 29669
imp 29670 89
+ 3770 394
= 5745 29672
+ 7541 829
= 184 29674
imp 29675 89
all 29676
imp 29677 89
imp 29678 795
all 29679
all 29680
+ 3789 720
s 29682
* 29683 5
s 29684
= 799 29685
imp 29686 89
all 29687
imp 29688 89
* 1 29685
+ 29690 394
= 17 29691
imp 29692 89
all 29693
imp 29694 89
imp 29695 89
imp 29689 29696
imp 29697 89
imp 29698 89
imp 29681 29699
imp 29700 89
imp 29701 89
imp 770 29702
imp 29703 89
imp 29704 89
all 29705
imp 29706 89
imp 29707 89
all 29708
imp 29709 89
imp 5821 905
imp 29711 89
imp 29712 89
imp 29710 29713
imp 29714 89
imp 29715 89
imp 29673 29716
imp 29717 89
imp 29718 89
all 29719
imp 29720 89
imp 29721 89
all 29722
imp 29723 89
imp 29724 89
all 29725
imp 29726 89
imp 29727 89
all 29728
imp 29729 89
imp 29671 29730
imp 29731 89
imp 29667 29732
imp 29733 89
imp 29734 89
all 29735
+ 5092 127
s 29737
+ 29738 1
= 29739 17
imp 29740 89
all 29741
imp 29742 89
imp 29743 206
= 25 29737
imp 29745 89
all 29746
imp 29747 89
= 752 3236
+ 3802 771
= 184 29750
imp 29751 89
all 29752
imp 29753 89
imp 29754 795
all 29755
all 29756
s 3256
* 29758 5
s 29759
= 799 29760
imp 29761 89
all 29762
imp 29763 89
* 1 29760
+ 29765 394
= 17 29766
imp 29767 89
all 29768
imp 29769 89
imp 29770 89
imp 29764 29771
imp 29772 89
imp 29773 89
imp 29757 29774
imp 29775 89
imp 29776 89
imp 770 29777
imp 29778 89
imp 29779 89
all 29780
imp 29781 89
imp 29782 89
all 29783
imp 29784 89
imp 29785 908
imp 29786 89
imp 29787 89
imp 29749 29788
imp 29789 89
imp 29790 89
all 29791
imp 29792 89
imp 29793 89
all 29794
imp 29795 89
imp 29796 89
all 29797
imp 29798 89
imp 29799 89
all 29800
imp 29801 89
imp 29748 29802
imp 29803 89
imp 29744 29804
imp 29805 89
imp 29806 89
all 29807
imp 29808 89
+ 3699 1
spec 2369 29810 5350
spec 29809 1583 29811
= 29739 3476
imp 29813 89
all 29814
imp 29815 89
imp 29816 206
+ 3476 1
= 29818 29737
imp 29819 89
all 29820
imp 29821 89
+ 3529 127
= 29823 3236
+ 6047 5371
= 184 29825
imp 29826 89
all 29827
imp 29828 89
imp 29829 795
all 29830
all 29831
+ 5581 1221
s 29833
* 29834 5
s 29835
= 592 29836
imp 29837 89
all 29838
imp 29839 89
* 1 29836
+ 29841 142
= 17 29842
imp 29843 89
all 29844
imp 29845 89
imp 29846 89
imp 29840 29847
imp 29848 89
imp 29849 89
imp 29832 29850
imp 29851 89
imp 29852 89
imp 770 29853
imp 29854 89
imp 29855 89
all 29856
imp 29857 89
imp 29858 89
all 29859
imp 29860 89
imp 29861 905
imp 29862 89
imp 29863 89
imp 29785 29864
imp 29865 89
imp 29866 89
imp 29824 29867
imp 29868 89
imp 29869 89
all 29870
imp 29871 89
imp 29872 89
all 29873
imp 29874 89
imp 29875 89
all 29876
imp 29877 89
imp 29878 89
all 29879
imp 29880 89
imp 29822 29881
imp 29882 89
imp 29817 29883
imp 29884 89
imp 29885 89
all 29886
+ 4411 142
s 29888
+ 29889 1
= 29890 17
imp 29891 89
all 29892
imp 29893 89
imp 29894 206
= 25 29888
imp 29896 89
all 29897
imp 29898 89
+ 4213 549
= 752 29900
= 184 3272
imp 29902 89
all 29903
imp 29904 89
imp 29905 795
all 29906
all 29907
s 29674
* 29909 5
s 29910
= 799 29911
imp 29912 89
all 29913
imp 29914 89
* 1 29911
+ 29916 394
= 17 29917
imp 29918 89
all 29919
imp 29920 89
imp 29921 89
imp 29915 29922
imp 29923 89
imp 29924 89
imp 29908 29925
imp 29926 89
imp 29927 89
imp 770 29928
imp 29929 89
imp 29930 89
all 29931
imp 29932 89
imp 29933 89
all 29934
imp 29935 89
imp 29936 908
imp 29937 89
imp 29938 89
imp 29901 29939
imp 29940 89
imp 29941 89
all 29942
imp 29943 89
imp 29944 89
all 29945
imp 29946 89
imp 29947 89
all 29948
imp 29949 89
imp 29950 89
all 29951
imp 29952 89
imp 29899 29953
imp 29954 89
imp 29895 29955
imp 29956 89
imp 29957 89
all 29958
imp 29959 89
+ 5525 593
+ 4392 5
spec 2369 29962 5350
spec 29960 29961 29963
imp 4391 206
= 6181 142
imp 29966 89
all 29967
imp 29968 89
= 6186 549
imp 1374 6214
imp 29971 89
imp 29972 89
imp 29970 29973
imp 29974 89
imp 29975 89
all 29976
imp 29977 89
imp 29978 89
all 29979
imp 29980 89
imp 29981 89
all 29982
imp 29983 89
imp 29984 89
all 29985
imp 29986 89
imp 29969 29987
imp 29988 89
imp 29965 29989
imp 29990 89
imp 29991 89
all 29992
spec 25332 542 25333
= 799 801
imp 29995 89
all 29996
imp 29997 89
imp 29998 206
= 5987 394
imp 30000 89
all 30001
imp 30002 89
= 19968 720
imp 2030 20055
imp 30005 89
imp 30006 89
imp 30004 30007
imp 30008 89
imp 30009 89
all 30010
imp 30011 89
imp 30012 89
all 30013
imp 30014 89
imp 30015 89
all 30016
imp 30017 89
imp 30018 89
all 30019
imp 30020 89
imp 30003 30021
imp 30022 89
imp 29999 30023
imp 30024 89
imp 30025 89
all 30026
spec 25379 1197 25380
imp 27867 206
imp 3409 16907
imp 30030 89
imp 30031 89
imp 27873 30032
imp 30033 89
imp 30034 89
all 30035
imp 30036 89
imp 30037 89
all 30038
imp 30039 89
imp 30040 89
all 30041
imp 30042 89
imp 30043 89
all 30044
imp 30045 89
imp 27872 30046
imp 30047 89
imp 30029 30048
imp 30049 89
imp 30050 89
all 30051
spec 14163 800 14164
= 8055 1835
imp 30054 89
all 30055
imp 30056 89
imp 30057 206
= 3895 1249
imp 30059 89
all 30060
imp 30061 89
= 17565 3801
imp 8100 17593
imp 30064 89
imp 30065 89
imp 30063 30066
imp 30067 89
imp 30068 89
all 30069
imp 30070 89
imp 30071 89
all 30072
imp 30073 89
imp 30074 89
all 30075
imp 30076 89
imp 30077 89
all 30078
imp 30079 89
imp 30062 30080
imp 30081 89
imp 30058 30082
imp 30083 89
imp 30084 89
all 30085
= 8529 17
imp 30087 89
all 30088
imp 30089 89
imp 30090 206
= 25 1212
imp 30092 89
all 30093
imp 30094 89
= 752 3270
imp 8574 908
imp 30097 89
imp 30098 89
imp 30096 30099
imp 30100 89
imp 30101 89
all 30102
imp 30103 89
imp 30104 89
all 30105
imp 30106 89
imp 30107 89
all 30108
imp 30109 89
imp 30110 89
all 30111
imp 30112 89
imp 30095 30113
imp 30114 89
imp 30091 30115
imp 30116 89
imp 30117 89
all 30118
imp 30119 89
spec 2369 1257 5350
spec 30120 801 30121
+ 14202 2747
+ 30123 7876
= 30124 14221
imp 30125 89
all 30126
imp 30127 89
imp 30128 89
all 30129
imp 30130 89
+ 30123 7878
= 14220 30132
imp 30133 89
all 30134
imp 30135 89
imp 30136 89
all 30137
imp 30138 89
+ 14238 3704
+ 30140 8124
= 14255 30141
imp 30142 89
all 30143
imp 30144 89
imp 30145 89
all 30146
imp 30147 89
+ 30140 8122
+ 17 8124
= 30149 30150
imp 30151 89
all 30152
imp 30153 89
imp 30154 89
all 30155
imp 30156 89
= 14255 30150
imp 30158 89
all 30159
imp 30160 89
imp 30161 89
all 30162
imp 30163 89
imp 30157 30164
imp 30148 30165
+ 127 8598
= 14290 30167
imp 30168 89
all 30169
imp 30170 89
imp 30171 89
all 30172
imp 30173 89
+ 127 8596
+ 17 8598
= 30175 30176
imp 30177 89
all 30178
imp 30179 89
imp 30180 89
all 30181
imp 30182 89
= 14290 30176
imp 30184 89
all 30185
imp 30186 89
imp 30187 89
all 30188
imp 30189 89
imp 30183 30190
imp 30174 30191
all 30192
+ 163 69
+ 127 9090
= 9089 30195
imp 30196 89
all 30197
imp 30198 89
imp 30199 89
all 30200
imp 30201 89
+ 127 9088
+ 17 9090
= 30203 30204
imp 30205 89
all 30206
imp 30207 89
imp 30208 89
all 30209
imp 30210 89
= 9089 30204
imp 30212 89
all 30213
imp 30214 89
imp 30215 89
all 30216
imp 30217 89
imp 30211 30218
imp 30202 30219
all 30220
all 30221
spec 2402 1220 5350
spec 30222 800 30223
spec 30193 30194 30224
spec 30166 4392 30225
refl 30194
law 30227
+ 17 8122
= 30229 30141
imp 30230 89
all 30231
imp 30232 89
imp 30233 89
all 30234
imp 30235 89
s 29900
+ 30237 1
= 30238 5592
imp 30239 89
all 30240
imp 30241 89
imp 30242 1203
+ 5592 1
= 30244 29900
imp 30245 89
all 30246
imp 30247 89
s 5786
+ 30249 127
= 30250 29674
+ 7678 1212
= 184 30252
imp 30253 89
all 30254
imp 30255 89
imp 30256 795
all 30257
all 30258
+ 3792 1220
s 30260
* 30261 5
s 30262
= 799 30263
imp 30264 89
all 30265
imp 30266 89
* 1 30263
+ 30268 394
= 17 30269
imp 30270 89
all 30271
imp 30272 89
imp 30273 89
imp 30267 30274
imp 30275 89
imp 30276 89
imp 30259 30277
imp 30278 89
imp 30279 89
imp 770 30280
imp 30281 89
imp 30282 89
all 30283
imp 30284 89
imp 30285 89
all 30286
imp 30287 89
+ 26040 3269
s 30289
= 184 30290
imp 30291 89
all 30292
imp 30293 89
imp 30294 795
all 30295
all 30296
+ 22188 3801
s 30298
s 30299
* 30300 5
s 30301
= 592 30302
imp 30303 89
all 30304
imp 30305 89
* 1 30302
+ 30307 142
= 17 30308
imp 30309 89
all 30310
imp 30311 89
imp 30312 89
imp 30306 30313
imp 30314 89
imp 30315 89
imp 30297 30316
imp 30317 89
imp 30318 89
imp 770 30319
imp 30320 89
imp 30321 89
all 30322
imp 30323 89
imp 30324 89
all 30325
imp 30326 89
imp 30327 1291
imp 30328 89
imp 30329 89
imp 30288 30330
imp 30331 89
imp 30332 89
imp 30251 30333
imp 30334 89
imp 30335 89
all 30336
imp 30337 89
imp 30338 89
all 30339
imp 30340 89
imp 30341 89
all 30342
imp 30343 89
imp 30344 89
all 30345
imp 30346 89
imp 30248 30347
imp 30348 89
imp 30243 30349
imp 30350 89
= 30238 5591
imp 30352 89
all 30353
imp 30354 89
imp 30355 8635
+ 5591 1
= 30357 29900
imp 30358 89
all 30359
imp 30360 89
+ 5786 127
= 30362 29674
= 184 30289
imp 30364 89
all 30365
imp 30366 89
imp 30367 795
all 30368
all 30369
* 30299 5
s 30371
= 592 30372
imp 30373 89
all 30374
imp 30375 89
* 1 30372
+ 30377 142
= 17 30378
imp 30379 89
all 30380
imp 30381 89
imp 30382 89
imp 30376 30383
imp 30384 89
imp 30385 89
imp 30370 30386
imp 30387 89
imp 30388 89
imp 770 30389
imp 30390 89
imp 30391 89
all 30392
imp 30393 89
imp 30394 89
all 30395
imp 30396 89
imp 30397 8723
imp 30398 89
imp 30399 89
imp 30288 30400
imp 30401 89
imp 30402 89
imp 30363 30403
imp 30404 89
imp 30405 89
all 30406
imp 30407 89
imp 30408 89
all 30409
imp 30410 89
imp 30411 89
all 30412
imp 30413 89
imp 30414 89
all 30415
imp 30416 89
imp 30361 30417
imp 30418 89
imp 30356 30419
imp 30420 89
s 30237
+ 30422 1
= 30423 5592
imp 30424 89
all 30425
imp 30426 89
imp 30427 14778
= 30244 30237
imp 30429 89
all 30430
imp 30431 89
= 30250 29909
s 30252
= 184 30434
imp 30435 89
all 30436
imp 30437 89
imp 30438 795
all 30439
all 30440
s 30261
* 30442 5
s 30443
= 799 30444
imp 30445 89
all 30446
imp 30447 89
* 1 30444
+ 30449 394
= 17 30450
imp 30451 89
all 30452
imp 30453 89
imp 30454 89
imp 30448 30455
imp 30456 89
imp 30457 89
imp 30441 30458
imp 30459 89
imp 30460 89
imp 770 30461
imp 30462 89
imp 30463 89
all 30464
imp 30465 89
imp 30466 89
all 30467
imp 30468 89
imp 30327 14868
imp 30470 89
imp 30471 89
imp 30469 30472
imp 30473 89
imp 30474 89
imp 30433 30475
imp 30476 89
imp 30477 89
all 30478
imp 30479 89
imp 30480 89
all 30481
imp 30482 89
imp 30483 89
all 30484
imp 30485 89
imp 30486 89
all 30487
imp 30488 89
imp 30432 30489
imp 30490 89
imp 30428 30491
imp 30492 89
s 29683
+ 30494 1
= 30495 5794
imp 30496 89
all 30497
imp 30498 89
imp 30499 15007
+ 5794 1
= 30501 29683
imp 30502 89
all 30503
imp 30504 89
s 6048
+ 30506 127
s 29750
= 30507 30508
+ 7924 3251
s 30510
= 184 30511
imp 30512 89
all 30513
imp 30514 89
imp 30515 795
all 30516
all 30517
s 3261
s 30519
* 30520 5
s 30521
= 799 30522
imp 30523 89
all 30524
imp 30525 89
* 1 30522
+ 30527 394
= 17 30528
imp 30529 89
all 30530
imp 30531 89
imp 30532 89
imp 30526 30533
imp 30534 89
imp 30535 89
imp 30518 30536
imp 30537 89
imp 30538 89
imp 770 30539
imp 30540 89
imp 30541 89
all 30542
imp 30543 89
imp 30544 89
all 30545
imp 30546 89
+ 26303 3259
s 30548
= 184 30549
imp 30550 89
all 30551
imp 30552 89
imp 30553 795
all 30554
all 30555
+ 25779 3270
s 30557
s 30558
* 30559 5
s 30560
= 592 30561
imp 30562 89
all 30563
imp 30564 89
* 1 30561
+ 30566 142
= 17 30567
imp 30568 89
all 30569
imp 30570 89
imp 30571 89
imp 30565 30572
imp 30573 89
imp 30574 89
imp 30556 30575
imp 30576 89
imp 30577 89
imp 770 30578
imp 30579 89
imp 30580 89
all 30581
imp 30582 89
imp 30583 89
all 30584
imp 30585 89
imp 30586 15096
imp 30587 89
imp 30588 89
imp 30547 30589
imp 30590 89
imp 30591 89
imp 30509 30592
imp 30593 89
imp 30594 89
all 30595
imp 30596 89
imp 30597 89
all 30598
imp 30599 89
imp 30600 89
all 30601
imp 30602 89
imp 30603 89
all 30604
imp 30605 89
imp 30505 30606
imp 30607 89
imp 30500 30608
imp 30609 89
+ 29683 1
= 30611 1641
imp 30612 89
all 30613
imp 30614 89
imp 30615 13605
+ 1641 1
= 30617 29682
imp 30618 89
all 30619
imp 30620 89
+ 6048 127
= 30622 29750
= 184 30510
imp 30624 89
all 30625
imp 30626 89
imp 30627 795
all 30628
all 30629
* 30519 5
s 30631
= 799 30632
imp 30633 89
all 30634
imp 30635 89
* 1 30632
+ 30637 394
= 17 30638
imp 30639 89
all 30640
imp 30641 89
imp 30642 89
imp 30636 30643
imp 30644 89
imp 30645 89
imp 30630 30646
imp 30647 89
imp 30648 89
imp 770 30649
imp 30650 89
imp 30651 89
all 30652
imp 30653 89
imp 30654 89
all 30655
imp 30656 89
= 184 30548
imp 30658 89
all 30659
imp 30660 89
imp 30661 795
all 30662
all 30663
* 30558 5
s 30665
= 592 30666
imp 30667 89
all 30668
imp 30669 89
* 1 30666
+ 30671 142
= 17 30672
imp 30673 89
all 30674
imp 30675 89
imp 30676 89
imp 30670 30677
imp 30678 89
imp 30679 89
imp 30664 30680
imp 30681 89
imp 30682 89
imp 770 30683
imp 30684 89
imp 30685 89
all 30686
imp 30687 89
imp 30688 89
all 30689
imp 30690 89
imp 30691 16952
imp 30692 89
imp 30693 89
imp 30657 30694
imp 30695 89
imp 30696 89
imp 30623 30697
imp 30698 89
imp 30699 89
all 30700
imp 30701 89
imp 30702 89
all 30703
imp 30704 89
imp 30705 89
all 30706
imp 30707 89
imp 30708 89
all 30709
imp 30710 89
imp 30621 30711
imp 30712 89
imp 30616 30713
imp 30714 89
= 30611 5794
imp 30716 89
all 30717
imp 30718 89
imp 30719 206
= 30501 29682
imp 30721 89
all 30722
imp 30723 89
= 30507 29750
imp 30586 905
imp 30726 89
imp 30727 89
imp 30657 30728
imp 30729 89
imp 30730 89
imp 30725 30731
imp 30732 89
imp 30733 89
all 30734
imp 30735 89
imp 30736 89
all 30737
imp 30738 89
imp 30739 89
all 30740
imp 30741 89
imp 30742 89
all 30743
imp 30744 89
imp 30724 30745
imp 30746 89
imp 30720 30747
imp 30748 89
imp 30749 26243
imp 30715 30750
imp 30610 30751
s 29758
+ 30753 1
= 30754 6056
imp 30755 89
all 30756
imp 30757 89
imp 30758 26255
+ 6056 1
= 30760 29758
imp 30761 89
all 30762
imp 30763 89
+ 6312 3251
s 30765
+ 30766 127
= 30767 3273
+ 8398 3801
s 30769
= 184 30770
imp 30771 89
all 30772
imp 30773 89
imp 30774 795
all 30775
all 30776
s 30434
* 30778 5
s 30779
= 799 30780
imp 30781 89
all 30782
imp 30783 89
* 1 30780
+ 30785 394
= 17 30786
imp 30787 89
all 30788
imp 30789 89
imp 30790 89
imp 30784 30791
imp 30792 89
imp 30793 89
imp 30777 30794
imp 30795 89
imp 30796 89
imp 770 30797
imp 30798 89
imp 30799 89
all 30800
imp 30801 89
imp 30802 89
all 30803
imp 30804 89
+ 26566 3258
s 30806
= 184 30807
imp 30808 89
all 30809
imp 30810 89
imp 30811 795
all 30812
all 30813
s 30290
* 30815 5
s 30816
= 592 30817
imp 30818 89
all 30819
imp 30820 89
* 1 30817
+ 30822 142
= 17 30823
imp 30824 89
all 30825
imp 30826 89
imp 30827 89
imp 30821 30828
imp 30829 89
imp 30830 89
imp 30814 30831
imp 30832 89
imp 30833 89
imp 770 30834
imp 30835 89
imp 30836 89
all 30837
imp 30838 89
imp 30839 89
all 30840
imp 30841 89
imp 30842 26346
imp 30843 89
imp 30844 89
imp 30805 30845
imp 30846 89
imp 30847 89
imp 30768 30848
imp 30849 89
imp 30850 89
all 30851
imp 30852 89
imp 30853 89
all 30854
imp 30855 89
imp 30856 89
all 30857
imp 30858 89
imp 30859 89
all 30860
imp 30861 89
imp 30764 30862
imp 30863 89
imp 30759 30864
imp 30865 89
+ 29758 1
= 30867 5582
imp 30868 89
all 30869
imp 30870 89
imp 30871 1332
+ 5582 1
= 30873 3256
imp 30874 89
all 30875
imp 30876 89
+ 30765 127
= 30878 3272
= 184 30769
imp 30880 89
all 30881
imp 30882 89
imp 30883 795
all 30884
all 30885
* 30434 5
s 30887
= 799 30888
imp 30889 89
all 30890
imp 30891 89
* 1 30888
+ 30893 394
= 17 30894
imp 30895 89
all 30896
imp 30897 89
imp 30898 89
imp 30892 30899
imp 30900 89
imp 30901 89
imp 30886 30902
imp 30903 89
imp 30904 89
imp 770 30905
imp 30906 89
imp 30907 89
all 30908
imp 30909 89
imp 30910 89
all 30911
imp 30912 89
= 184 30806
imp 30914 89
all 30915
imp 30916 89
imp 30917 795
all 30918
all 30919
* 30290 5
s 30921
= 592 30922
imp 30923 89
all 30924
imp 30925 89
* 1 30922
+ 30927 142
= 17 30928
imp 30929 89
all 30930
imp 30931 89
imp 30932 89
imp 30926 30933
imp 30934 89
imp 30935 89
imp 30920 30936
imp 30937 89
imp 30938 89
imp 770 30939
imp 30940 89
imp 30941 89
all 30942
imp 30943 89
imp 30944 89
all 30945
imp 30946 89
imp 30947 1404
imp 30948 89
imp 30949 89
imp 30913 30950
imp 30951 89
imp 30952 89
imp 30879 30953
imp 30954 89
imp 30955 89
all 30956
imp 30957 89
imp 30958 89
all 30959
imp 30960 89
imp 30961 89
all 30962
imp 30963 89
imp 30964 89
all 30965
imp 30966 89
imp 30877 30967
imp 30968 89
imp 30872 30969
imp 30970 89
= 30867 6056
imp 30972 89
all 30973
imp 30974 89
imp 30975 206
= 30760 3256
imp 30977 89
all 30978
imp 30979 89
= 30767 3272
imp 30842 905
imp 30982 89
imp 30983 89
imp 30913 30984
imp 30985 89
imp 30986 89
imp 30981 30987
imp 30988 89
imp 30989 89
all 30990
imp 30991 89
imp 30992 89
all 30993
imp 30994 89
imp 30995 89
all 30996
imp 30997 89
imp 30998 89
all 30999
imp 31000 89
imp 30980 31001
imp 31002 89
imp 30976 31003
imp 31004 89
imp 31005 26510
imp 30971 31006
imp 30866 31007
all 31008
s 29909
+ 31010 1
= 31011 30249
imp 31012 89
all 31013
imp 31014 89
imp 31015 1588
+ 30249 1
= 31017 29909
imp 31018 89
all 31019
imp 31020 89
+ 30299 127
= 31022 30261
+ 8890 3270
s 31024
= 184 31025
imp 31026 89
all 31027
imp 31028 89
imp 31029 795
all 31030
all 31031
s 30511
* 31033 5
s 31034
= 799 31035
imp 31036 89
all 31037
imp 31038 89
* 1 31035
+ 31040 394
= 17 31041
imp 31042 89
all 31043
imp 31044 89
imp 31045 89
imp 31039 31046
imp 31047 89
imp 31048 89
imp 31032 31049
imp 31050 89
imp 31051 89
imp 770 31052
imp 31053 89
imp 31054 89
all 31055
imp 31056 89
imp 31057 89
all 31058
imp 31059 89
+ 28765 7677
s 31061
= 184 31062
imp 31063 89
all 31064
imp 31065 89
imp 31066 795
all 31067
all 31068
s 30549
* 31070 5
s 31071
= 592 31072
imp 31073 89
all 31074
imp 31075 89
* 1 31072
+ 31077 142
= 17 31078
imp 31079 89
all 31080
imp 31081 89
imp 31082 89
imp 31076 31083
imp 31084 89
imp 31085 89
imp 31069 31086
imp 31087 89
imp 31088 89
imp 770 31089
imp 31090 89
imp 31091 89
all 31092
imp 31093 89
imp 31094 89
all 31095
imp 31096 89
imp 31097 1684
imp 31098 89
imp 31099 89
imp 31060 31100
imp 31101 89
imp 31102 89
imp 31023 31103
imp 31104 89
imp 31105 89
all 31106
imp 31107 89
imp 31108 89
all 31109
imp 31110 89
imp 31111 89
all 31112
imp 31113 89
imp 31114 89
all 31115
imp 31116 89
imp 31021 31117
imp 31118 89
imp 31016 31119
imp 31120 89
+ 29909 1
= 31122 5786
imp 31123 89
all 31124
imp 31125 89
imp 31126 1332
+ 5786 1
= 31128 29674
imp 31129 89
all 31130
imp 31131 89
+ 30298 127
= 31133 30260
= 184 31024
imp 31135 89
all 31136
imp 31137 89
imp 31138 795
all 31139
all 31140
* 30511 5
s 31142
= 799 31143
imp 31144 89
all 31145
imp 31146 89
* 1 31143
+ 31148 394
= 17 31149
imp 31150 89
all 31151
imp 31152 89
imp 31153 89
imp 31147 31154
imp 31155 89
imp 31156 89
imp 31141 31157
imp 31158 89
imp 31159 89
imp 770 31160
imp 31161 89
imp 31162 89
all 31163
imp 31164 89
imp 31165 89
all 31166
imp 31167 89
= 184 31061
imp 31169 89
all 31170
imp 31171 89
imp 31172 795
all 31173
all 31174
* 30549 5
s 31176
= 592 31177
imp 31178 89
all 31179
imp 31180 89
* 1 31177
+ 31182 142
= 17 31183
imp 31184 89
all 31185
imp 31186 89
imp 31187 89
imp 31181 31188
imp 31189 89
imp 31190 89
imp 31175 31191
imp 31192 89
imp 31193 89
imp 770 31194
imp 31195 89
imp 31196 89
all 31197
imp 31198 89
imp 31199 89
all 31200
imp 31201 89
imp 31202 1404
imp 31203 89
imp 31204 89
imp 31168 31205
imp 31206 89
imp 31207 89
imp 31134 31208
imp 31209 89
imp 31210 89
all 31211
imp 31212 89
imp 31213 89
all 31214
imp 31215 89
imp 31216 89
all 31217
imp 31218 89
imp 31219 89
all 31220
imp 31221 89
imp 31132 31222
imp 31223 89
imp 31127 31224
imp 31225 89
= 31122 30249
imp 31227 89
all 31228
imp 31229 89
imp 31230 206
= 31017 29674
imp 31232 89
all 31233
imp 31234 89
= 31022 30260
imp 31097 905
imp 31237 89
imp 31238 89
imp 31168 31239
imp 31240 89
imp 31241 89
imp 31236 31242
imp 31243 89
imp 31244 89
all 31245
imp 31246 89
imp 31247 89
all 31248
imp 31249 89
imp 31250 89
all 31251
imp 31252 89
imp 31253 89
all 31254
imp 31255 89
imp 31235 31256
imp 31257 89
imp 31231 31258
imp 31259 89
imp 31260 2429
imp 31226 31261
imp 31121 31262
all 31263
all 31264
s 30508
+ 31266 1
= 31267 591
imp 31268 89
all 31269
imp 31270 89
imp 31271 1588
= 592 30508
imp 31273 89
all 31274
imp 31275 89
= 2061 30519
+ 9360 3269
s 31278
= 184 31279
imp 31280 89
all 31281
imp 31282 89
imp 31283 795
all 31284
all 31285
s 30770
* 31287 5
s 31288
= 799 31289
imp 31290 89
all 31291
imp 31292 89
* 1 31289
+ 31294 394
= 17 31295
imp 31296 89
all 31297
imp 31298 89
imp 31299 89
imp 31293 31300
imp 31301 89
imp 31302 89
imp 31286 31303
imp 31304 89
imp 31305 89
imp 770 31306
imp 31307 89
imp 31308 89
all 31309
imp 31310 89
imp 31311 89
all 31312
imp 31313 89
imp 31314 2407
imp 31315 89
imp 31316 89
imp 31277 31317
imp 31318 89
imp 31319 89
all 31320
imp 31321 89
imp 31322 89
all 31323
imp 31324 89
imp 31325 89
all 31326
imp 31327 89
imp 31328 89
all 31329
imp 31330 89
imp 31276 31331
imp 31332 89
imp 31272 31333
imp 31334 89
+ 30508 1
= 31336 142
imp 31337 89
all 31338
imp 31339 89
imp 31340 1332
= 143 29750
imp 31342 89
all 31343
imp 31344 89
= 1718 3261
= 184 31278
imp 31347 89
all 31348
imp 31349 89
imp 31350 795
all 31351
all 31352
* 30770 5
s 31354
= 799 31355
imp 31356 89
all 31357
imp 31358 89
* 1 31355
+ 31360 394
= 17 31361
imp 31362 89
all 31363
imp 31364 89
imp 31365 89
imp 31359 31366
imp 31367 89
imp 31368 89
imp 31353 31369
imp 31370 89
imp 31371 89
imp 770 31372
imp 31373 89
imp 31374 89
all 31375
imp 31376 89
imp 31377 89
all 31378
imp 31379 89
imp 31380 1770
imp 31381 89
imp 31382 89
imp 31346 31383
imp 31384 89
imp 31385 89
all 31386
imp 31387 89
imp 31388 89
all 31389
imp 31390 89
imp 31391 89
all 31392
imp 31393 89
imp 31394 89
all 31395
imp 31396 89
imp 31345 31397
imp 31398 89
imp 31341 31399
imp 31400 89
= 31336 591
imp 31402 89
all 31403
imp 31404 89
imp 31405 206
= 592 29750
imp 31407 89
all 31408
imp 31409 89
= 2061 3261
imp 31380 2100
imp 31412 89
imp 31413 89
imp 31411 31414
imp 31415 89
imp 31416 89
all 31417
imp 31418 89
imp 31419 89
all 31420
imp 31421 89
imp 31422 89
all 31423
imp 31424 89
imp 31425 89
all 31426
imp 31427 89
imp 31410 31428
imp 31429 89
imp 31406 31430
imp 31431 89
imp 31432 2429
imp 31401 31433
imp 31335 31434
all 31435
all 31436
all 31437
spec 2436 3236 5350
spec 31438 1650 31439
spec 31265 800 31440
spec 31009 394 31441
spec 30752 142 31442
= 30495 5
imp 31444 89
all 31445
imp 31446 89
imp 31447 15007
= 8 29683
imp 31449 89
all 31450
imp 31451 89
= 1912 30508
imp 30547 26963
imp 31454 89
imp 31455 89
imp 31453 31456
imp 31457 89
imp 31458 89
all 31459
imp 31460 89
imp 31461 89
all 31462
imp 31463 89
imp 31464 89
all 31465
imp 31466 89
imp 31467 89
all 31468
imp 31469 89
imp 31452 31470
imp 31471 89
imp 31448 31472
imp 31473 89
+ 5590 1835
= 31475 1
+ 829 27001
+ 51 31477
= 1 5592
= 5592 1
+ 31477 51
+ 771 27090
+ 31482 51
= 31483 1
+ 51 27001
+ 829 31485
spec 15974 27001 15981
+ 829 27019
+ 27090 51
+ 771 31489
= 31490 15972
+ 1 27090
= 27092 31492
spec 15 27001 5350
spec 31493 51 31494
refl 31488
law 31496
subst 31491 27019 31485 31495 31497
+ 31482 1
+ 771 27092
= 31499 31500
spec 16002 27001 16003
spec 31501 51 31502
subst 31484 31488 31486 31498 31503
subst 31484 31486 31478 31487 31504
s 31477
= 1 31483
+ 31477 0
s 31508
+ 31482 0
s 31510
= 31511 208
add0 31477
law 31513
refl 31509
law 31515
subst 31512 31508 31477 31514 31516
addS 31477 0
law 31518
subst 31484 31509 31506 31517 31519
refl 31481
law 31521
subst 31507 31481 31506 31520 31522
= 5592 208
= 5591 1
+ 27001 829
spec 31493 829 31494
= 5591 16030
* 1 1249
= 3433 31529
spec 66 1220 5350
spec 31530 771 31531
refl 1650
law 31533
subst 31528 1649 27001 31532 31534
subst 31525 31526 31477 31527 31535
refl 1651
law 31537
subst 31524 1650 31477 31536 31538
subst 31480 31506 31481 31523 31539
subst 31480 31481 31478 31505 31540
subst 31479 1651 31478 31541 31538
+ 27001 15804
+ 27090 16044
= 31544 1
+ 51 31526
+ 27090 771
+ 51 31547
= 31548 246
refl 31546
law 31550
subst 31549 31526 31477 31527 31551
+ 27090 246
+ 51 27092
= 31553 31554
* 1220 1212
+ 31556 8
+ 31556 1
+ 5 31558
= 31557 31559
all 31560
spec 34 27001 5350
spec 31561 51 31562
spec 31555 829 31563
subst 31545 31546 31478 31552 31564
+ 27001 1347
+ 27090 1835
= 31567 27092
refl 31566
law 31569
subst 31568 1347 15804 16091 31570
= 31475 16095
refl 3529
law 31573
subst 31572 1649 27001 31532 31574
subst 31476 31566 31543 31571 31575
subst 31476 31543 31478 31565 31576
subst 31476 31478 1651 31542 31577
= 7 3521
imp 31579 89
all 31580
imp 31581 89
imp 31582 15007
+ 3521 1
= 31584 5
imp 31585 89
all 31586
imp 31587 89
+ 29825 127
= 31589 142
+ 26303 8073
= 184 31591
imp 31592 89
all 31593
imp 31594 89
imp 31595 795
all 31596
all 31597
+ 25779 3382
s 31599
* 31600 5
s 31601
= 592 31602
imp 31603 89
all 31604
imp 31605 89
* 1 31602
+ 31607 142
= 17 31608
imp 31609 89
all 31610
imp 31611 89
imp 31612 89
imp 31606 31613
imp 31614 89
imp 31615 89
imp 31598 31616
imp 31617 89
imp 31618 89
imp 770 31619
imp 31620 89
imp 31621 89
all 31622
imp 31623 89
imp 31624 89
all 31625
imp 31626 89
imp 31627 15096
imp 31628 89
imp 31629 89
imp 1513 31630
imp 31631 89
imp 31632 89
imp 31590 31633
imp 31634 89
imp 31635 89
all 31636
imp 31637 89
imp 31638 89
all 31639
imp 31640 89
imp 31641 89
all 31642
imp 31643 89
imp 31644 89
all 31645
imp 31646 89
imp 31588 31647
imp 31648 89
imp 31583 31649
imp 31650 89
= 4011 1
+ 4213 1249
= 31653 1
+ 3235 872
+ 4213 1197
= 31656 1
+ 542 15965
+ 51 31658
= 1 30237
= 30237 1
+ 31658 51
+ 549 16057
+ 31663 51
= 31664 1
+ 51 15965
+ 542 31666
spec 27009 15965 27015
+ 542 15985
+ 16057 51
+ 549 31670
= 31671 5915
+ 1 16057
= 16059 31673
spec 15 15965 5350
spec 31674 51 31675
refl 31669
law 31677
subst 31672 15985 31666 31676 31678
+ 31663 1
+ 549 16059
= 31680 31681
spec 27036 15965 27037
spec 31682 51 31683
subst 31665 31669 31667 31679 31684
subst 31665 31667 31659 31668 31685
s 31658
= 1 31664
+ 31658 0
s 31689
+ 31663 0
s 31691
= 31692 208
add0 31658
law 31694
refl 31690
law 31696
subst 31693 31689 31658 31695 31697
addS 31658 0
law 31699
subst 31665 31690 31687 31698 31700
refl 31662
law 31702
subst 31688 31662 31687 31701 31703
= 30237 208
= 29900 1
+ 15965 542
spec 31674 542 31675
= 29900 27064
spec 31530 1257 31531
refl 3236
law 31711
subst 31709 3235 15965 31710 31712
subst 31706 31707 31658 31708 31713
refl 3237
law 31715
subst 31705 3236 31658 31714 31716
subst 31661 31687 31662 31704 31717
subst 31661 31662 31659 31686 31718
subst 31660 3237 31659 31719 31716
+ 15965 15722
+ 16057 19563
= 31722 1
+ 51 31707
+ 16057 549
+ 51 31725
= 31726 246
refl 31724
law 31728
subst 31727 31707 31658 31708 31729
+ 16057 246
+ 51 16059
= 31731 31732
* 1249 1212
+ 31734 8
+ 31734 1
+ 5 31736
= 31735 31737
all 31738
spec 34 15965 5350
spec 31739 51 31740
spec 31733 542 31741
subst 31723 31724 31659 31730 31742
+ 15965 872
+ 16057 1197
= 31745 16059
refl 31744
law 31747
subst 31746 872 15722 27121 31748
= 31656 27125
refl 31655
law 31751
subst 31750 3235 15965 31710 31752
subst 31657 31744 31721 31749 31753
subst 31657 31721 31659 31743 31754
subst 31657 31659 3237 31720 31755
+ 4213 1
= 31653 31757
refl 27260
law 31759
subst 31758 1220 872 5350 31760
subst 31654 31655 3237 31756 31761
+ 15965 1220
= 1 31653
+ 1 1249
= 31653 31765
subst 31766 3235 15965 31710 31760
subst 31764 27260 31763 31767 31760
+ 31763 0
add0 31763
law 31770
= 4011 15799
= 4010 1
+ 51 1220
* 1249 31774
= 31775 1
+ 1220 15965
= 17293 31765
spec 15 1220 5350
spec 31778 15965 31779
* 1249 51
+ 31781 4213
= 31782 1
+ 1249 4213
= 31784 17293
refl 27372
law 31786
subst 31785 3235 15965 31710 31787
+ 1 4213
= 31782 31789
spec 53 1220 5350
refl 27369
law 31792
subst 31790 15814 1220 31791 31793
subst 31783 27372 31777 31788 31794
* 1249 246
+ 31781 3433
= 31796 31797
* 1212 8
+ 7876 7878
= 31799 31800
all 31801
spec 74 1220 5350
spec 31802 51 31803
spec 31798 1257 31804
subst 31776 27369 31777 31795 31805
subst 31776 31777 31763 31780 31806
= 4010 3433
= 1221 1
spec 15809 51 15810
+ 1220 51
= 1 31811
= 31811 1
+ 1220 0
s 31814
= 31815 208
add0 1257
law 31817
refl 27396
law 31819
subst 31816 27395 1257 31818 31820
addS 1257 0
law 31822
subst 31813 27396 1258 31821 31823
refl 27392
law 31825
subst 31812 27392 1258 31824 31826
subst 31809 27392 27363 31810 31827
refl 3491
law 31829
subst 31808 1258 27363 31828 31830
subst 31773 27364 31763 31807 31831
refl 3492
law 31833
subst 31772 3491 31763 31832 31834
subst 31652 31769 31763 31771 31835
subst 31652 31763 27260 31768 31836
subst 31652 27260 3237 31762 31837
subst 31651 3492 3237 31838 5350
subst 31474 3529 1651 31578 31839
mp 30493 31443 31840
mp 30421 31841 5350
= 30611 5
imp 31843 89
all 31844
imp 31845 89
imp 31846 8635
= 8 29682
imp 31848 89
all 31849
imp 31850 89
= 1912 29750
imp 30657 27436
imp 31853 89
imp 31854 89
imp 31852 31855
imp 31856 89
imp 31857 89
all 31858
imp 31859 89
imp 31860 89
all 31861
imp 31862 89
imp 31863 89
all 31864
imp 31865 89
imp 31866 89
all 31867
imp 31868 89
imp 31851 31869
imp 31870 89
imp 31847 31871
imp 31872 89
imp 31582 8635
imp 31627 8723
imp 31875 89
imp 31876 89
imp 1513 31877
imp 31878 89
imp 31879 89
imp 31590 31880
imp 31881 89
imp 31882 89
all 31883
imp 31884 89
imp 31885 89
all 31886
imp 31887 89
imp 31888 89
all 31889
imp 31890 89
imp 31891 89
all 31892
imp 31893 89
imp 31588 31894
imp 31895 89
imp 31874 31896
imp 31897 89
subst 31898 3236 3236 31712 5350
subst 31873 3529 1651 31578 31899
mp 30351 31842 31900
refl 800
law 31902
subst 11300 800 2165 31901 31903
+ 2747 7878
= 14211 31905
imp 31906 89
all 31907
imp 31908 89
imp 31909 89
all 31910
imp 31911 89
= 14247 30150
imp 31913 89
all 31914
imp 31915 89
imp 31916 89
all 31917
imp 31918 89
+ 14305 8122
+ 14238 17
+ 31921 8124
= 31920 31922
imp 31923 89
all 31924
imp 31925 89
imp 31926 89
all 31927
imp 31928 89
imp 31919 31929
imp 14246 31930
+ 1582 8598
= 14273 31932
imp 31933 89
all 31934
imp 31935 89
imp 31936 89
all 31937
imp 31938 89
+ 1210 8596
+ 1582 17
+ 31941 8598
= 31940 31942
imp 31943 89
all 31944
imp 31945 89
imp 31946 89
all 31947
imp 31948 89
imp 30183 31949
imp 31939 31950
all 31951
+ 142 9090
= 14308 31953
imp 31954 89
all 31955
imp 31956 89
imp 31957 89
all 31958
imp 31959 89
+ 5920 9088
+ 148 9090
= 31961 31962
imp 31963 89
all 31964
imp 31965 89
imp 31966 89
all 31967
imp 31968 89
imp 30211 31969
imp 31960 31970
all 31971
all 31972
+ 394 9558
+ 142 9560
= 31974 31975
imp 31976 89
all 31977
imp 31978 89
imp 31979 89
all 31980
imp 31981 89
+ 127 9558
+ 17 9560
= 31983 31984
imp 31985 89
all 31986
imp 31987 89
imp 31988 89
all 31989
imp 31990 89
+ 752 9558
+ 148 9560
= 31992 31993
imp 31994 89
all 31995
imp 31996 89
imp 31997 89
all 31998
imp 31999 89
imp 31991 32000
imp 31982 32001
all 32002
all 32003
all 32004
spec 2503 1220 5350
spec 32005 394 32006
spec 31973 163 32007
spec 31952 142 32008
spec 31931 69 32009
imp 27966 1332
imp 17045 1404
imp 32012 89
imp 32013 89
imp 7854 32014
imp 32015 89
imp 32016 89
imp 27972 32017
imp 32018 89
imp 32019 89
all 32020
imp 32021 89
imp 32022 89
all 32023
imp 32024 89
imp 32025 89
all 32026
imp 32027 89
imp 32028 89
all 32029
imp 32030 89
imp 27971 32031
imp 32032 89
imp 32011 32033
imp 32034 89
= 1198 771
imp 32036 89
all 32037
imp 32038 89
imp 32039 2800
= 15972 549
imp 32041 89
all 32042
imp 32043 89
= 16879 829
imp 16904 5625
imp 32046 89
imp 32047 89
imp 1248 32048
imp 32049 89
imp 32050 89
imp 32045 32051
imp 32052 89
imp 32053 89
all 32054
imp 32055 89
imp 32056 89
all 32057
imp 32058 89
imp 32059 89
all 32060
imp 32061 89
imp 32062 89
all 32063
imp 32064 89
imp 32044 32065
imp 32066 89
imp 32040 32067
imp 32068 89
= 3364 1212
imp 32070 89
all 32071
imp 32072 89
imp 20339 1203
= 15976 720
imp 32075 89
all 32076
imp 32077 89
= 17020 771
imp 17045 1291
imp 32080 89
imp 32081 89
imp 5889 32082
imp 32083 89
imp 32084 89
imp 32079 32085
imp 32086 89
imp 32087 89
all 32088
imp 32089 89
imp 32090 89
all 32091
imp 32092 89
imp 32093 89
all 32094
imp 32095 89
imp 32096 89
all 32097
imp 32098 89
imp 32078 32099
imp 32100 89
imp 32074 32101
imp 32102 89
+ 25562 8124
= 14237 32104
imp 32105 89
all 32106
imp 32107 89
imp 32108 89
all 32109
imp 32110 89
imp 28644 32111
imp 32103 32112
imp 30715 32113
imp 32073 32114
imp 16945 32115
= 7809 3251
imp 32117 89
all 32118
imp 32119 89
imp 30871 16553
imp 30947 16560
imp 32122 89
imp 32123 89
imp 30913 32124
imp 32125 89
imp 32126 89
imp 30879 32127
imp 32128 89
imp 32129 89
all 32130
imp 32131 89
imp 32132 89
all 32133
imp 32134 89
imp 32135 89
all 32136
imp 32137 89
imp 32138 89
all 32139
imp 32140 89
imp 30877 32141
imp 32142 89
imp 32121 32143
imp 32144 89
imp 20343 1332
= 15808 800
imp 32147 89
all 32148
imp 32149 89
= 17155 1257
imp 6151 28078
imp 32152 89
imp 32153 89
imp 32151 32154
imp 32155 89
imp 32156 89
all 32157
imp 32158 89
imp 32159 89
all 32160
imp 32161 89
imp 32162 89
all 32163
imp 32164 89
imp 32165 89
all 32166
imp 32167 89
imp 32150 32168
imp 32169 89
imp 32146 32170
imp 32171 89
imp 28739 25581
imp 32172 32173
imp 32145 32174
imp 32120 32175
imp 17086 32176
all 32177
= 4920 3801
imp 32179 89
all 32180
imp 32181 89
= 8055 3801
imp 32183 89
all 32184
imp 32185 89
imp 31126 1588
imp 31202 1684
imp 32188 89
imp 32189 89
imp 31168 32190
imp 32191 89
imp 32192 89
imp 31134 32193
imp 32194 89
imp 32195 89
all 32196
imp 32197 89
imp 32198 89
all 32199
imp 32200 89
imp 32201 89
all 32202
imp 32203 89
imp 32204 89
all 32205
imp 32206 89
imp 31132 32207
imp 32208 89
imp 32187 32209
imp 32210 89
imp 20352 1332
= 17293 829
imp 32213 89
all 32214
imp 32215 89
= 17298 1220
imp 5039 28218
imp 32218 89
imp 32219 89
imp 32217 32220
imp 32221 89
imp 32222 89
all 32223
imp 32224 89
imp 32225 89
all 32226
imp 32227 89
imp 32228 89
all 32229
imp 32230 89
imp 32231 89
all 32232
imp 32233 89
imp 32216 32234
imp 32235 89
imp 32212 32236
imp 32237 89
imp 32238 28887
imp 32211 32239
imp 32186 32240
imp 32182 32241
all 32242
all 32243
= 3895 3270
imp 32245 89
all 32246
imp 32247 89
+ 6047 142
= 31336 32249
imp 32250 89
all 32251
imp 32252 89
imp 32253 1588
+ 32249 1
= 32255 29750
imp 32256 89
all 32257
imp 32258 89
+ 25779 549
+ 32260 127
= 32261 3261
* 9359 8397
+ 32263 1257
= 184 32264
imp 32265 89
all 32266
imp 32267 89
imp 32268 795
all 32269
all 32270
+ 26566 829
s 32272
* 32273 5
s 32274
= 592 32275
imp 32276 89
all 32277
imp 32278 89
* 1 32275
+ 32280 142
= 17 32281
imp 32282 89
all 32283
imp 32284 89
imp 32285 89
imp 32279 32286
imp 32287 89
imp 32288 89
imp 32271 32289
imp 32290 89
imp 32291 89
imp 770 32292
imp 32293 89
imp 32294 89
all 32295
imp 32296 89
imp 32297 89
all 32298
imp 32299 89
imp 32300 1684
imp 32301 89
imp 32302 89
imp 31380 32303
imp 32304 89
imp 32305 89
imp 32262 32306
imp 32307 89
imp 32308 89
all 32309
imp 32310 89
imp 32311 89
all 32312
imp 32313 89
imp 32314 89
all 32315
imp 32316 89
imp 32317 89
all 32318
imp 32319 89
imp 32259 32320
imp 32321 89
imp 32254 32322
imp 32323 89
= 9491 3251
imp 32325 89
all 32326
imp 32327 89
imp 32328 206
+ 3251 1
= 32330 3801
imp 32331 89
all 32332
imp 32333 89
+ 3269 127
= 32335 3259
= 592 9041
imp 32337 89
all 32338
imp 32339 89
+ 9046 142
= 17 32341
imp 32342 89
all 32343
imp 32344 89
imp 32345 89
imp 32340 32346
imp 32347 89
imp 32348 89
imp 9038 32349
imp 32350 89
imp 32351 89
imp 770 32352
imp 32353 89
imp 32354 89
all 32355
imp 32356 89
imp 32357 89
all 32358
imp 32359 89
imp 32360 905
imp 32361 89
imp 32362 89
imp 9536 32363
imp 32364 89
imp 32365 89
imp 32336 32366
imp 32367 89
imp 32368 89
all 32369
imp 32370 89
imp 32371 89
all 32372
imp 32373 89
imp 32374 89
all 32375
imp 32376 89
imp 32377 89
all 32378
imp 32379 89
imp 32334 32380
imp 32381 89
imp 32329 32382
imp 32383 89
imp 32384 9568
imp 4742 32385
imp 32324 32386
imp 9341 32387
imp 32248 32388
all 32389
all 32390
all 32391
= 3364 3269
imp 32393 89
all 32394
imp 32395 89
+ 3273 1
= 32397 9846
imp 32398 89
all 32399
imp 32400 89
imp 32401 1588
= 9852 3272
imp 32403 89
all 32404
imp 32405 89
= 9859 30252
+ 9862 3259
= 184 32408
imp 32409 89
all 32410
imp 32411 89
imp 32412 795
all 32413
all 32414
* 31025 5
s 32416
= 799 32417
imp 32418 89
all 32419
imp 32420 89
* 1 32417
+ 32422 394
= 17 32423
imp 32424 89
all 32425
imp 32426 89
imp 32427 89
imp 32421 32428
imp 32429 89
imp 32430 89
imp 32415 32431
imp 32432 89
imp 32433 89
imp 770 32434
imp 32435 89
imp 32436 89
all 32437
imp 32438 89
imp 32439 89
all 32440
imp 32441 89
imp 32442 9940
imp 32443 89
imp 32444 89
imp 32407 32445
imp 32446 89
imp 32447 89
all 32448
imp 32449 89
imp 32450 89
all 32451
imp 32452 89
imp 32453 89
all 32454
imp 32455 89
imp 32456 89
all 32457
imp 32458 89
imp 32406 32459
imp 32460 89
imp 32402 32461
imp 32462 89
imp 7808 10071
imp 32463 32464
imp 9843 32465
imp 32396 32466
all 32467
all 32468
all 32469
all 32470
+ 3792 542
s 32472
+ 32473 1
= 32474 10289
imp 32475 89
all 32476
imp 32477 89
imp 32478 1588
= 10295 32472
imp 32480 89
all 32481
imp 32482 89
+ 7924 800
= 10302 32484
+ 10306 1249
= 184 32486
imp 32487 89
all 32488
imp 32489 89
imp 32490 795
all 32491
all 32492
+ 9360 1257
s 32494
* 32495 5
s 32496
= 799 32497
imp 32498 89
all 32499
imp 32500 89
* 1 32497
+ 32502 394
= 17 32503
imp 32504 89
all 32505
imp 32506 89
imp 32507 89
imp 32501 32508
imp 32509 89
imp 32510 89
imp 32493 32511
imp 32512 89
imp 32513 89
imp 770 32514
imp 32515 89
imp 32516 89
all 32517
imp 32518 89
imp 32519 89
all 32520
imp 32521 89
imp 32522 10385
imp 32523 89
imp 32524 89
imp 32485 32525
imp 32526 89
imp 32527 89
all 32528
imp 32529 89
imp 32530 89
all 32531
imp 32532 89
imp 32533 89
all 32534
imp 32535 89
imp 32536 89
all 32537
imp 32538 89
imp 32483 32539
imp 32540 89
imp 32479 32541
imp 32542 89
imp 1791 10485
imp 32543 32544
imp 10284 32545
imp 22535 32546
all 32547
all 32548
all 32549
all 32550
all 32551
spec 32552 542 5350
spec 32471 771 32553
spec 32392 829 32554
spec 32244 394 32555
spec 32178 127 32556
spec 32116 5 32557
refl 1220
law 32559
subst 11960 1220 872 5350 32560
subst 13517 872 1220 32561 28981
mp 16844 32558 32562
= 9579 1249
imp 32564 89
all 32565
imp 32566 89
spec 17370 1220 17379
mp 17364 32568 17381
mp 32567 32569 5350
mp 30062 32563 32570
mp 30421 32571 5350
mp 32069 32572 5350
mp 32035 32573 5350
mp 14210 32010 32574
= 1198 1835
imp 32576 89
all 32577
imp 32578 89
imp 32579 1588
= 3895 549
imp 32581 89
all 32582
imp 32583 89
= 17565 829
imp 1248 20182
imp 32586 89
imp 32587 89
imp 32585 32588
imp 32589 89
imp 32590 89
all 32591
imp 32592 89
imp 32593 89
all 32594
imp 32595 89
imp 32596 89
all 32597
imp 32598 89
imp 32599 89
all 32600
imp 32601 89
imp 32584 32602
imp 32603 89
imp 32580 32604
imp 32605 89
= 30238 31475
imp 32607 89
all 32608
imp 32609 89
imp 32610 1203
+ 31475 1
= 32612 29900
imp 32613 89
all 32614
imp 32615 89
+ 5785 3481
+ 32617 127
= 32618 29674
+ 26040 7827
= 184 32620
imp 32621 89
all 32622
imp 32623 89
imp 32624 795
all 32625
all 32626
+ 22188 3913
s 32628
* 32629 5
s 32630
= 592 32631
imp 32632 89
all 32633
imp 32634 89
* 1 32631
+ 32636 142
= 17 32637
imp 32638 89
all 32639
imp 32640 89
imp 32641 89
imp 32635 32642
imp 32643 89
imp 32644 89
imp 32627 32645
imp 32646 89
imp 32647 89
imp 770 32648
imp 32649 89
imp 32650 89
all 32651
imp 32652 89
imp 32653 89
all 32654
imp 32655 89
imp 32656 1291
imp 32657 89
imp 32658 89
imp 30288 32659
imp 32660 89
imp 32661 89
imp 32619 32662
imp 32663 89
imp 32664 89
all 32665
imp 32666 89
imp 32667 89
all 32668
imp 32669 89
imp 32670 89
all 32671
imp 32672 89
imp 32673 89
all 32674
imp 32675 89
imp 32616 32676
imp 32677 89
imp 32611 32678
imp 32679 89
= 10081 1212
imp 32681 89
all 32682
imp 32683 89
= 30611 3521
imp 32685 89
all 32686
imp 32687 89
imp 32688 8635
= 31584 29682
imp 32690 89
all 32691
imp 32692 89
= 31589 29750
imp 30657 31877
imp 32695 89
imp 32696 89
imp 32694 32697
imp 32698 89
imp 32699 89
all 32700
imp 32701 89
imp 32702 89
all 32703
imp 32704 89
imp 32705 89
all 32706
imp 32707 89
imp 32708 89
all 32709
imp 32710 89
imp 32693 32711
imp 32712 89
imp 32689 32713
imp 32714 89
= 5719 1258
imp 32716 89
all 32717
imp 32718 89
imp 32719 2800
= 3364 720
imp 32721 89
all 32722
imp 32723 89
= 17698 771
imp 17723 5625
imp 32726 89
imp 32727 89
imp 5889 32728
imp 32729 89
imp 32730 89
imp 32725 32731
imp 32732 89
imp 32733 89
all 32734
imp 32735 89
imp 32736 89
all 32737
imp 32738 89
imp 32739 89
all 32740
imp 32741 89
imp 32742 89
all 32743
imp 32744 89
imp 32724 32745
imp 32746 89
imp 32720 32747
imp 32748 89
+ 8356 8124
= 14247 32750
imp 32751 89
all 32752
imp 32753 89
imp 32754 89
all 32755
imp 32756 89
imp 28644 32757
imp 32749 32758
imp 32715 32759
imp 32684 32760
imp 16945 32761
= 16644 3251
imp 32763 89
all 32764
imp 32765 89
= 30867 29833
imp 32767 89
all 32768
imp 32769 89
imp 32770 13605
+ 29833 1
= 32772 3256
imp 32773 89
all 32774
imp 32775 89
+ 6312 5012
+ 32777 127
= 32778 3272
+ 26566 8547
= 184 32780
imp 32781 89
all 32782
imp 32783 89
imp 32784 795
all 32785
all 32786
s 32620
* 32788 5
s 32789
= 592 32790
imp 32791 89
all 32792
imp 32793 89
* 1 32790
+ 32795 142
= 17 32796
imp 32797 89
all 32798
imp 32799 89
imp 32800 89
imp 32794 32801
imp 32802 89
imp 32803 89
imp 32787 32804
imp 32805 89
imp 32806 89
imp 770 32807
imp 32808 89
imp 32809 89
all 32810
imp 32811 89
imp 32812 89
all 32813
imp 32814 89
imp 32815 16952
imp 32816 89
imp 32817 89
imp 30913 32818
imp 32819 89
imp 32820 89
imp 32779 32821
imp 32822 89
imp 32823 89
all 32824
imp 32825 89
imp 32826 89
all 32827
imp 32828 89
imp 32829 89
all 32830
imp 32831 89
imp 32832 89
all 32833
imp 32834 89
imp 32776 32835
imp 32836 89
imp 32771 32837
imp 32838 89
= 5987 1221
imp 32840 89
all 32841
imp 32842 89
imp 32843 1332
= 7809 800
imp 32845 89
all 32846
imp 32847 89
= 17867 1257
imp 17892 1404
imp 32850 89
imp 32851 89
imp 6151 32852
imp 32853 89
imp 32854 89
imp 32849 32855
imp 32856 89
imp 32857 89
all 32858
imp 32859 89
imp 32860 89
all 32861
imp 32862 89
imp 32863 89
all 32864
imp 32865 89
imp 32866 89
all 32867
imp 32868 89
imp 32848 32869
imp 32870 89
imp 32844 32871
imp 32872 89
imp 28739 14289
imp 32873 32874
imp 32839 32875
imp 32766 32876
imp 17086 32877
all 32878
= 16736 3801
imp 32880 89
all 32881
imp 32882 89
= 31122 32617
imp 32884 89
all 32885
imp 32886 89
imp 32887 1588
+ 32617 1
= 32889 29674
imp 32890 89
all 32891
imp 32892 89
+ 32628 127
= 32894 30260
+ 28765 9039
= 184 32896
imp 32897 89
all 32898
imp 32899 89
imp 32900 795
all 32901
all 32902
s 31591
* 32904 5
s 32905
= 592 32906
imp 32907 89
all 32908
imp 32909 89
* 1 32906
+ 32911 142
= 17 32912
imp 32913 89
all 32914
imp 32915 89
imp 32916 89
imp 32910 32917
imp 32918 89
imp 32919 89
imp 32903 32920
imp 32921 89
imp 32922 89
imp 770 32923
imp 32924 89
imp 32925 89
all 32926
imp 32927 89
imp 32928 89
all 32929
imp 32930 89
imp 32931 1684
imp 32932 89
imp 32933 89
imp 31168 32934
imp 32935 89
imp 32936 89
imp 32895 32937
imp 32938 89
imp 32939 89
all 32940
imp 32941 89
imp 32942 89
all 32943
imp 32944 89
imp 32945 89
all 32946
imp 32947 89
imp 32948 89
all 32949
imp 32950 89
imp 32893 32951
imp 32952 89
imp 32888 32953
imp 32954 89
= 4920 3481
imp 32956 89
all 32957
imp 32958 89
imp 32959 1332
= 8055 829
imp 32961 89
all 32962
imp 32963 89
= 18005 1220
imp 18030 1404
imp 32966 89
imp 32967 89
imp 5039 32968
imp 32969 89
imp 32970 89
imp 32965 32971
imp 32972 89
imp 32973 89
all 32974
imp 32975 89
imp 32976 89
all 32977
imp 32978 89
imp 32979 89
all 32980
imp 32981 89
imp 32982 89
all 32983
imp 32984 89
imp 32964 32985
imp 32986 89
imp 32960 32987
imp 32988 89
imp 32989 28887
imp 32955 32990
imp 32883 32991
imp 32182 32992
all 32993
all 32994
spec 32392 1347 32554
spec 32995 142 32996
spec 32879 17 32997
spec 32762 5 32998
mp 16844 32999 32562
mp 32567 33000 5350
mp 32680 33001 5350
mp 32606 33002 5350
mp 32035 33003 5350
mp 31912 32575 33004
subst 30236 2165 800 31904 33005
subst 30164 30194 30194 30228 33006
mp 30139 30226 33007
* 0 17
= 33009 1
* 0 549
* 0 720
= 33012 28387
= 246 1835
imp 33014 89
all 33015
imp 33016 89
imp 33017 14698
= 17565 0
imp 17590 14745
imp 33020 89
imp 33021 89
imp 1827 33022
imp 33023 89
imp 33024 89
imp 33019 33025
imp 33026 89
imp 33027 89
all 33028
imp 33029 89
imp 33030 89
all 33031
imp 33032 89
imp 33033 89
all 33034
imp 33035 89
imp 33036 89
all 33037
imp 33038 89
imp 13179 33039
imp 33040 89
imp 33018 33041
imp 33042 89
= 246 1258
imp 33044 89
all 33045
imp 33046 89
imp 33047 206
= 17698 0
imp 1827 17726
imp 33050 89
imp 33051 89
imp 33049 33052
imp 33053 89
imp 33054 89
all 33055
imp 33056 89
imp 33057 89
all 33058
imp 33059 89
imp 33060 89
all 33061
imp 33062 89
imp 33063 89
all 33064
imp 33065 89
imp 16228 33066
imp 33067 89
imp 33048 33068
imp 33069 89
imp 33070 206
imp 33047 33071
imp 255 206
= 25 0
imp 33074 89
all 33075
imp 33076 89
= 752 0
imp 1827 908
imp 33079 89
imp 33080 89
imp 33078 33081
imp 33082 89
imp 33083 89
all 33084
imp 33085 89
imp 33086 89
all 33087
imp 33088 89
imp 33089 89
all 33090
imp 33091 89
imp 33092 89
all 33093
imp 33094 89
imp 33077 33095
imp 33096 89
imp 33073 33097
imp 33098 89
imp 33099 206
imp 255 33100
all 33101
spec 933 0 5350
spec 33102 1347 33103
spec 33072 720 33104
spec 250 829 5350
mp 33017 33105 33106
mp 33043 33107 5350
subst 11285 720 0 33108 29516
refl 33011
law 33110
subst 33013 0 720 33109 33111
= 1 33012
spec 49 549 5350
subst 33113 33011 0 33114 33111
spec 49 5 5350
subst 33010 0 33011 33115 33116
subst 33010 33011 4392 33112 33117
* 0 142
+ 33119 8124
= 30229 33120
imp 33121 89
all 33122
imp 33123 89
imp 33124 89
all 33125
imp 33126 89
* 5 17
= 33128 1
* 2439 5
* 1912 17
= 33131 1
* 5 127
+ 33128 33133
+ 161 378
= 1 33135
= 33135 1
+ 33133 33128
+ 2888 1
+ 1 2888
= 33139 33140
spec 15 33133 5350
spec 33141 33128 33142
+ 33133 69
+ 2888 378
= 33145 33139
* 1 127
= 268 33147
spec 66 17 5350
spec 33148 5 33149
refl 33144
law 33151
subst 33146 69 33128 33150 33152
+ 1 378
= 33135 33154
= 2656 18335
spec 66 127 5350
spec 33156 5 33157
subst 33155 163 33133 33158 30228
subst 33137 33144 33138 33153 33159
subst 33137 33138 33134 33143 33160
subst 33136 30194 33134 33161 30228
* 2455 5
+ 127 142
* 33164 17
= 33165 1
+ 69 163
+ 378 161
= 33168 1
+ 33128 163
+ 2893 161
+ 2893 1
= 33171 33172
refl 33170
law 33174
subst 33173 163 33133 33158 33175
+ 1 161
= 33168 33177
refl 33167
law 33179
subst 33178 69 33128 33150 33180
subst 33169 33170 33134 33176 33181
* 33164 1
+ 268 2656
= 33183 33184
+ 142 5
* 33186 1
+ 2656 59
= 33187 33188
all 33189
spec 80 17 5350
spec 33190 127 33191
spec 33185 5 33192
subst 33166 33167 33134 33182 33193
= 33131 27660
+ 1 142
= 143 33196
spec 15 127 5350
spec 33197 17 33198
refl 33130
law 33200
subst 33195 2439 2455 33199 33201
subst 33132 33163 33134 33194 33202
subst 33132 33134 30194 33162 33203
= 33128 27660
= 5432 1835
imp 33206 89
all 33207
imp 33208 89
imp 33209 206
= 3895 1197
imp 33211 89
all 33212
imp 33213 89
= 17565 1347
imp 5477 17593
imp 33216 89
imp 33217 89
imp 33215 33218
imp 33219 89
imp 33220 89
all 33221
imp 33222 89
imp 33223 89
all 33224
imp 33225 89
imp 33226 89
all 33227
imp 33228 89
imp 33229 89
all 33230
imp 33231 89
imp 33214 33232
imp 33233 89
imp 33210 33234
imp 33235 89
= 7031 1258
imp 33237 89
all 33238
imp 33239 89
imp 33240 1332
= 3364 837
imp 33242 89
all 33243
imp 33244 89
= 17698 1835
imp 17723 1404
imp 33247 89
imp 33248 89
imp 7076 33249
imp 33250 89
imp 33251 89
imp 33246 33252
imp 33253 89
imp 33254 89
all 33255
imp 33256 89
imp 33257 89
all 33258
imp 33259 89
imp 33260 89
all 33261
imp 33262 89
imp 33263 89
all 33264
imp 33265 89
imp 33245 33266
imp 33267 89
imp 33241 33268
imp 33269 89
imp 32719 206
imp 5889 17726
imp 33272 89
imp 33273 89
imp 32725 33274
imp 33275 89
imp 33276 89
all 33277
imp 33278 89
imp 33279 89
all 33280
imp 33281 89
imp 33282 89
all 33283
imp 33284 89
imp 33285 89
all 33286
imp 33287 89
imp 32724 33288
imp 33289 89
imp 33271 33290
imp 33291 89
= 5 143
imp 33292 33293
imp 32103 33294
imp 33270 33295
= 8617 1221
imp 33297 89
all 33298
imp 33299 89
imp 33300 1588
= 7809 801
imp 33302 89
all 33303
imp 33304 89
= 17867 1258
imp 17892 1684
imp 33307 89
imp 33308 89
imp 8792 33309
imp 33310 89
imp 33311 89
imp 33306 33312
imp 33313 89
imp 33314 89
all 33315
imp 33316 89
imp 33317 89
all 33318
imp 33319 89
imp 33320 89
all 33321
imp 33322 89
imp 33323 89
all 33324
imp 33325 89
imp 33305 33326
imp 33327 89
imp 33301 33328
imp 33329 89
imp 32843 206
imp 6151 17895
imp 33332 89
imp 33333 89
imp 32849 33334
imp 33335 89
imp 33336 89
all 33337
imp 33338 89
imp 33339 89
all 33340
imp 33341 89
imp 33342 89
all 33343
imp 33344 89
imp 33345 89
all 33346
imp 33347 89
imp 32848 33348
imp 33349 89
imp 33331 33350
imp 33351 89
imp 33352 2429
imp 32172 33353
imp 33330 33354
all 33355
= 9109 3481
imp 33357 89
all 33358
imp 33359 89
imp 33360 1588
= 8055 1347
imp 33362 89
all 33363
imp 33364 89
= 18005 1221
imp 9273 28184
imp 33367 89
imp 33368 89
imp 33366 33369
imp 33370 89
imp 33371 89
all 33372
imp 33373 89
imp 33374 89
all 33375
imp 33376 89
imp 33377 89
all 33378
imp 33379 89
imp 33380 89
all 33381
imp 33382 89
imp 33365 33383
imp 33384 89
imp 33361 33385
imp 33386 89
imp 32959 206
imp 5039 18033
imp 33389 89
imp 33390 89
imp 32965 33391
imp 33392 89
imp 33393 89
all 33394
imp 33395 89
imp 33396 89
all 33397
imp 33398 89
imp 33399 89
all 33400
imp 33401 89
imp 33402 89
all 33403
imp 33404 89
imp 32964 33405
imp 33406 89
imp 33388 33407
imp 33408 89
imp 33409 2429
imp 32238 33410
imp 33387 33411
all 33412
all 33413
imp 9704 1588
imp 9745 2407
imp 33416 89
imp 33417 89
imp 9710 33418
imp 33419 89
imp 33420 89
all 33421
imp 33422 89
imp 33423 89
all 33424
imp 33425 89
imp 33426 89
all 33427
imp 33428 89
imp 33429 89
all 33430
imp 33431 89
imp 9709 33432
imp 33433 89
imp 33415 33434
imp 33435 89
imp 11776 2429
imp 4742 33437
imp 33436 33438
all 33439
all 33440
all 33441
spec 2436 542 5350
spec 33442 829 33443
spec 33414 1 33444
spec 33356 127 33445
spec 33296 17 33446
imp 11045 1332
imp 7076 13526
imp 33449 89
imp 33450 89
imp 11051 33451
imp 33452 89
imp 33453 89
all 33454
imp 33455 89
imp 33456 89
all 33457
imp 33458 89
imp 33459 89
all 33460
imp 33461 89
imp 33462 89
all 33463
imp 33464 89
imp 11050 33465
imp 33466 89
imp 33448 33467
imp 33468 89
refl 1347
law 33470
= 7 1258
imp 33472 89
all 33473
imp 33474 89
imp 33475 1332
= 17698 142
imp 1513 33249
imp 33478 89
imp 33479 89
imp 33477 33480
imp 33481 89
imp 33482 89
all 33483
imp 33484 89
imp 33485 89
all 33486
imp 33487 89
imp 33488 89
all 33489
imp 33490 89
imp 33491 89
all 33492
imp 33493 89
imp 16492 33494
imp 33495 89
imp 33476 33496
imp 33497 89
subst 33498 1220 872 5350 5350
subst 33469 1347 1347 33471 33499
mp 33236 33447 33500
mp 32069 33501 5350
mp 32606 33502 5350
refl 64
law 33504
subst 33205 1 2439 33503 33505
subst 33129 33130 30194 33204 33506
+ 17 7876
+ 0 7878
= 33508 33509
imp 33510 89
all 33511
imp 33512 89
imp 33513 89
all 33514
imp 33515 89
+ 127 8122
+ 0 8124
= 33517 33518
imp 33519 89
all 33520
imp 33521 89
imp 33522 89
all 33523
imp 33524 89
+ 378 8122
+ 33009 8124
= 33526 33527
imp 33528 89
all 33529
imp 33530 89
imp 33531 89
all 33532
imp 33533 89
imp 33525 33534
= 8597 30167
imp 33536 89
all 33537
imp 33538 89
imp 33539 89
all 33540
imp 33541 89
+ 161 8596
= 33543 8599
imp 33544 89
all 33545
imp 33546 89
imp 33547 89
all 33548
imp 33549 89
imp 33542 33550
all 33551
+ 161 9088
= 33553 9091
imp 33554 89
all 33555
imp 33556 89
imp 33557 89
all 33558
imp 33559 89
imp 30202 33560
all 33561
all 33562
spec 2517 1220 5350
spec 33563 1 33564
spec 33552 0 33565
spec 33535 5 33566
= 3433 5
imp 33568 89
all 33569
imp 33570 89
= 7878 5
imp 33572 89
all 33573
imp 33574 89
= 30229 33518
imp 33576 89
all 33577
imp 33578 89
imp 33579 89
all 33580
imp 33581 89
imp 33575 33582
spec 2532 1220 5350
spec 33583 1 33584
= 8529 1258
imp 33586 89
all 33587
imp 33588 89
imp 33589 206
= 17698 3270
imp 8574 17726
imp 33592 89
imp 33593 89
imp 33591 33594
imp 33595 89
imp 33596 89
all 33597
imp 33598 89
imp 33599 89
all 33600
imp 33601 89
imp 33602 89
all 33603
imp 33604 89
imp 33605 89
all 33606
imp 33607 89
imp 32073 33608
imp 33609 89
imp 33590 33610
imp 33611 89
imp 33612 33575
= 1347 0
imp 33614 89
= 7 1212
imp 33616 89
all 33617
imp 33618 89
= 9021 17
imp 33620 89
all 33621
imp 33622 89
imp 33623 206
= 25 3251
imp 33625 89
all 33626
imp 33627 89
= 752 3269
imp 9066 908
imp 33630 89
imp 33631 89
imp 33629 33632
imp 33633 89
imp 33634 89
all 33635
imp 33636 89
imp 33637 89
all 33638
imp 33639 89
imp 33640 89
all 33641
imp 33642 89
imp 33643 89
all 33644
imp 33645 89
imp 33628 33646
imp 33647 89
imp 33624 33648
imp 33649 89
= 8124 5
imp 33651 89
all 33652
imp 33653 89
imp 33650 33654
all 33655
imp 33619 33656
imp 207 33657
imp 12232 33658
spec 3210 1220 5350
spec 33659 1347 33660
mp 11966 33661 5350
= 0 1347
spec 13611 1347 13612
mp 33017 33664 33106
= 1 1835
subst 33666 1347 0 5350 33471
mp 33663 33665 33667
intro 33668
mp 33615 33662 33669
mp 32567 33670 5350
spec 33613 1 33671
mp 30084 33672 5350
mp 33571 33585 33673
mp 33516 33567 33674
subst 33127 64 30194 33507 33675
subst 30157 16173 4392 33118 33676
mp 30131 33008 33677
mp 14228 5350 33678
intro 33679
gen 33680
mp 30086 30122 33681
intro 33682
dne 33683
mp 14174 5350 33684
intro 33685
gen 33686
mp 30052 30053 33687
intro 33688
dne 33689
mp 14127 5350 33690
intro 33691
gen 33692
mp 30027 30028 33693
intro 33694
dne 33695
mp 14080 5350 33696
intro 33697
gen 33698
mp 29993 29994 33699
intro 33700
dne 33701
mp 14002 5350 33702
intro 33703
gen 33704
mp 29887 29964 33705
intro 33706
dne 33707
mp 13843 5350 33708
intro 33709
gen 33710
mp 29736 29812 33711
intro 33712
dne 33713
mp 13647 5350 33714
intro 33715
gen 33716
mp 13604 13639 33717
intro 33718
dne 33719
intro 33720
intro 33721
intro 33722
intro 33723
intro 33724
intro 33725
intro 33726
gen 33727
gen 33728
gen 33729
gen 33730
gen 33731
gen 33732
gen 33733
mp 3697 29659 33734
intro 33735
= 25 17
imp 33737 89
all 33738
imp 33739 89
imp 2538 453
all 33741
imp 3156 2756
all 33743
imp 3181 3130
all 33745
imp 665 33746
imp 33744 33747
imp 2806 33748
imp 6956 33749
all 33750
spec 3193 5 5350
spec 33751 1 33752
spec 3191 5 33753
mp 3204 33754 5350
mp 409 33755 5350
+ 51 5
+ 33757 1
= 33758 127
imp 33759 89
all 33760
imp 33761 89
= 7 33757
imp 33763 89
all 33764
imp 33765 89
+ 51 17
= 184 33767
imp 33768 89
all 33769
imp 33770 89
+ 33767 1
= 33772 5
imp 33773 89
all 33774
imp 33775 89
imp 33776 201
imp 33771 33777
= 695 5
imp 33779 89
all 33780
imp 33781 89
imp 123 33782
imp 750 33783
all 33784
spec 140 208 5350
spec 33785 246 33786
spec 33778 17 33787
= 208 246
= 6 1
imp 33790 201
spec 125 208 5350
spec 33791 246 33792
+ 1 51
spec 15 1 5350
spec 14 51 33795
+ 5 51
= 1 33797
= 33797 1
s 15799
+ 5 0
s 33801
= 33802 208
add0 1
law 33804
refl 33800
law 33806
subst 33803 15799 1 33805 33807
addS 1 0
law 33809
subst 33799 33800 208 33808 33810
refl 33794
law 33812
subst 33798 33794 208 33811 33813
subst 33790 33794 246 33796 33814
mp 33789 33793 33815
mp 33766 33788 33816
= 19 127
imp 33818 89
all 33819
imp 33820 89
= 33758 18
imp 33822 89
all 33823
imp 33824 89
= 33772 2439
imp 33826 89
all 33827
imp 33828 89
+ 2439 1
= 33830 5
imp 33831 89
all 33832
imp 33833 89
imp 33834 33776
imp 33829 33835
+ 51 127
+ 33837 1
= 33838 17
imp 33839 89
all 33840
imp 33841 89
= 33838 5
imp 33843 89
all 33844
imp 33845 89
imp 123 33846
imp 33842 33847
all 33848
spec 140 246 5350
spec 33849 8 33850
spec 33836 17 33851
= 33772 150
imp 33853 89
all 33854
imp 33855 89
imp 123 33856
imp 523 33857
= 33772 33186
imp 33859 89
all 33860
imp 33861 89
imp 123 33862
imp 389 33863
all 33864
all 33858
all 33866
spec 159 51 5350
spec 33867 5 33868
spec 33865 1 33869
spec 33858 1 33870
= 0 5
imp 33872 89
= 2 17
imp 33874 89
all 33875
imp 33876 89
imp 13610 259
imp 112 33878
spec 225 0 5350
spec 33879 5 33880
spec 112 5 5350
mp 33877 33881 33882
subst 206 0 5 5350 22818
mp 1332 5350 33884
intro 33885
mp 33873 33883 33886
mp 255 33871 33887
spec 107 1 5350
mp 107 33888 33889
mp 33825 33852 33890
imp 27490 33834
spec 125 8 5350
spec 33892 17 33893
mp 2534 5350 5350
intro 33895
intro 33896
mp 2537 5350 33897
intro 33898
dne 33899
= 25 183
imp 33901 89
all 33902
imp 33903 89
= 128 313
imp 33905 89
all 33906
imp 33907 89
imp 33782 136
imp 33908 33909
imp 123 665
imp 3101 33911
all 33912
spec 140 5 5350
spec 33913 6 33914
spec 33910 17 33915
spec 117 5 5350
mp 33904 33916 33917
mp 991 33918 5350
mp 405 33900 33919
mp 216 33894 33920
mp 33821 33891 33921
mp 33762 33817 33922
intro 33923
gen 33924
mp 33742 33756 33925
spec 107 5 5350
mp 33740 33926 33927
intro 33928
intro 33929
intro 33930
gen 33931
gen 33932
mp 3211 33736 33933
intro 33934
imp 147 129
imp 1337 206
imp 33937 89
imp 33936 33938
imp 33939 89
imp 33940 89
all 33941
= 25 142
imp 33943 89
all 33944
imp 33945 89
imp 33946 291
imp 3101 206
imp 33948 89
imp 33947 33949
imp 33950 89
imp 33951 89
all 33952
imp 33953 89
spec 2542 5 5350
spec 33954 17 33955
= 2373 17
imp 33957 89
all 33958
imp 33959 89
imp 2239 1332
= 1718 542
imp 828 1770
imp 33963 89
imp 33964 89
imp 33962 33965
imp 33966 89
imp 33967 89
all 33968
imp 33969 89
imp 33970 89
all 33971
imp 33972 89
imp 33973 89
all 33974
imp 33975 89
imp 33976 89
all 33977
imp 33978 89
imp 147 33979
imp 33980 89
imp 33961 33981
imp 33982 89
= 1797 127
imp 33984 89
all 33985
imp 33986 89
= 799 542
imp 33988 89
all 33989
imp 33990 89
= 1205 142
imp 33992 89
all 33993
imp 33994 89
= 33186 127
imp 2060 206
= 1797 142
imp 33998 89
all 33999
imp 34000 89
= 1802 549
imp 1374 1865
imp 34003 89
imp 34004 89
imp 34002 34005
imp 34006 89
imp 34007 89
all 34008
imp 34009 89
imp 34010 89
all 34011
imp 34012 89
imp 34013 89
all 34014
imp 34015 89
imp 34016 89
all 34017
imp 34018 89
imp 34001 34019
imp 34020 89
imp 33997 34021
imp 34022 89
= 2471 5
imp 34024 89
all 34025
imp 34026 89
imp 34023 34027
imp 33996 34028
imp 33995 34029
imp 713 34030
imp 33991 34031
imp 3761 34032
= 695 549
imp 34034 89
all 34035
imp 34036 89
= 5915 17
imp 34038 89
all 34039
imp 34040 89
+ 394 17
= 34042 5
imp 713 206
= 1205 17
imp 34045 89
all 34046
imp 34047 89
= 1210 394
imp 1937 5683
imp 34050 89
imp 34051 89
imp 34049 34052
imp 34053 89
imp 34054 89
all 34055
imp 34056 89
imp 34057 89
all 34058
imp 34059 89
imp 34060 89
all 34061
imp 34062 89
imp 34063 89
all 34064
imp 34065 89
imp 34048 34066
imp 34067 89
imp 34044 34068
imp 34069 89
= 4170 5
imp 34071 89
all 34072
imp 34073 89
imp 34070 34074
imp 34043 34075
imp 34041 34076
imp 34037 34077
imp 1573 34078
imp 3226 34079
all 34080
= 695 720
imp 34082 89
all 34083
imp 34084 89
= 6181 17
imp 34086 89
all 34087
imp 34088 89
+ 542 17
= 34090 5
imp 1123 206
= 5920 394
imp 1937 5948
imp 34094 89
imp 34095 89
imp 34093 34096
imp 34097 89
imp 34098 89
all 34099
imp 34100 89
imp 34101 89
all 34102
imp 34103 89
imp 34104 89
all 34105
imp 34106 89
imp 34107 89
all 34108
imp 34109 89
imp 34041 34110
imp 34111 89
imp 34092 34112
imp 34113 89
= 1889 5
imp 34115 89
all 34116
imp 34117 89
imp 34114 34118
imp 34091 34119
imp 34089 34120
imp 34085 34121
imp 5516 34122
imp 21253 34123
all 34124
all 34125
= 695 800
imp 34127 89
all 34128
imp 34129 89
= 6379 17
imp 34131 89
all 34132
imp 34133 89
= 4546 5
imp 34135 89
all 34136
imp 34137 89
imp 3126 34138
imp 3096 34139
imp 34134 34140
imp 34130 34141
imp 6730 34142
imp 11291 34143
all 34144
all 34145
all 34146
spec 3140 142 5350
spec 34147 127 34148
spec 34126 1 34149
spec 34081 17 34150
spec 34033 5 34151
mp 3091 34152 5350
mp 2060 34153 5350
imp 34001 144
imp 2005 206
imp 34156 89
imp 34155 34157
imp 34158 89
imp 34159 11079
spec 34160 1 5350
mp 33940 34161 5350
mp 2756 34154 34162
mp 33987 34163 5350
mp 33936 5350 5350
intro 34165
intro 34166
mp 33939 5350 34167
intro 34168
dne 34169
= 143 591
imp 34171 89
all 34172
imp 34173 89
= 1797 593
imp 34175 89
all 34176
imp 34177 89
= 799 5
imp 34179 89
all 34180
imp 34181 89
imp 34182 13486
imp 34178 34183
imp 123 11084
imp 34048 34185
all 34186
spec 140 127 5350
spec 34187 313 34188
spec 34184 17 34189
spec 117 127 5350
mp 34174 34190 34191
imp 11084 34182
imp 33991 34193
= 1569 5
imp 34195 89
all 34196
imp 34197 89
imp 123 34198
imp 25349 34199
all 34200
spec 140 313 5350
spec 34201 142 34202
spec 34194 17 34203
mp 2060 34204 5350
mp 33987 34205 5350
mp 1331 34192 34206
mp 147 34170 34207
mp 129 34164 34208
mp 33983 34209 5350
mp 33960 5350 34210
intro 34211
gen 34212
mp 33942 33956 34213
intro 34214
dne 34215
intro 34216
gen 34217
intro 34218
intro 34219
intro 34220
intro 34221
gen 34222
gen 34223
gen 34224
mp 3194 33935 34225
intro 34226
imp 1153 89
all 34228
spec 1067 5 5350
= 2471 17
imp 34231 89
all 34232
imp 34233 89
= 695 839
imp 34235 89
all 34236
imp 34237 89
+ 844 127
= 17 34239
imp 34240 89
all 34241
imp 34242 89
imp 34243 89
imp 34238 34244
imp 34245 89
imp 34246 89
imp 836 34247
imp 34248 89
imp 34249 89
imp 770 34250
imp 34251 89
imp 34252 89
all 34253
imp 34254 89
imp 34255 89
all 34256
imp 34257 89
imp 34258 89
all 34259
spec 1067 142 5350
= 4170 127
imp 34262 89
all 34263
imp 34264 89
= 1889 142
imp 34266 89
all 34267
imp 34268 89
= 1889 2654
imp 34270 89
all 34271
imp 34272 89
imp 34273 34269
imp 34269 34273
imp 34275 89
imp 34274 34276
imp 21246 2909
all 34278
= 59 8356
imp 34280 89
all 34281
imp 34282 89
imp 34283 398
imp 398 34283
imp 34285 89
imp 34284 34286
imp 34287 89
imp 2934 34288
= 59 25562
imp 34290 89
all 34291
imp 34292 89
imp 34293 2873
imp 2873 34293
imp 34295 89
imp 34294 34296
imp 34297 89
imp 2934 34298
all 34299
spec 2946 127 5350
spec 34300 1 34301
spec 34289 549 34302
= 4546 17
imp 34304 89
all 34305
imp 34306 89
spec 196 542 5350
= 6379 549
imp 34309 89
all 34310
imp 34311 89
= 1198 800
imp 34313 89
all 34314
imp 34315 89
= 9772 5
imp 34317 89
all 34318
imp 34319 89
imp 34320 13517
imp 18252 34321
= 5987 17
imp 34323 89
all 34324
imp 34325 89
imp 123 12495
imp 34326 34327
all 34328
spec 140 872 5350
spec 34329 720 34330
spec 34322 542 34331
mp 34316 34332 5350
= 695 1349
imp 34334 89
all 34335
imp 34336 89
+ 1354 127
= 17 34338
imp 34339 89
all 34340
imp 34341 89
imp 34342 89
imp 34337 34343
imp 34344 89
imp 34345 89
imp 1346 34346
imp 34347 89
imp 34348 89
imp 770 34349
imp 34350 89
imp 34351 89
all 34352
imp 34353 89
imp 34354 89
all 34355
imp 34356 89
= 5972 5
imp 34358 89
all 34359
imp 34360 89
= 9772 720
imp 34362 89
all 34363
imp 34364 89
imp 34361 34365
imp 34357 34366
= 3705 5
imp 34368 89
all 34369
imp 34370 89
= 15972 17
imp 34372 89
all 34373
imp 34374 89
imp 34371 34375
imp 1023 34376
all 34377
spec 2995 720 5350
mp 11291 34379 5350
spec 34378 542 34380
spec 34367 5 34381
mp 1398 34382 5350
mp 34307 34383 5350
mp 34312 34333 34384
mp 27666 34308 34385
intro 34386
mp 11288 5350 5350
intro 34388
intro 34389
mp 11290 5350 34390
intro 34391
dne 34392
spec 11287 1 34393
mp 21246 34394 5350
mp 2968 34395 5350
subst 446 1 720 34396 5350
mp 34307 34387 34397
intro 34398
dne 34399
intro 34400
intro 34401
gen 34402
mp 34279 34303 34403
mp 34274 5350 5350
intro 34405
intro 34406
mp 34277 34404 34407
intro 34408
dne 34409
* 2654 17
= 1889 34411
imp 34412 89
all 34413
imp 34414 89
imp 34415 34273
imp 34273 34415
imp 34417 89
imp 34416 34418
imp 21246 2932
all 34420
* 8356 127
= 59 34422
imp 34423 89
all 34424
imp 34425 89
imp 34426 34283
imp 34283 34426
imp 34428 89
imp 34427 34429
imp 34430 89
imp 2981 34431
* 542 127
* 34433 17
= 59 34434
imp 34435 89
all 34436
imp 34437 89
= 59 34433
imp 34439 89
all 34440
imp 34441 89
imp 34438 34442
imp 34442 34438
imp 34444 89
imp 34443 34445
imp 34446 89
imp 2934 34447
all 34448
spec 2946 268 5350
spec 34449 5 34450
spec 34432 549 34451
= 4546 127
imp 34453 89
all 34454
imp 34455 89
spec 196 549 5350
= 6379 720
imp 34458 89
all 34459
imp 34460 89
imp 34320 12495
imp 5991 34462
spec 20566 720 20567
spec 34463 549 34464
mp 5723 34465 5350
= 695 1837
imp 34467 89
all 34468
imp 34469 89
+ 1842 127
= 17 34471
imp 34472 89
all 34473
imp 34474 89
imp 34475 89
imp 34470 34476
imp 34477 89
imp 34478 89
imp 1834 34479
imp 34480 89
imp 34481 89
imp 770 34482
imp 34483 89
imp 34484 89
all 34485
imp 34486 89
imp 34487 89
all 34488
imp 34489 89
= 9772 800
imp 34491 89
all 34492
imp 34493 89
imp 34361 34494
imp 34490 34495
spec 34378 549 34380
spec 34496 17 34497
mp 1374 34498 5350
mp 34456 34499 5350
mp 34461 34466 34500
mp 27722 34457 34501
intro 34502
subst 527 1 720 34396 5350
mp 34456 34503 34504
intro 34505
dne 34506
intro 34507
intro 34508
gen 34509
mp 34421 34452 34510
mp 34416 5350 5350
intro 34512
intro 34513
mp 34419 34511 34514
intro 34515
dne 34516
* 59 127
* 268 5
* 69 142
= 34520 1
* 1 33133
= 1 34411
= 34411 1
* 33147 5
* 18334 17
= 34526 1
* 1 163
* 5 161
= 34529 59
refl 34528
law 34531
subst 34530 163 33133 33158 34532
* 18334 1
* 5 2656
= 34534 34535
spec 86 1 5350
spec 85 127 34537
spec 34536 5 34538
subst 34527 34528 34522 34533 34539
= 34411 27660
spec 33156 1 33157
refl 34519
law 34543
subst 34541 268 33147 34542 34544
subst 34524 34525 34522 34540 34545
subst 34523 34519 34522 34546 34544
* 64 127
* 33128 1
* 5 70
= 34549 34550
spec 85 5 34537
spec 34551 127 34552
= 34520 18335
= 70 27660
spec 66 5 5350
spec 34555 1 34556
refl 34518
law 34558
subst 34554 59 64 34557 34559
subst 34521 34548 34522 34553 34560
subst 34521 34522 34519 34547 34561
= 1 34520
= 14233 142
= 799 549
imp 34565 89
all 34566
imp 34567 89
imp 34568 2800
= 5915 394
imp 34570 89
all 34571
imp 34572 89
= 5920 720
imp 2030 16848
imp 34575 89
imp 34576 89
imp 34574 34577
imp 34578 89
imp 34579 89
all 34580
imp 34581 89
imp 34582 89
all 34583
imp 34584 89
imp 34585 89
all 34586
imp 34587 89
imp 34588 89
all 34589
imp 34590 89
imp 34573 34591
imp 34592 89
imp 34569 34593
imp 34594 89
imp 4387 1203
= 6181 542
imp 34597 89
all 34598
imp 34599 89
= 6186 800
imp 1743 27731
imp 34602 89
imp 34603 89
imp 34601 34604
imp 34605 89
imp 34606 89
all 34607
imp 34608 89
imp 34609 89
all 34610
imp 34611 89
imp 34612 89
all 34613
imp 34614 89
imp 34615 89
all 34616
imp 34617 89
imp 34600 34618
imp 34619 89
imp 34596 34620
imp 34621 89
= 14269 394
= 1569 839
imp 34624 89
all 34625
imp 34626 89
+ 844 542
= 17 34628
imp 34629 89
all 34630
imp 34631 89
imp 34632 89
imp 34627 34633
imp 34634 89
imp 34635 89
imp 836 34636
imp 34637 89
imp 34638 89
imp 770 34639
imp 34640 89
imp 34641 89
all 34642
imp 34643 89
imp 34644 89
all 34645
imp 34646 89
= 695 803
imp 34648 89
all 34649
imp 34650 89
+ 808 127
= 17 34652
imp 34653 89
all 34654
imp 34655 89
imp 34656 89
imp 34651 34657
imp 34658 89
imp 34659 89
imp 798 34660
imp 34661 89
imp 34662 89
imp 770 34663
imp 34664 89
imp 34665 89
all 34666
imp 34667 89
imp 34668 89
all 34669
imp 34670 89
* 70 142
= 34672 127
imp 34671 34673
imp 1374 34674
imp 34647 34675
imp 34623 34676
imp 34622 34677
imp 34316 8635
= 6384 829
imp 6409 8723
imp 34681 89
imp 34682 89
imp 1248 34683
imp 34684 89
imp 34685 89
imp 34680 34686
imp 34687 89
imp 34688 89
all 34689
imp 34690 89
imp 34691 89
all 34692
imp 34693 89
imp 34694 89
all 34695
imp 34696 89
imp 34697 89
all 34698
imp 34699 89
imp 34312 34700
imp 34701 89
imp 34679 34702
imp 34703 89
= 14305 542
= 1198 803
imp 34706 89
all 34707
imp 34708 89
+ 808 549
= 17 34710
imp 34711 89
all 34712
imp 34713 89
imp 34714 89
imp 34709 34715
imp 34716 89
imp 34717 89
imp 798 34718
imp 34719 89
imp 34720 89
imp 770 34721
imp 34722 89
imp 34723 89
all 34724
imp 34725 89
imp 34726 89
all 34727
imp 34728 89
= 1399 142
imp 34357 34730
imp 1862 34731
imp 34729 34732
imp 34705 34733
imp 34704 34734
all 34735
imp 18252 13605
= 9777 771
imp 9802 16952
imp 34739 89
imp 34740 89
imp 5889 34741
imp 34742 89
imp 34743 89
imp 34738 34744
imp 34745 89
imp 34746 89
all 34747
imp 34748 89
imp 34749 89
all 34750
imp 34751 89
imp 34752 89
all 34753
imp 34754 89
imp 34755 89
all 34756
imp 34757 89
imp 34365 34758
imp 34759 89
imp 34737 34760
imp 34761 89
= 25597 549
imp 34490 1680
imp 1285 34764
imp 1374 34765
imp 34763 34766
imp 34762 34767
all 34768
all 34769
imp 20051 16553
= 15972 800
imp 34772 89
all 34773
imp 34774 89
= 16879 1257
imp 16904 16560
imp 34777 89
imp 34778 89
imp 6151 34779
imp 34780 89
imp 34781 89
imp 34776 34782
imp 34783 89
imp 34784 89
all 34785
imp 34786 89
imp 34787 89
all 34788
imp 34789 89
imp 34790 89
all 34791
imp 34792 89
imp 34793 89
all 34794
imp 34795 89
imp 34775 34796
imp 34797 89
imp 34771 34798
imp 34799 89
imp 899 5621
imp 5945 34801
imp 2030 34802
imp 34574 34803
imp 34800 34804
all 34805
all 34806
all 34807
imp 4924 1203
= 15976 829
imp 34810 89
all 34811
imp 34812 89
= 17020 1220
imp 5039 32082
imp 34815 89
imp 34816 89
imp 34814 34817
imp 34818 89
imp 34819 89
all 34820
imp 34821 89
imp 34822 89
all 34823
imp 34824 89
imp 34825 89
all 34826
imp 34827 89
imp 34828 89
all 34829
imp 34830 89
imp 34813 34831
imp 34832 89
imp 34809 34833
imp 34834 89
imp 6211 1316
imp 1743 34836
imp 34601 34837
imp 34835 34838
all 34839
all 34840
all 34841
all 34842
imp 16411 1203
imp 3940 1294
imp 34845 89
imp 34846 89
imp 16417 34847
imp 34848 89
imp 34849 89
all 34850
imp 34851 89
imp 34852 89
all 34853
imp 34854 89
imp 34855 89
all 34856
imp 34857 89
imp 34858 89
all 34859
imp 34860 89
imp 16416 34861
imp 34862 89
imp 34844 34863
imp 34864 89
= 752 829
imp 1248 1317
imp 34866 34867
imp 34865 34868
all 34869
all 34870
all 34871
all 34872
all 34873
spec 1326 142 5350
spec 34874 542 34875
spec 34843 127 34876
spec 34808 394 34877
spec 34770 17 34878
spec 34736 5 34879
spec 34678 1 34880
mp 34595 34881 5350
mp 34564 34882 5350
mp 1513 34883 5350
mp 1398 34884 5350
mp 34258 34885 5350
subst 34563 34518 17 34886 34559
imp 34258 34138
= 6181 394
imp 34889 89
all 34890
imp 34891 89
= 6379 5
imp 34893 89
all 34894
imp 34895 89
imp 1023 34361
all 34897
imp 34896 34898
imp 6377 34899
spec 3079 549 5350
spec 34900 142 34901
spec 13619 549 13624
mp 13617 34903 13626
mp 21242 5350 5350
intro 34905
intro 34906
mp 21252 5350 34907
intro 34908
dne 34909
mp 21242 34904 34910
mp 6179 34902 34911
mp 34892 34912 5350
spec 34888 17 34913
mp 1513 34914 5350
subst 34138 17 34518 34887 34915
subst 34138 34518 34519 34562 34916
mp 34415 34517 34917
mp 34273 34410 34918
mp 34269 5350 34919
intro 34920
gen 34921
mp 34260 34261 34922
intro 34923
dne 34924
mp 34265 5350 34925
intro 34926
gen 34927
mp 34260 34261 34928
intro 34929
dne 34930
mp 34234 5350 34931
intro 34932
gen 34933
mp 34229 34230 34934
intro 34935
dne 34936
intro 34937
intro 34938
intro 34939
intro 34940
intro 34941
intro 34942
gen 34943
gen 34944
gen 34945
gen 34946
gen 34947
mp 3141 34227 34948
intro 34949
imp 899 89
all 34951
spec 1067 17 5350
= 2656 17
imp 34954 89
all 34955
imp 34956 89
imp 2522 3130
imp 33960 34958
imp 2522 34027
imp 34234 34960
all 34961
spec 2845 127 5350
spec 34962 1 34963
spec 34959 5 34964
= 695 1488
imp 34966 89
all 34967
imp 34968 89
+ 1493 127
= 17 34970
imp 34971 89
all 34972
imp 34973 89
imp 34974 89
imp 34969 34975
imp 34976 89
imp 34977 89
imp 1486 34978
imp 34979 89
imp 34980 89
imp 770 34981
imp 34982 89
imp 34983 89
all 34984
imp 34985 89
imp 34986 89
all 34987
imp 34988 89
imp 34989 3130
imp 1795 34990
spec 2999 127 5350
spec 34991 1 34992
mp 389 34993 5350
mp 899 34994 5350
mp 3185 34965 34995
imp 899 2522
imp 1961 34997
imp 34989 2522
imp 864 34999
all 35000
imp 1398 3068
all 35002
all 35003
imp 13486 35004
spec 3073 127 5350
spec 35005 17 35006
mp 147 35007 5350
spec 35001 1 35008
spec 34998 5 35009
mp 899 35010 5350
mp 1191 35011 5350
mp 298 34996 35012
mp 34957 5350 35013
intro 35014
gen 35015
mp 34952 34953 35016
intro 35017
dne 35018
intro 35019
gen 35020
intro 35021
intro 35022
gen 35023
gen 35024
mp 3080 34950 35025
intro 35026
+ 800 394
= 184 35028
imp 35029 89
all 35030
imp 35031 89
imp 35032 795
all 35033
all 35034
s 1718
* 35036 5
s 35037
= 592 35038
imp 35039 89
all 35040
imp 35041 89
* 1 35038
+ 35043 142
= 17 35044
imp 35045 89
all 35046
imp 35047 89
imp 35048 89
imp 35042 35049
imp 35050 89
imp 35051 89
imp 35035 35052
imp 35053 89
imp 35054 89
imp 770 35055
imp 35056 89
imp 35057 89
all 35058
imp 35059 89
imp 35060 89
all 35061
imp 35062 89
+ 829 542
= 184 35064
imp 35065 89
all 35066
imp 35067 89
imp 35068 795
all 35069
all 35070
s 18446
* 35072 5
s 35073
= 695 35074
imp 35075 89
all 35076
imp 35077 89
* 1 35074
+ 35079 127
= 17 35080
imp 35081 89
all 35082
imp 35083 89
imp 35084 89
imp 35078 35085
imp 35086 89
imp 35087 89
imp 35071 35088
imp 35089 89
imp 35090 89
imp 770 35091
imp 35092 89
imp 35093 89
all 35094
imp 35095 89
imp 35096 89
all 35097
imp 35098 89
imp 35099 3185
+ 771 542
= 184 35101
imp 35102 89
all 35103
imp 35104 89
imp 35105 795
all 35106
all 35107
s 14341
* 35109 5
s 35110
= 695 35111
imp 35112 89
all 35113
imp 35114 89
* 1 35111
+ 35116 127
= 17 35117
imp 35118 89
all 35119
imp 35120 89
imp 35121 89
imp 35115 35122
imp 35123 89
imp 35124 89
imp 35108 35125
imp 35126 89
imp 35127 89
imp 770 35128
imp 35129 89
imp 35130 89
all 35131
imp 35132 89
imp 35133 89
all 35134
imp 35135 89
imp 35136 3130
all 35137
+ 1257 542
= 184 35139
imp 35140 89
all 35141
imp 35142 89
imp 35143 795
all 35144
all 35145
s 25630
* 35147 5
s 35148
= 695 35149
imp 35150 89
all 35151
imp 35152 89
* 1 35149
+ 35154 127
= 17 35155
imp 35156 89
all 35157
imp 35158 89
imp 35159 89
imp 35153 35160
imp 35161 89
imp 35162 89
imp 35146 35163
imp 35164 89
imp 35165 89
imp 770 35166
imp 35167 89
imp 35168 89
all 35169
imp 35170 89
imp 35171 89
all 35172
imp 35173 89
imp 35174 2640
all 35175
all 35176
imp 34258 35177
spec 3042 142 5350
spec 35178 17 35179
mp 1513 35180 5350
spec 35138 1 35181
spec 35100 5 35182
imp 541 795
all 35184
all 35185
* 313 5
s 35187
= 799 35188
imp 35189 89
all 35190
imp 35191 89
* 1 35188
+ 35193 394
= 17 35194
imp 35195 89
all 35196
imp 35197 89
imp 35198 89
imp 35192 35199
imp 35200 89
imp 35201 89
imp 35186 35202
imp 35203 89
imp 35204 89
imp 770 35205
imp 35206 89
imp 35207 89
all 35208
imp 35209 89
imp 35210 89
all 35211
imp 35212 89
= 1 505
refl 143
law 35215
subst 35214 143 127 5350 35216
subst 35213 127 143 35217 5350
mp 35063 35183 35218
mp 272 5350 35219
intro 35220
gen 35221
mp 146 5350 35222
intro 35223
dne 35224
intro 35225
intro 35226
gen 35227
gen 35228
intro 35229
gen 35230
gen 35231
mp 3074 35027 35232
intro 35233
+ 720 872
= 184 35235
imp 35236 89
all 35237
imp 35238 89
imp 35239 795
all 35240
all 35241
+ 542 591
s 35243
* 35244 5
s 35245
= 695 35246
imp 35247 89
all 35248
imp 35249 89
* 1 35246
+ 35251 127
= 17 35252
imp 35253 89
all 35254
imp 35255 89
imp 35256 89
imp 35250 35257
imp 35258 89
imp 35259 89
imp 35242 35260
imp 35261 89
imp 35262 89
imp 770 35263
imp 35264 89
imp 35265 89
all 35266
imp 35267 89
imp 35268 89
all 35269
imp 35270 89
imp 35271 2640
all 35272
imp 3039 35273
all 35274
= 184 19597
imp 35276 89
all 35277
imp 35278 89
imp 35279 795
all 35280
all 35281
* 15757 5
s 35283
= 695 35284
imp 35285 89
all 35286
imp 35287 89
* 1 35284
+ 35289 127
= 17 35290
imp 35291 89
all 35292
imp 35293 89
imp 35294 89
imp 35288 35295
imp 35296 89
imp 35297 89
imp 35282 35298
imp 35299 89
imp 35300 89
imp 770 35301
imp 35302 89
imp 35303 89
all 35304
imp 35305 89
imp 35306 89
all 35307
imp 35308 89
imp 35309 2522
all 35310
ind 3039
imp 2763 2640
spec 2907 5 5350
spec 35313 1 35314
= 799 874
imp 35316 89
all 35317
imp 35318 89
+ 879 394
= 17 35320
imp 35321 89
all 35322
imp 35323 89
imp 35324 89
imp 35319 35325
imp 35326 89
imp 35327 89
imp 871 35328
imp 35329 89
imp 35330 89
imp 770 35331
imp 35332 89
imp 35333 89
all 35334
imp 35335 89
imp 35336 89
all 35337
imp 35338 89
imp 899 2763
imp 35339 35340
imp 34989 119
imp 1961 35342
all 35343
spec 1195 17 5350
spec 35344 5 35345
spec 35341 1 35346
mp 1191 35347 5350
= 592 35188
imp 35349 89
all 35350
imp 35351 89
+ 35193 142
= 17 35353
imp 35354 89
all 35355
imp 35356 89
imp 35357 89
imp 35352 35358
imp 35359 89
imp 35360 89
imp 35186 35361
imp 35362 89
imp 35363 89
imp 770 35364
imp 35365 89
imp 35366 89
all 35367
imp 35368 89
imp 35369 89
all 35370
imp 35371 89
+ 17 0
add0 17
law 35374
subst 35372 35373 17 35375 5350
mp 1153 35348 35376
mp 119 35315 35377
intro 35378
gen 35379
mp 35311 35312 35380
+ 800 549
= 184 35382
imp 35383 89
all 35384
imp 35385 89
imp 35386 795
all 35387
all 35388
+ 549 394
s 35390
* 35391 5
s 35392
= 695 35393
imp 35394 89
all 35395
imp 35396 89
* 1 35393
+ 35398 127
= 17 35399
imp 35400 89
all 35401
imp 35402 89
imp 35403 89
imp 35397 35404
imp 35405 89
imp 35406 89
imp 35389 35407
imp 35408 89
imp 35409 89
imp 770 35410
imp 35411 89
imp 35412 89
all 35413
imp 35414 89
imp 35415 89
all 35416
imp 35417 89
s 148
* 35419 1
= 5 35420
imp 35421 89
imp 35418 35422
imp 35423 89
imp 35424 89
all 35425
s 3001
= 184 35427
imp 35428 89
all 35429
imp 35430 89
imp 35431 795
all 35432
all 35433
s 3010
* 35435 5
s 35436
= 695 35437
imp 35438 89
all 35439
imp 35440 89
* 1 35437
+ 35442 127
= 17 35443
imp 35444 89
all 35445
imp 35446 89
imp 35447 89
imp 35441 35448
imp 35449 89
imp 35450 89
imp 35434 35451
imp 35452 89
imp 35453 89
imp 770 35454
imp 35455 89
imp 35456 89
all 35457
imp 35458 89
imp 35459 89
all 35460
imp 35461 89
s 35382
= 184 35463
imp 35464 89
all 35465
imp 35466 89
imp 35467 795
all 35468
all 35469
s 35391
* 35471 5
s 35472
= 695 35473
imp 35474 89
all 35475
imp 35476 89
* 1 35473
+ 35478 127
= 17 35479
imp 35480 89
all 35481
imp 35482 89
imp 35483 89
imp 35477 35484
imp 35485 89
imp 35486 89
imp 35470 35487
imp 35488 89
imp 35489 89
imp 770 35490
imp 35491 89
imp 35492 89
all 35493
imp 35494 89
imp 35495 89
all 35496
imp 35497 89
+ 829 720
= 184 35499
imp 35500 89
all 35501
imp 35502 89
imp 35503 795
all 35504
all 35505
* 35427 5
s 35507
= 695 35508
imp 35509 89
all 35510
imp 35511 89
* 1 35508
+ 35513 127
= 17 35514
imp 35515 89
all 35516
imp 35517 89
imp 35518 89
imp 35512 35519
imp 35520 89
imp 35521 89
imp 35506 35522
imp 35523 89
imp 35524 89
imp 770 35525
imp 35526 89
imp 35527 89
all 35528
imp 35529 89
imp 35530 89
all 35531
imp 35532 89
s 752
* 35534 1
= 5 35535
imp 35536 89
imp 35533 35537
imp 35538 89
imp 35539 89
all 35540
imp 35541 89
imp 35498 35542
spec 1163 150 5350
spec 35543 1 35544
+ 127 6
s 150
+ 142 183
= 35548 1
+ 5 127
+ 51 35550
= 1 35419
= 35419 1
+ 35550 51
+ 2453 51
= 35555 1
+ 5 33837
+ 17 246
+ 51 25
= 35558 35559
+ 127 8
+ 5 128
= 35561 35562
all 35563
spec 34 5 5350
spec 35564 51 35565
spec 35560 127 35566
+ 127 51
+ 5 35568
+ 142 51
+ 17 35570
= 35571 25
spec 33197 51 33198
refl 35569
law 35574
subst 35572 35568 33837 35573 35575
+ 2453 1
+ 17 143
= 35577 35578
= 174 35561
all 35580
spec 23 5 5350
spec 35581 127 35582
spec 35579 51 35583
subst 35556 35569 35557 35576 35584
subst 35556 35557 35551 35567 35585
s 35550
= 1 35555
+ 35550 0
s 35589
+ 2453 0
s 35591
= 35592 208
add0 35550
law 35594
refl 35590
law 35596
subst 35593 35589 35550 35595 35597
addS 35550 0
law 35599
subst 35556 35590 35587 35598 35600
refl 35554
law 35602
subst 35588 35554 35587 35601 35603
= 35419 208
spec 33197 5 33198
refl 35547
law 35607
subst 35605 150 35550 35606 35608
subst 35553 35587 35554 35604 35609
subst 35553 35554 35551 35586 35610
subst 35552 35547 35551 35611 35608
+ 127 33757
+ 142 33767
= 35614 1
+ 51 150
+ 51 148
= 35617 246
refl 35616
law 35619
subst 35618 150 35550 35606 35620
+ 142 246
+ 51 143
= 35622 35623
+ 394 8
+ 5 1797
= 35625 35626
all 35627
spec 34 127 5350
spec 35628 51 35629
spec 35624 5 35630
subst 35615 35616 35551 35621 35631
= 35548 143
= 183 1
spec 19894 51 19895
+ 17 51
= 1 35636
= 35636 1
s 35373
= 35639 208
add0 5
law 35641
refl 33802
law 35643
subst 35640 33801 5 35642 35644
addS 5 0
law 35646
subst 35638 33802 6 35645 35647
refl 33797
law 35649
subst 35637 33797 6 35648 35650
subst 35634 33797 33757 35635 35651
refl 35546
law 35653
subst 35633 6 33757 35652 35654
subst 35549 35613 35551 35632 35655
subst 35549 35551 35547 35612 35656
subst 35372 35546 35547 35657 5350
mp 35462 35545 35658
subst 2592 5 35420 5350 16401
* 1 35419
* 5 35534
= 35662 1
+ 27660 18335
+ 1 35664
* 35534 5
= 1 35666
= 35666 1
+ 51 2453
* 35669 1
+ 127 394
+ 51 35671
* 35672 5
= 35673 1
* 2453 1
+ 55 35675
* 35671 5
+ 756 35677
= 35678 1
+ 1 35675
+ 5 35677
= 35681 8
= 35677 1
+ 70 2656
+ 163 2371
= 35685 1
+ 27660 2656
+ 33133 2371
+ 33133 1
= 35688 35689
= 2373 19892
spec 66 142 5350
spec 35691 1 35692
refl 35687
law 35694
subst 35690 2656 18335 35693 35695
+ 1 2371
= 35685 35697
spec 33148 1 33149
refl 35684
law 35700
subst 35698 70 27660 35699 35701
subst 35686 35687 35664 35696 35702
* 35671 1
+ 268 2373
= 35704 35705
spec 33190 142 33191
spec 35706 1 35707
subst 35683 35684 35664 35703 35708
refl 35680
law 35710
subst 35682 35675 35664 35709 35711
+ 1 35677
= 35678 35713
refl 35676
law 35715
subst 35714 55 1 27851 35716
subst 35679 35680 35665 35712 35717
* 35672 1
+ 55 35704
= 35719 35720
* 33757 1
+ 55 59
= 35722 35723
all 35724
spec 80 51 5350
spec 35725 2453 35726
spec 35721 1 35727
subst 35674 35676 35665 35718 35728
= 35666 64
= 35534 1
+ 35671 51
= 35732 1
+ 51 142
+ 17 35734
+ 127 246
+ 51 128
= 35736 35737
+ 142 8
+ 5 143
= 35739 35740
all 35741
spec 34 17 5350
spec 35742 51 35743
spec 35738 142 35744
+ 127 15749
= 35746 128
+ 1 394
= 1797 35748
spec 15 142 5350
spec 35749 51 35750
refl 35571
law 35752
subst 35747 35570 35734 35751 35753
+ 35671 1
+ 127 1797
= 35755 35756
+ 33186 1
= 35758 35739
all 35759
spec 23 17 5350
spec 35760 142 35761
spec 35757 51 35762
subst 35733 35571 35735 35754 35763
subst 35733 35735 35669 35745 35764
s 2453
= 1 35732
+ 35671 0
s 35768
= 35769 208
add0 2453
law 35771
refl 35592
law 35773
subst 35770 35591 2453 35772 35774
addS 2453 0
law 35776
subst 35733 35592 35766 35775 35777
refl 35555
law 35779
subst 35767 35555 35766 35778 35780
= 35534 208
spec 35749 17 35750
refl 35419
law 35784
subst 35782 148 2453 35783 35785
subst 35731 35766 35555 35781 35786
subst 35731 35555 35669 35765 35787
refl 35420
law 35789
subst 35730 35419 35669 35788 35790
subst 35668 35670 35665 35729 35791
subst 35667 35420 35665 35792 35790
* 1 35669
* 5 35672
= 35795 1
* 1 2453
+ 52 35797
* 5 35671
+ 24201 35799
= 35800 1
+ 1 35797
+ 5 35799
= 35803 8
* 5 128
+ 33133 59
= 35805 35806
spec 74 1 5350
spec 73 17 35808
spec 35807 142 35809
refl 35802
law 35811
subst 35804 35797 35664 35810 35812
+ 1 35799
= 35800 35814
spec 53 1 5350
refl 35798
law 35817
subst 35815 52 1 35816 35818
subst 35801 35802 35665 35813 35819
* 5 246
+ 24201 59
= 35821 35822
spec 73 51 35808
spec 35823 2453 35824
subst 35796 35798 35665 35820 35825
= 35662 59
refl 35661
law 35828
subst 35827 35419 35669 35788 35829
subst 35663 35794 35665 35826 35830
subst 35663 35665 35420 35793 35831
= 2373 69
imp 35833 89
all 35834
imp 35835 89
imp 33960 35836
= 2471 69
imp 35838 89
all 35839
imp 35840 89
imp 34234 35841
all 35842
spec 279 127 5350
spec 35843 1 35844
spec 35837 35419 35845
imp 35533 3130
spec 35847 1 5350
mp 35418 35848 5350
mp 3185 35846 35849
subst 3130 35661 35420 35832 35850
subst 3130 35420 5 35660 35851
intro 35852
mp 35421 5350 5350
intro 35854
intro 35855
mp 35423 5350 35856
intro 35857
dne 35858
mp 35421 35853 35859
intro 35860
mp 35418 5350 5350
intro 35862
intro 35863
mp 35423 5350 35864
intro 35865
dne 35866
mp 35418 35861 35867
intro 35868
mp 35424 35869 5350
mp 34957 5350 35870
intro 35871
gen 35872
mp 35426 35659 35873
intro 35874
dne 35875
intro 35876
gen 35877
intro 35878
gen 35879
mp 35275 35381 35880
intro 35881
gen 35882
gen 35883
mp 3043 35234 35884
intro 35885
= 17 208
imp 35887 89
all 35888
spec 367 5 5350
mp 255 35890 5350
= 17 58
imp 35892 89
imp 1023 35893
imp 35894 89
imp 35895 89
all 35896
= 184 593
imp 35898 89
all 35899
imp 35900 89
imp 35901 795
all 35902
all 35903
* 8622 5
s 35905
= 592 35906
imp 35907 89
all 35908
imp 35909 89
* 1 35906
+ 35911 142
= 17 35912
imp 35913 89
all 35914
imp 35915 89
imp 35916 89
imp 35910 35917
imp 35918 89
imp 35919 89
imp 35904 35920
imp 35921 89
imp 35922 89
imp 770 35923
imp 35924 89
imp 35925 89
all 35926
imp 35927 89
imp 35928 89
all 35929
imp 35930 89
spec 1163 1 5350
spec 1162 5 35932
subst 35213 17 208 5350 5350
mp 35931 35933 35934
spec 2679 1 5350
= 2654 1
subst 2573 17 58 5350 16505
= 2654 64
refl 268
law 35940
subst 35939 127 6 5350 35941
subst 35937 58 17 35938 35942
mp 269 35936 35943
intro 35944
intro 35945
mp 35892 5350 5350
intro 35947
intro 35948
mp 35894 5350 35949
intro 35950
dne 35951
mp 35892 35946 35952
intro 35953
mp 1023 5350 5350
intro 35955
intro 35956
mp 35894 5350 35957
intro 35958
dne 35959
mp 1023 35954 35960
intro 35961
mp 35895 35962 5350
mp 2681 5350 35963
intro 35964
gen 35965
mp 35897 35935 35966
intro 35967
dne 35968
mp 272 5350 35969
intro 35970
gen 35971
mp 35889 35891 35972
intro 35973
dne 35974
intro 35975
intro 35976
gen 35977
gen 35978
mp 3000 35886 35979
intro 35980
= 128 183
imp 35982 89
all 35983
imp 35984 89
imp 2640 35985
imp 1119 35986
all 35987
imp 2993 35988
all 35989
imp 2522 33077
imp 1092 35991
all 35992
ind 2993
= 70 51
imp 35995 89
all 35996
imp 35997 89
spec 2977 5 5350
mp 3204 35999 5350
spec 1094 1 5350
mp 1092 36001 5350
subst 2640 1 51 36002 5350
mp 35998 36000 36003
intro 36004
dne 36005
intro 36006
intro 36007
gen 36008
mp 35993 35994 36009
= 184 1197
imp 36011 89
all 36012
imp 36013 89
imp 36014 795
all 36015
all 36016
* 2122 5
s 36018
= 695 36019
imp 36020 89
all 36021
imp 36022 89
* 1 36019
+ 36024 127
= 17 36025
imp 36026 89
all 36027
imp 36028 89
imp 36029 89
imp 36023 36030
imp 36031 89
imp 36032 89
imp 36017 36033
imp 36034 89
imp 36035 89
imp 770 36036
imp 36037 89
imp 36038 89
all 36039
imp 36040 89
imp 36041 89
all 36042
imp 36043 89
= 5 318
imp 36045 89
imp 899 36046
imp 36047 89
imp 36048 89
all 36049
imp 36050 89
imp 36044 36051
spec 1163 5 5350
spec 36052 1 36053
mp 1119 36054 5350
= 143 313
imp 36056 89
all 36057
imp 36058 89
= 2656 313
imp 36060 89
all 36061
imp 36062 89
imp 36063 89
imp 665 13486
imp 34001 36065
spec 34187 17 34188
spec 36066 183 36067
imp 3130 34001
imp 899 36069
spec 36070 1 5350
mp 1153 36071 5350
= 2656 35187
imp 36073 89
all 36074
imp 36075 89
imp 36076 3185
imp 3185 36076
imp 36078 89
imp 36077 36079
= 59 591
imp 36081 89
all 36082
imp 36083 89
imp 36084 1093
imp 398 36085
all 36086
= 59 593
imp 36088 89
all 36089
imp 36090 89
imp 36091 1093
imp 298 36092
all 36093
* 591 17
= 59 36095
imp 36096 89
all 36097
imp 36098 89
imp 36099 298
imp 298 36099
imp 36101 89
imp 36100 36102
imp 36103 89
imp 36094 36104
= 59 872
imp 36106 89
all 36107
imp 36108 89
imp 36109 1093
imp 298 36110
all 36111
* 593 17
= 59 36113
imp 36114 89
all 36115
imp 36116 89
imp 36117 298
imp 298 36117
imp 36119 89
imp 36118 36120
imp 36121 89
imp 36112 36122
all 36123
spec 2989 183 5350
spec 36124 1 36125
spec 36105 127 36126
= 2373 591
imp 36128 89
all 36129
imp 36130 89
mp 3088 5350 5350
intro 36132
intro 36133
mp 3090 5350 36134
intro 36135
dne 36136
spec 3087 1 36137
mp 398 36138 5350
mp 2968 36139 5350
subst 36091 1 142 36140 5350
mp 36131 5350 36141
intro 36142
dne 36143
intro 36144
intro 36145
gen 36146
mp 36087 36127 36147
mp 36077 5350 5350
intro 36149
intro 36150
mp 36080 36148 36151
intro 36152
dne 36153
subst 3130 5 1154 5350 5350
mp 36076 36154 36155
mp 3185 36072 36156
mp 147 36068 36157
spec 117 17 5350
mp 33908 36158 36159
mp 36059 5350 36160
intro 36161
= 183 0
imp 36163 89
imp 207 13486
imp 3130 36165
spec 2950 127 5350
spec 36166 183 36167
mp 36063 36168 5350
nz 17
law 36170
mp 36164 36169 36171
mp 36059 5350 36172
intro 36173
mp 36064 36162 36174
intro 36175
dne 36176
intro 36177
mp 1155 5350 5350
intro 36179
intro 36180
mp 1157 5350 36181
intro 36182
dne 36183
mp 1155 36178 36184
intro 36185
mp 1153 5350 5350
intro 36187
intro 36188
mp 1157 5350 36189
intro 36190
dne 36191
mp 1153 36186 36192
intro 36193
mp 1158 36194 5350
mp 36059 5350 36195
intro 36196
gen 36197
mp 1160 36055 36198
intro 36199
dne 36200
intro 36201
intro 36202
gen 36203
intro 36204
gen 36205
mp 35990 36010 36206
intro 36207
gen 36208
mp 2996 35981 36209
intro 36210
imp 2897 298
imp 298 2897
imp 36213 89
imp 36212 36214
imp 398 1093
imp 298 36216
all 36217
* 127 142
= 59 36219
imp 36220 89
all 36221
imp 36222 89
imp 36223 446
imp 446 36223
imp 36225 89
imp 36224 36226
imp 36227 89
imp 36218 36228
= 59 161
imp 36230 89
all 36231
imp 36232 89
imp 36233 527
imp 527 36233
imp 36235 89
imp 36234 36236
imp 36237 89
imp 2934 36238
all 36239
spec 2946 5 5350
spec 36240 17 36241
spec 36229 1 36242
mp 2981 36243 5350
mp 36212 5350 5350
intro 36245
intro 36246
mp 36215 36244 36247
intro 36248
dne 36249
subst 2522 69 33128 33150 5350
mp 2897 36250 36251
intro 36252
mp 2982 5350 36253
= 1 378
refl 69
law 36256
subst 36255 69 33128 33150 36257
= 70 127
imp 36259 89
all 36260
imp 36261 89
= 70 163
imp 36263 89
all 36264
imp 36265 89
imp 36262 36266
spec 279 1 5350
spec 278 5 36268
spec 36267 17 36269
mp 298 36270 5350
subst 2522 33128 69 36258 36271
intro 36272
mp 2983 36254 36273
intro 36274
intro 36275
gen 36276
gen 36277
gen 36278
mp 2990 36211 36279
intro 36280
imp 24198 89
imp 2967 36282
spec 204 51 5350
spec 36283 1 36284
mp 2967 5350 5350
intro 36286
intro 36287
mp 2974 5350 36288
intro 36289
dne 36290
mp 2967 36285 36291
subst 2969 1 51 5350 24371
mp 24198 36292 36293
intro 36294
spec 2962 1 5350
mp 2919 36296 5350
mp 1093 36295 36297
intro 36298
intro 36299
gen 36300
mp 2978 36281 36301
intro 36302
spec 2960 1 5350
spec 2959 51 36304
mp 2919 36305 5350
spec 97 1 5350
mp 97 36306 36307
intro 36308
gen 36309
mp 2963 36303 36310
intro 36311
imp 1332 89
imp 294 2763
imp 136 36314
spec 229 5 5350
spec 36315 1 36316
imp 207 136
imp 2640 36318
spec 2950 5 5350
spec 36319 1 36320
mp 2522 36321 5350
mp 207 36322 5350
mp 123 36317 36323
spec 2950 1 5350
spec 2949 5 36325
mp 298 36326 5350
mp 36313 36327 5350
mp 219 36324 36328
mp 119 5350 36329
intro 36330
subst 2592 5 0 5350 16401
subst 119 0 5 36332 5350
intro 36333
= 48 17
imp 36335 89
all 36336
imp 36337 89
spec 2956 5 5350
subst 446 1 0 5350 5350
mp 36338 36339 36340
mp 1332 36334 36341
subst 2969 1 5 36342 24371
mp 119 5350 36343
intro 36344
mp 207 36331 36345
intro 36346
dne 36347
mp 119 5350 36348
intro 36349
subst 2969 1 0 5350 24371
subst 2763 0 1 36351 5350
intro 36352
spec 2956 1 5350
subst 298 5 0 5350 5350
mp 2955 36354 36355
mp 206 36353 36356
mp 119 5350 36357
intro 36358
mp 36313 36350 36359
intro 36360
dne 36361
intro 36362
intro 36363
gen 36364
gen 36365
mp 2961 36312 36366
intro 36367
= 1 16173
refl 48
law 36370
subst 36369 48 5 5350 36371
subst 2763 48 0 16523 36372
mp 1332 5350 36373
intro 36374
gen 36375
mp 2954 5350 36376
intro 36377
dne 36378
intro 36379
gen 36380
mp 2957 36368 36381
intro 36382
+ 163 1
= 36384 17
imp 36385 89
all 36386
imp 36387 89
= 128 163
imp 36389 89
all 36390
imp 36391 89
= 143 161
imp 36393 89
all 36394
imp 36395 89
= 162 5
imp 36397 89
all 36398
imp 36399 89
imp 36400 665
imp 36396 36401
imp 123 13486
imp 3095 36403
all 36404
spec 140 17 5350
spec 36405 70 36406
spec 36402 5 36407
= 143 2654
imp 36409 89
all 36410
imp 36411 89
imp 259 36412
spec 289 17 5350
spec 36413 1 36414
spec 33879 1 33880
spec 112 1 5350
mp 112 36416 36417
subst 206 0 1 5350 22818
mp 206 5350 36419
intro 36420
mp 13610 36418 36421
mp 259 36415 36422
mp 36392 36408 36423
= 163 1
imp 36425 36400
spec 125 70 5350
spec 36426 5 36427
mp 2519 36428 5350
mp 36388 36424 36429
intro 36430
* 17 0
mul0 17
law 36433
= 163 268
refl 70
law 36436
subst 36435 1 0 5350 36437
subst 36425 36432 0 36434 36438
= 1 163
subst 36440 70 5 5350 36437
subst 2763 70 0 36439 36441
mp 1332 5350 36442
intro 36443
mp 207 36431 36444
mp 132 5350 36445
intro 36446
gen 36447
mp 2521 5350 36448
intro 36449
dne 36450
intro 36451
intro 36452
gen 36453
gen 36454
mp 2951 36383 36455
intro 36456
spec 53 17 5350
= 59 163
imp 36459 89
all 36460
imp 36461 89
imp 446 2919
imp 298 36463
all 36464
imp 36465 89
imp 2915 36466
imp 36467 89
imp 36468 89
imp 97 36469
imp 36470 89
= 55 127
imp 36472 89
all 36473
imp 36474 89
imp 527 2919
imp 446 36476
all 36477
imp 36478 89
imp 36475 36479
imp 36480 89
imp 36481 89
imp 2915 36482
imp 36483 89
= 59 2747
imp 36485 89
all 36486
imp 36487 89
* 142 51
= 59 36489
imp 36490 89
all 36491
imp 36492 89
imp 36488 36493
imp 36233 36494
imp 36484 36495
= 55 142
imp 36497 89
all 36498
imp 36499 89
imp 398 2919
imp 527 36501
all 36502
imp 36503 89
imp 36500 36504
imp 36505 89
imp 36506 89
imp 36475 36507
imp 36508 89
= 59 24202
imp 36510 89
all 36511
imp 36512 89
imp 2892 36513
imp 2897 36514
imp 36509 36515
all 36516
imp 2873 527
imp 398 36518
all 36519
imp 36520 89
imp 2865 36521
imp 36522 89
imp 36523 89
imp 2869 36524
imp 36525 89
imp 2887 2897
imp 2892 36527
imp 36526 36528
all 36529
all 36530
spec 2904 1 5350
spec 2903 5 36532
spec 36531 51 36533
spec 36517 17 36534
spec 36496 1 36535
spec 2930 1 5350
spec 2929 5 36537
mp 2934 36538 5350
mp 36471 36536 36539
= 27660 70
spec 36460 17 5350
subst 36440 70 27660 35699 36437
mp 36541 36542 36543
intro 36544
mp 36462 36540 36545
mp 2938 36546 5350
subst 2522 24202 17 36458 36547
intro 36548
mp 2939 5350 36549
= 70 142
imp 36551 89
all 36552
imp 36553 89
= 70 2654
imp 36555 89
all 36556
imp 36557 89
imp 36554 36558
spec 278 17 36268
spec 36559 5 36560
mp 446 36561 5350
intro 36562
mp 2940 36550 36563
intro 36564
intro 36565
gen 36566
gen 36567
gen 36568
mp 2947 36457 36569
intro 36570
spec 97 5 5350
mp 2915 5350 36572
mp 97 5350 36307
spec 2907 1 5350
spec 2906 51 36575
imp 527 2932
spec 36577 1 5350
mp 446 36578 5350
mp 298 36579 5350
mp 1093 36576 36580
intro 36581
intro 36582
gen 36583
mp 2922 36574 36584
intro 36585
mp 2925 36573 36586
intro 36587
intro 36588
gen 36589
gen 36590
mp 2931 36571 36591
intro 36592
spec 92 5 5350
subst 2640 5 1 5350 36594
intro 36595
gen 36596
gen 36597
mp 2908 36593 36598
intro 36599
= 59 18325
imp 36601 89
all 36602
imp 36603 89
* 127 394
= 59 36605
imp 36606 89
all 36607
imp 36608 89
= 59 18342
imp 36610 89
all 36611
imp 36612 89
* 142 542
= 59 36614
imp 36615 89
all 36616
imp 36617 89
imp 36618 298
imp 36613 36619
all 36620
imp 36621 89
imp 36609 36622
imp 36623 89
imp 36624 89
imp 36604 36625
imp 36626 89
imp 36627 89
all 36628
= 59 18373
imp 36630 89
all 36631
imp 36632 89
imp 36633 2611
all 36634
imp 36635 89
imp 298 36636
imp 36637 89
imp 36638 89
imp 36613 36639
imp 36640 89
imp 36641 89
all 36642
imp 36643 89
spec 2840 18334 5350
spec 36644 33133 36645
= 70 36219
imp 36647 89
all 36648
imp 36649 89
= 268 36605
imp 36651 89
all 36652
imp 36653 89
= 268 18325
imp 36655 89
all 36656
imp 36657 89
mp 36624 5350 5350
intro 36659
intro 36660
mp 36626 5350 36661
intro 36662
dne 36663
mp 36621 5350 5350
intro 36665
intro 36666
mp 36623 36664 36667
intro 36668
dne 36669
spec 36620 17 36670
= 2883 2883
spec 36656 394 5350
refl 2883
law 36674
mp 36672 36673 36675
intro 36676
mp 36658 36671 36677
= 2888 2888
spec 36652 142 5350
refl 2888
law 36681
mp 36679 36680 36682
intro 36683
mp 36654 36678 36684
* 142 394
= 268 36686
imp 36687 89
all 36688
imp 36689 89
= 70 36686
imp 36691 89
all 36692
imp 36693 89
imp 2640 3185
imp 2681 36695
all 34959
spec 2845 17 5350
spec 36697 5 36698
spec 36696 36219 36699
= 268 36614
imp 36701 89
all 36702
imp 36703 89
= 268 18342
imp 36705 89
all 36706
imp 36707 89
* 394 549
= 59 36709
imp 36710 89
all 36711
imp 36712 89
imp 36713 446
imp 36633 36714
= 70 36614
imp 36716 89
all 36717
imp 36718 89
all 36715
imp 36720 89
imp 36719 36721
= 70 18342
imp 36723 89
all 36724
imp 36725 89
imp 36722 89
imp 36727 89
imp 36726 36728
mp 36727 5350 5350
intro 36730
intro 36731
mp 36729 5350 36732
intro 36733
dne 36734
mp 36720 5350 5350
intro 36736
intro 36737
mp 36722 36735 36738
intro 36739
dne 36740
spec 36715 17 36741
mp 36708 36742 5350
mp 36704 36743 5350
mp 272 36700 36744
* 394 542
= 59 36746
imp 36747 89
all 36748
imp 36749 89
* 8356 1
= 36751 2371
imp 36752 89
all 36753
imp 36754 89
imp 2522 36755
* 25562 1
= 36757 2469
imp 36758 89
all 36759
imp 36760 89
imp 2522 36761
all 36762
spec 2854 127 5350
spec 36763 1 36764
spec 36756 142 36765
imp 3754 2873
imp 3219 36767
= 2373 542
imp 36769 89
all 36770
imp 36771 89
all 36768
imp 36773 89
imp 36772 36774
= 2373 549
imp 36776 89
all 36777
imp 36778 89
imp 36775 89
imp 36780 89
imp 36779 36781
mp 36780 5350 5350
intro 36783
intro 36784
mp 36782 5350 36785
intro 36786
dne 36787
mp 36773 5350 5350
intro 36789
intro 36790
mp 36775 36788 36791
intro 36792
dne 36793
spec 36768 1 36794
* 2654 1
= 36796 18342
imp 36797 89
all 36798
imp 36799 89
imp 36755 2522
imp 11124 36801
imp 36761 2522
imp 24870 36803
all 36804
spec 2860 127 5350
spec 36805 1 36806
spec 36802 542 36807
mp 7437 36808 5350
= 1 2654
subst 36810 268 5 5350 35941
mp 36726 5350 5350
intro 36812
intro 36813
mp 36729 5350 36814
intro 36815
dne 36816
subst 36633 5 268 36811 36817
mp 36800 36809 36818
mp 3754 36795 36819
= 36796 36614
imp 36821 89
all 36822
imp 36823 89
spec 36802 394 36807
mp 7437 36825 5350
mp 36719 5350 5350
intro 36827
intro 36828
mp 36722 36735 36829
intro 36830
dne 36831
subst 36713 5 268 36811 36832
mp 36824 36826 36833
mp 2873 36820 36834
mp 398 36766 36835
subst 36750 268 5 5350 36836
mp 36694 36745 36837
mp 36690 5350 36838
intro 36839
gen 36840
mp 2639 36685 36841
intro 36842
dne 36843
mp 36650 5350 36844
intro 36845
gen 36846
mp 36629 36646 36847
intro 36848
dne 36849
mp 2897 5350 36850
intro 36851
= 1 2893
= 33147 0
spec 49 17 5350
subst 36854 0 5 36332 36855
refl 33128
law 36857
subst 36853 33128 0 36856 36858
spec 102 1 5350
subst 2522 0 33128 36859 36860
mp 2897 5350 36861
intro 36862
mp 36313 36852 36863
intro 36864
dne 36865
intro 36866
intro 36867
intro 36868
gen 36869
gen 36870
gen 36871
gen 36872
gen 36873
mp 2905 36600 36874
intro 36875
spec 270 1 5350
= 163 17
* 163 208
= 36879 235
* 161 208
* 127 208
= 36881 36882
= 161 127
imp 36883 36884
* 14202 208
= 36886 236
= 14202 5
imp 36887 36888
all 36889
spec 244 163 5350
spec 36890 17 36891
spec 36885 1 36892
* 161 1
= 36894 268
* 161 394
= 36896 1
* 2747 5
* 3704 17
= 36899 1
spec 35691 17 35692
subst 36900 161 2888 36901 5350
* 5 36219
= 1 36899
* 36219 5
* 36686 17
= 36906 1
* 127 18334
* 142 2883
= 36909 1
* 33133 142
* 2888 1
* 17 2656
= 36912 36913
* 163 1
* 127 59
= 36915 36916
all 36917
spec 86 5 5350
spec 36918 127 36919
spec 36914 142 36920
* 163 142
= 36896 19892
refl 36922
law 36924
subst 36923 163 33133 33158 36925
= 1 36896
* 142 70
= 36894 36928
* 2371 1
* 394 59
= 36930 36931
all 36932
spec 86 127 5350
spec 36933 5 36934
spec 36929 142 36935
subst 36927 36922 36908 36936 36925
subst 36910 36922 36911 36926 36937
subst 36910 36911 36903 36921 36938
* 127 2654
* 142 8356
= 36941 2656
spec 35691 5 35692
refl 36940
law 36944
subst 36942 2654 18334 36943 36945
* 36686 1
* 142 2373
= 36947 36948
spec 36933 142 36934
spec 36949 5 36950
subst 36907 36940 36908 36946 36951
subst 36907 36908 36903 36939 36952
= 36899 27660
spec 35691 127 35692
refl 36898
law 36956
subst 36954 2747 36219 36955 36957
subst 36900 36905 36903 36953 36958
subst 36904 36898 36903 36959 36957
subst 36897 36911 36903 36921 36926
subst 36897 36903 36898 36960 36961
subst 36897 36898 2888 36902 36962
subst 36895 142 208 5350 36963
mp 36880 36893 36964
mp 36878 5350 36965
intro 36966
gen 36967
mp 7440 7442 36968
intro 36969
dne 36970
mp 2519 36877 36971
intro 36972
mp 272 5350 36973
intro 36974
gen 36975
mp 2850 5350 36976
intro 36977
dne 36978
intro 36979
intro 36980
gen 36981
gen 36982
gen 36983
mp 2861 36876 36984
intro 36985
* 2747 1
= 36987 161
imp 36988 89
all 36989
imp 36990 89
spec 36989 1 5350
= 36898 1
* 127 70
* 142 163
= 36995 2656
refl 36994
law 36997
subst 36996 70 5 5350 36998
* 1 2893
= 1 36995
= 36995 1
* 127 27660
* 142 33133
= 37004 1
* 1 378
* 5 2747
= 37007 59
spec 33156 17 33157
refl 37006
law 37010
subst 37008 378 2893 37009 37011
* 33147 17
spec 34536 17 34538
* 268 17
* 2654 127
= 37016 33147
refl 37015
law 37018
subst 37017 268 33147 34542 37019
= 1 37016
* 142 59
= 36796 37022
spec 36933 1 36934
spec 37023 17 37024
subst 37021 37015 37003 37025 37019
subst 37005 37015 37013 37020 37026
subst 37005 37013 37006 37014 37027
subst 37005 37006 37000 37012 37028
subst 36996 70 27660 35699 36998
subst 37002 37003 37000 37029 37030
subst 37001 36994 37000 37031 36998
* 2893 1
= 36905 1
* 17 33147
= 36908 1
* 27660 127
* 33133 1
* 5 268
= 37038 37039
spec 85 17 34537
spec 37040 127 37041
* 70 127
= 36922 18335
refl 37043
law 37045
subst 37044 70 27660 35699 37046
= 1 36922
all 37023
spec 86 17 5350
spec 37049 1 37050
spec 36917 127 37051
subst 37048 37043 37035 37052 37046
subst 37036 37043 37037 37047 37053
subst 37036 37037 37000 37042 37054
* 17 268
= 36940 268
refl 37056
law 37058
subst 37057 268 33147 34542 37059
* 36219 1
* 127 2656
= 37061 37062
spec 37049 127 37050
spec 37063 1 37064
subst 37034 37056 37035 37060 37065
subst 37034 37035 37000 37055 37066
= 36898 64
refl 2847
law 37069
subst 37068 378 2893 37009 37070
subst 36993 37033 37000 37067 37071
subst 36993 37000 36994 37032 37072
subst 36993 36994 163 36999 37073
mp 2848 36992 37074
intro 37075
mp 36991 5350 37076
intro 37077
gen 37078
mp 2521 5350 37079
intro 37080
dne 37081
intro 37082
gen 37083
gen 37084
gen 37085
mp 2855 36986 37086
intro 37087
= 2373 127
imp 37089 89
all 37090
imp 37091 89
= 37022 17
spec 37090 59 5350
* 394 69
= 37095 1
* 8356 5
= 37097 1
= 37097 64
refl 36796
law 37100
subst 37099 2654 127 5350 37101
subst 37098 268 17 5350 37102
= 1 37097
* 394 70
= 36751 37105
* 2469 1
* 542 59
= 37107 37108
all 37109
spec 86 142 5350
spec 37110 5 37111
spec 37106 1 37112
subst 37104 36796 37022 37113 37101
subst 37096 36796 17 37103 37114
mp 37093 37094 37115
intro 37116
mp 37092 5350 37117
intro 37118
gen 37119
mp 271 5350 37120
intro 37121
dne 37122
mp 34957 5350 37123
intro 37124
gen 37125
mp 271 5350 37126
intro 37127
dne 37128
intro 37129
intro 37130
gen 37131
gen 37132
gen 37133
mp 2846 37088 37134
intro 37135
= 128 127
imp 37137 89
all 37138
imp 37139 89
imp 398 2611
all 37141
imp 37142 89
imp 298 37143
imp 37144 89
imp 37145 89
imp 527 37146
imp 37147 89
imp 37148 89
all 37149
imp 37150 89
imp 37140 37151
imp 33946 2835
all 37153
spec 2838 5 5350
spec 37154 5 37155
spec 37152 1 37156
mp 33740 37157 33927
gen 37158
gen 37159
mp 2841 37136 37160
intro 37161
= 25 313
imp 37163 89
all 37164
imp 37165 89
imp 37166 2835
all 37167
all 37168
imp 2838 37169
all 37170
imp 33077 2835
all 37172
all 37173
ind 2838
imp 446 2549
all 37176
imp 37177 89
imp 92 37178
imp 37179 89
imp 37180 89
imp 298 37181
imp 37182 89
spec 2833 1 5350
= 70 17
imp 37185 89
all 37186
imp 37187 89
imp 446 446
imp 298 37189
all 37190
imp 37191 89
imp 37188 37192
imp 37193 89
imp 37194 89
imp 2522 37195
imp 37196 89
spec 2547 5 5350
mp 33077 37198 5350
subst 2592 5 0 37199 16401
spec 2557 1 5350
subst 37197 0 5 37200 37201
mp 37183 37184 37202
intro 37203
intro 37204
gen 37205
gen 37206
mp 37174 37175 37207
imp 1588 2969
= 2575 17
imp 37210 89
all 37211
imp 37212 89
imp 37213 89
imp 453 37214
imp 37215 89
imp 523 37216
imp 37217 89
imp 37209 37218
imp 37219 89
imp 37220 89
all 37221
spec 2609 1 5350
spec 2608 5 37223
imp 2826 89
all 37225
imp 37226 89
imp 2704 89
all 37228
imp 25307 2835
imp 25354 2835
all 37231
spec 37232 1 5350
spec 37230 17 37233
= 7 591
imp 37235 89
all 37236
imp 37237 89
spec 282 1 5350
spec 281 127 37239
= 128 591
imp 37241 89
all 37242
imp 37243 89
imp 665 201
imp 2806 37245
spec 33785 17 33786
spec 37246 313 37247
mp 37217 5350 5350
intro 37249
intro 37250
mp 37219 5350 37251
intro 37252
dne 37253
= 0 17
imp 37255 89
= 2 127
imp 37257 89
all 37258
imp 37259 89
spec 33879 17 33880
spec 112 17 5350
mp 37260 37261 37262
subst 206 0 17 5350 22818
mp 1588 5350 37264
intro 37265
mp 37256 37263 37266
mp 523 37254 37267
mp 453 5350 5350
intro 37269
intro 37270
mp 37215 37268 37271
intro 37272
dne 37273
mp 453 37248 37274
mp 37244 37275 5350
mp 37238 37240 37276
mp 393 37234 37277
imp 2873 2688
all 37279
imp 37280 89
imp 527 37281
imp 37282 89
imp 37283 89
imp 398 37284
imp 37285 89
imp 37286 89
all 37287
imp 37288 89
spec 37287 1 5350
= 17 127
imp 1203 37291
+ 2373 127
= 37293 142
imp 37294 89
all 37295
imp 37296 89
imp 37297 89
imp 2746 37298
imp 37299 89
imp 1795 37300
imp 37301 89
imp 37292 37302
imp 37303 89
imp 2873 298
imp 527 37305
all 37306
imp 37307 89
imp 398 37308
imp 37309 89
imp 37310 89
imp 446 37311
imp 37312 89
imp 37313 37286
imp 37304 37314
= 5 142
imp 8635 37316
+ 2471 17
= 37318 394
imp 37319 89
all 37320
imp 37321 89
imp 37322 89
imp 713 37323
imp 37324 89
imp 3987 37325
imp 37326 89
imp 37317 37327
imp 37328 89
imp 3754 298
imp 446 37330
all 37331
imp 37332 89
imp 2873 37333
imp 37334 89
imp 37335 89
imp 298 37336
imp 37337 89
imp 3754 37305
all 37339
imp 37340 89
imp 398 37341
imp 37342 89
imp 37343 89
imp 2873 37344
imp 37345 89
imp 37338 37346
imp 37329 37347
all 37348
imp 13605 2801
+ 4170 17
= 37351 127
imp 37352 89
all 37353
imp 37354 89
imp 37355 89
imp 1123 37356
imp 37357 89
imp 3456 37358
imp 37359 89
imp 37350 37360
imp 37361 89
imp 3219 298
imp 446 37363
all 37364
imp 37365 89
imp 3754 37366
imp 37367 89
imp 37368 89
imp 298 37369
imp 37370 89
imp 3219 2620
all 37372
imp 37373 89
imp 446 37374
imp 37375 89
imp 37376 89
imp 3754 37377
imp 37378 89
imp 37371 37379
imp 37362 37380
all 37381
all 37382
spec 2831 127 5350
spec 37383 17 37384
spec 37349 5 37385
spec 37315 1 37386
mp 2818 37387 5350
mp 2704 37388 5350
mp 2826 37290 37389
intro 37390
mp 37289 5350 37391
intro 37392
gen 37393
mp 37229 37278 37394
intro 37395
dne 37396
mp 37227 5350 37397
intro 37398
gen 37399
mp 37222 37224 37400
intro 37401
dne 37402
mp 2835 5350 37403
intro 37404
subst 37197 0 5 36332 37201
mp 37183 37184 37406
intro 37407
mp 2835 5350 37408
intro 37409
mp 36313 37405 37410
intro 37411
dne 37412
intro 37413
gen 37414
gen 37415
intro 37416
gen 37417
mp 37171 37208 37418
mp 2839 37162 37419
intro 37420
imp 398 37305
all 37422
imp 37423 89
imp 398 37424
imp 37425 89
imp 37426 89
imp 527 37427
imp 37428 89
imp 37429 37286
imp 2873 2611
all 37431
imp 37432 89
imp 298 37433
imp 37434 89
imp 37435 89
imp 398 37436
imp 37437 89
imp 446 37305
all 37439
imp 37440 89
imp 398 37441
imp 37442 89
imp 37443 89
imp 298 37444
imp 37445 89
imp 37438 37446
all 37447
spec 2631 17 5350
spec 37448 127 37449
spec 37430 1 37450
+ 142 2373
= 2382 37452
imp 37453 89
all 37454
imp 37455 89
imp 37456 89
all 37457
imp 37458 89
+ 142 2469
+ 394 2471
= 37460 37461
imp 37462 89
all 37463
imp 37464 89
imp 37465 89
all 37466
imp 37467 89
imp 37313 37429
imp 37468 37469
+ 394 4168
+ 127 4170
= 37471 37472
imp 37473 89
all 37474
imp 37475 89
imp 37476 89
all 37477
imp 37478 89
imp 398 37330
all 37480
imp 37481 89
imp 2873 37482
imp 37483 89
imp 37484 89
imp 527 37485
imp 37486 89
imp 37487 37338
imp 37479 37488
all 37489
+ 127 1889
= 1888 37491
imp 37492 89
all 37493
imp 37494 89
imp 37495 89
all 37496
imp 37497 89
imp 527 37363
all 37499
imp 37500 89
imp 3754 37501
imp 37502 89
imp 37503 89
imp 446 37504
imp 37505 89
imp 37506 37371
imp 37498 37507
all 37508
all 37509
spec 2709 127 5350
spec 37510 5 37511
spec 37490 17 37512
spec 37470 1 37513
imp 1203 2573
+ 2373 5
= 37516 142
imp 37517 89
all 37518
imp 37519 89
imp 37520 89
imp 2756 37521
imp 37522 89
imp 1795 37523
imp 37524 89
imp 37515 37525
imp 37526 89
+ 17 2469
= 37528 37461
imp 37529 89
all 37530
imp 37531 89
imp 37532 89
all 37533
imp 37534 89
imp 37527 37535
imp 1332 6950
= 2594 394
imp 37538 89
all 37539
imp 37540 89
imp 37541 89
imp 409 37542
imp 37543 89
imp 255 37544
imp 37545 89
imp 37537 37546
imp 37547 89
+ 542 268
= 935 37549
imp 37550 89
all 37551
imp 37552 89
imp 37553 89
all 37554
imp 37555 89
imp 37548 37556
all 37557
spec 2798 17 5350
spec 37558 127 37559
spec 37536 5 37560
mp 2818 37561 5350
mp 37459 37514 37562
mp 2704 37563 5350
mp 2696 37451 37564
intro 37565
intro 37566
gen 37567
gen 37568
gen 37569
gen 37570
mp 2832 37421 37571
intro 37572
imp 1588 206
= 36384 142
imp 37575 89
imp 2715 37576
imp 37577 89
imp 37578 89
all 37579
imp 37580 89
imp 523 37581
imp 37582 89
imp 37574 37583
imp 37584 89
imp 37585 89
all 37586
= 2559 394
imp 37588 89
imp 453 37589
imp 37590 89
imp 37591 89
all 37592
imp 37593 89
imp 255 37594
imp 37595 89
imp 2733 37596
imp 37597 89
imp 37598 89
all 37599
imp 37600 89
spec 2741 17 5350
spec 37601 5 37602
+ 394 2656
= 2655 37604
imp 37605 89
all 37606
imp 37607 89
imp 37608 89
all 37609
imp 37610 89
spec 37609 1 5350
+ 5 70
+ 127 36432
= 37613 37614
spec 2790 0 5350
= 935 1
+ 163 17
= 37618 1
* 127 0
+ 142 37620
= 1 37621
= 37621 1
+ 127 0
add0 127
law 37625
= 37621 143
refl 37614
law 37628
subst 37627 36432 0 36434 37629
subst 37623 37624 127 37626 37630
subst 37622 37614 127 37631 37629
= 5 127
imp 1588 37633
+ 268 17
= 37635 142
imp 37636 89
all 37637
imp 37638 89
imp 37639 89
imp 991 37640
imp 37641 89
imp 523 37642
imp 37643 89
imp 37634 37644
imp 37645 89
imp 2800 1332
= 162 394
imp 37648 89
imp 2756 37649
imp 37650 89
imp 37651 89
all 37652
imp 37653 89
imp 389 37654
imp 37655 89
imp 37647 37656
imp 37657 89
imp 2800 6950
+ 2656 5
= 37660 394
imp 37661 89
all 37662
imp 37663 89
imp 37664 89
imp 2715 37665
imp 37666 89
imp 389 37667
imp 37668 89
imp 37659 37669
imp 37670 89
imp 37671 37575
imp 37658 37672
imp 1203 1332
+ 8356 1
= 37675 542
imp 37676 89
imp 11079 37677
imp 37678 89
imp 37679 89
all 37680
imp 37681 89
imp 1795 37682
imp 37683 89
imp 37674 37684
imp 37685 89
imp 1203 3085
= 37516 542
imp 37688 89
all 37689
imp 37690 89
imp 37691 89
imp 2756 37692
imp 37693 89
imp 1795 37694
imp 37695 89
imp 37687 37696
imp 37697 89
imp 37698 2758
imp 37686 37699
all 37700
= 2716 549
imp 37702 89
imp 2715 37703
imp 37704 89
imp 37705 89
all 37706
imp 37707 89
imp 523 37708
imp 37709 89
imp 2711 37710
imp 37711 89
imp 1588 3755
= 2575 549
imp 37714 89
all 37715
imp 37716 89
imp 37717 89
imp 453 37718
imp 37719 89
imp 523 37720
imp 37721 89
imp 37713 37722
imp 37723 89
= 2559 542
imp 37724 37725
imp 37712 37726
all 37727
all 37728
spec 2786 127 5350
spec 37729 17 37730
spec 37701 1 37731
spec 37673 5 37732
mp 37585 37733 5350
mp 37646 37734 5350
subst 37619 127 37614 37632 37735
+ 27660 5
= 1 37618
= 37618 42
refl 2594
law 37740
subst 37739 70 27660 35699 37741
subst 37738 2594 37737 37742 37741
+ 5 27660
spec 19894 27660 19895
= 935 25
refl 37613
law 37747
subst 37746 70 27660 35699 37748
subst 37617 37744 37737 37745 37749
subst 37617 37737 2594 37743 37750
subst 37617 2594 37614 37736 37751
mp 37615 37616 37752
intro 37753
mp 2792 37612 37754
intro 37755
mp 37611 5350 37756
intro 37757
gen 37758
mp 37587 37603 37759
intro 37760
dne 37761
intro 37762
gen 37763
gen 37764
gen 37765
mp 2799 37573 37766
intro 37767
imp 2800 1588
+ 2747 1
= 37770 394
imp 37771 89
imp 2756 37772
imp 37773 89
imp 37774 89
all 37775
imp 37776 89
imp 389 37777
imp 37778 89
imp 37769 37779
imp 37780 89
imp 37671 2720
imp 37781 37782
imp 389 37783
imp 37698 2761
imp 37686 37785
imp 1795 37786
all 37787
imp 37725 89
imp 453 37789
imp 37790 89
imp 37724 37791
imp 37712 37792
imp 523 37793
all 37794
all 37795
spec 2780 127 5350
spec 37796 17 37797
spec 37788 5 37798
spec 37784 1 37799
mp 523 37800 37267
mp 2727 37801 5350
mp 2586 37802 5350
mp 2560 5350 5350
intro 37804
intro 37805
mp 2562 37803 37806
intro 37807
dne 37808
mp 2560 5350 37809
intro 37810
= 475 1
mp 2574 5350 5350
intro 37813
intro 37814
mp 2585 5350 37815
intro 37816
dne 37817
mp 1588 37818 5350
spec 3 1 5350
= 475 13
= 378 1
= 378 27660
subst 37823 17 0 5350 36257
subst 37822 16173 0 33116 37824
refl 2559
law 37826
subst 37821 69 0 37825 37827
subst 37812 2 1 37820 37828
subst 37812 1 127 37819 37829
mp 2560 5350 37830
intro 37831
mp 2856 37811 37832
intro 37833
dne 37834
intro 37835
intro 37836
gen 37837
gen 37838
gen 37839
gen 37840
mp 2787 37768 37841
intro 37842
mp 2724 5350 5350
intro 37844
intro 37845
mp 2726 5350 37846
intro 37847
dne 37848
mp 523 37849 5350
= 475 142
imp 37851 89
imp 2806 37852
imp 37853 89
= 2807 394
imp 37855 89
all 37856
imp 37857 89
imp 37858 89
imp 2806 37859
imp 37860 89
imp 2746 37856
imp 37862 89
+ 3704 1
= 37864 542
imp 37865 89
imp 11079 37866
imp 37867 89
imp 2801 89
imp 24197 37869
+ 2747 5
= 37871 394
imp 37872 89
imp 541 37873
imp 37874 89
= 695 542
imp 37876 89
all 37877
imp 37878 89
+ 3704 17
= 37880 542
imp 37881 89
imp 37879 37882
imp 37883 89
+ 2371 1
= 37885 542
imp 37886 89
imp 11079 37887
imp 37888 89
= 142 5
imp 37890 2764
imp 37891 89
imp 37889 37892
imp 37884 37893
+ 4192 127
= 37895 549
imp 37896 89
imp 1577 37897
imp 37898 89
+ 2469 1
= 37900 549
imp 37901 89
imp 12529 37902
imp 37903 89
= 394 5
imp 24197 89
imp 37905 37906
imp 37907 89
imp 37904 37908
imp 37899 37909
all 37910
= 29561 720
imp 37912 89
imp 34085 37913
imp 37914 89
+ 4168 1
= 37916 720
imp 37917 89
imp 11138 37918
imp 37919 89
= 542 5
imp 37921 2764
imp 37922 89
imp 37920 37923
imp 37915 37924
all 37925
all 37926
* 720 127
+ 37928 17
= 37929 800
imp 37930 89
imp 34130 37931
imp 37932 89
+ 1887 1
= 37934 800
imp 37935 89
imp 22718 37936
imp 37937 89
imp 37938 2766
imp 37933 37939
all 37940
all 37941
all 37942
= 2748 829
imp 37944 89
imp 2746 37945
imp 37946 89
= 2757 829
imp 37948 89
imp 2756 37949
imp 37950 89
imp 37951 2766
imp 37947 37952
all 37953
all 37954
all 37955
all 37956
spec 2773 394 5350
spec 37957 142 37958
spec 37943 127 37959
spec 37927 5 37960
spec 37911 1 37961
spec 37894 17 37962
mp 37875 37963 5350
mp 37863 37964 5350
mp 2801 5350 5350
intro 37966
intro 37967
mp 37870 37965 37968
intro 37969
dne 37970
subst 37868 5 17 37971 5350
intro 37972
mp 2746 5350 5350
mp 37855 37974 5350
intro 37975
mp 37863 37973 37976
mp 2752 5350 37977
intro 37978
gen 37979
mp 37857 5350 37980
intro 37981
dne 37982
intro 37983
mp 37858 5350 5350
intro 37985
intro 37986
mp 37860 5350 37987
intro 37988
dne 37989
mp 37858 37984 37990
intro 37991
mp 2806 5350 5350
intro 37993
intro 37994
mp 37860 5350 37995
intro 37996
dne 37997
mp 2806 37992 37998
intro 37999
imp 2800 37316
imp 389 37861
imp 38002 89
imp 38001 38003
mp 38002 5350 5350
intro 38005
intro 38006
mp 38004 5350 38007
intro 38008
dne 38009
mp 389 38010 5350
mp 37861 38000 38011
intro 38012
mp 2717 5350 5350
intro 38014
intro 38015
mp 2719 5350 38016
intro 38017
dne 38018
mp 2717 38013 38019
intro 38020
mp 2715 5350 5350
intro 38022
intro 38023
mp 2719 5350 38024
intro 38025
dne 38026
mp 2715 38021 38027
intro 38028
mp 2720 38029 5350
mp 37854 5350 38030
intro 38031
gen 38032
mp 2722 37850 38033
intro 38034
dne 38035
intro 38036
intro 38037
intro 38038
gen 38039
gen 38040
gen 38041
gen 38042
mp 2781 37843 38043
intro 38044
spec 367 142 5350
= 592 5
imp 38047 89
all 38048
imp 38049 89
imp 38050 259
imp 3585 38051
spec 13622 183 13623
spec 38052 142 38053
imp 112 250
spec 190 0 5350
spec 38055 17 38056
mp 37260 38057 37262
mp 21735 38054 38058
intro 37974
intro 38060
mp 2751 5350 38061
intro 38062
dne 38063
mp 2746 38059 38064
mp 1795 38046 38065
= 142 17
imp 2762 89
imp 38067 38068
imp 38069 89
= 592 6
imp 38071 89
all 38072
imp 38073 89
* 208 142
+ 38075 127
= 38076 542
imp 38077 89
imp 38074 38078
imp 38079 89
* 208 17
+ 38081 5
= 38082 542
imp 38083 89
imp 188 38084
imp 38085 89
= 128 394
imp 38087 89
all 38088
imp 38089 89
= 8 542
imp 38091 89
all 38092
imp 38093 89
= 394 1
imp 38094 38095
imp 11084 38096
spec 229 142 5350
spec 38097 17 38098
= 695 183
imp 38100 89
all 38101
imp 38102 89
* 6 127
+ 38104 17
= 38105 549
+ 58 142
= 38107 549
imp 38108 393
imp 38106 38109
imp 38103 38110
+ 776 127
= 38112 720
+ 1154 394
= 38114 720
imp 38115 219
imp 38113 38116
imp 2234 38117
all 38118
+ 35187 142
= 38120 800
= 617 800
imp 38122 219
imp 38121 38123
imp 2055 38124
all 38125
all 38126
= 599 829
= 602 829
imp 38129 219
imp 38128 38130
imp 597 38131
all 38132
all 38133
all 38134
= 599 771
= 602 771
imp 38137 219
imp 38136 38138
imp 597 38139
all 38140
all 38141
all 38142
all 38143
spec 611 542 5350
spec 38144 1 38145
spec 38135 5 38146
spec 38127 127 38147
spec 38119 17 38148
spec 38111 142 38149
mp 188 38150 5350
mp 38083 38151 5350
mp 38077 38152 5350
mp 33987 38099 38153
= 799 183
imp 38155 89
all 38156
imp 38157 89
* 6 394
+ 38159 142
= 38160 549
+ 58 17
= 38162 549
imp 38163 38094
imp 38161 38164
imp 38158 38165
= 1569 313
imp 38167 89
all 38168
imp 38169 89
+ 776 394
= 38171 720
+ 1154 127
= 38173 720
imp 38174 219
imp 38172 38175
imp 38170 38176
all 38177
= 1198 591
imp 38179 89
all 38180
imp 38181 89
+ 35187 542
= 38183 800
imp 38184 38123
imp 38182 38185
all 38186
all 38187
spec 38135 127 38146
spec 38188 5 38189
spec 38178 142 38190
spec 38166 17 38191
mp 38074 38192 5350
mp 38077 38193 5350
mp 38083 38194 5350
mp 38090 38154 38195
mp 38067 5350 38196
+ 38075 5
= 38076 38198
= 33196 42
imp 38200 38067
= 35748 13
imp 38202 37905
all 38203
spec 46 127 5350
spec 38204 5 38205
spec 38201 38075 38206
= 38160 1
= 38105 38162
refl 142
law 38210
subst 3085 142 17 38196 38211
refl 38082
law 38213
subst 38209 17 142 38212 38214
= 1 38105
subst 38216 38082 542 5350 38214
subst 16171 38082 38198 38215 38217
subst 38208 542 38198 38218 5350
mp 38199 38207 38219
mp 2762 38197 38220
intro 38221
intro 38222
mp 38083 5350 5350
intro 38224
intro 38225
mp 38085 5350 38226
intro 38227
dne 38228
mp 38083 38223 38229
intro 38230
mp 188 5350 5350
intro 38232
intro 38233
mp 38085 5350 38234
intro 38235
dne 38236
mp 188 38231 38237
intro 38238
+ 33147 17
= 38240 549
imp 38241 89
imp 33782 38242
imp 38243 89
subst 38244 394 208 5350 5350
mp 38086 38239 38245
intro 38246
mp 38077 5350 5350
intro 38248
intro 38249
mp 38079 5350 38250
intro 38251
dne 38252
mp 38077 38247 38253
intro 38254
mp 38074 5350 5350
intro 38256
intro 38257
mp 38079 5350 38258
intro 38259
dne 38260
mp 38074 38255 38261
intro 38262
+ 19892 142
= 38264 549
imp 38265 89
imp 34182 38266
imp 38267 89
subst 38268 394 208 5350 5350
mp 38080 38263 38269
mp 38070 5350 38270
intro 38271
gen 38272
mp 11127 38066 38273
intro 38274
dne 38275
intro 38276
intro 38277
gen 38278
gen 38279
gen 38280
gen 38281
gen 38282
gen 38283
mp 2774 38045 38284
intro 38285
= 2559 142
imp 38287 89
imp 453 38288
imp 38289 89
imp 38290 89
all 38291
imp 38292 89
imp 38293 89
all 38294
imp 38295 89
imp 259 38296
spec 2571 5 5350
spec 38297 1 38298
mp 259 38299 36422
imp 37587 89
imp 2800 206
imp 2761 89
all 38303
imp 38304 89
imp 389 38305
imp 38306 89
imp 38302 38307
imp 38308 89
imp 38309 89
all 38310
imp 38311 89
spec 38310 5 5350
imp 2720 37781
imp 2761 37686
all 38315
imp 37791 37712
all 38317
all 38318
spec 2731 127 5350
spec 38319 17 38320
spec 38316 5 38321
spec 38314 1 38322
mp 2563 38323 5350
mp 2727 38313 38324
intro 38325
mp 38312 5350 38326
intro 38327
gen 38328
mp 2565 5350 38329
intro 38330
dne 38331
mp 38301 5350 38332
intro 38333
gen 38334
mp 2568 38300 38335
intro 38336
dne 38337
mp 2740 5350 38338
intro 38339
imp 206 1910
* 5 0
+ 38342 1
= 38343 17
imp 38344 89
imp 409 38345
imp 38346 89
imp 38347 89
all 38348
imp 38349 89
imp 259 38350
imp 38351 89
imp 38341 38352
imp 38353 89
spec 2738 0 5350
intro 22818
mp 38341 5350 38356
spec 13611 1 13612
mp 259 38358 5350
mp 13609 38359 36351
intro 38360
dne 38361
intro 38362
mp 38351 38357 38363
intro 38364
mp 38354 38355 38365
intro 38366
mp 2740 5350 38367
intro 38368
mp 207 38340 38369
intro 38370
dne 38371
gen 38372
gen 38373
mp 2742 38286 38374
intro 38375
spec 13611 17 13612
imp 201 259
imp 21459 38378
spec 13622 208 13623
spec 38379 17 38380
spec 38055 1 38056
mp 112 38382 36417
mp 250 38381 38383
mp 2562 5350 37271
intro 38385
dne 38386
mp 453 38384 38387
mp 523 38377 38388
subst 2573 17 0 5350 16505
mp 37255 38389 38390
intro 38391
dne 38392
intro 38393
mp 2711 5350 38394
spec 2721 1 5350
mp 2563 38396 5350
intro 38397
intro 38398
mp 2724 38395 38399
intro 38400
intro 38401
gen 38402
gen 38403
gen 38404
gen 38405
mp 2732 38376 38406
intro 38407
+ 127 69
+ 0 70
= 38409 38410
imp 38411 89
all 38412
imp 38413 89
imp 38414 89
all 38415
imp 38416 89
spec 2652 1 5350
spec 2651 5 38418
+ 142 69
= 38420 38410
imp 38421 89
all 38422
imp 38423 89
imp 38424 89
all 38425
imp 38426 89
+ 142 70
= 38409 38428
imp 38429 89
all 38430
imp 38431 89
imp 38432 89
all 38433
imp 38434 89
+ 142 163
+ 394 268
= 38436 38437
imp 38438 89
all 38439
imp 38440 89
imp 38441 89
all 38442
imp 38443 89
+ 394 163
= 38445 936
imp 38446 89
all 38447
imp 38448 89
imp 38449 89
all 38450
imp 38451 89
= 38436 936
imp 38453 89
all 38454
imp 38455 89
imp 38456 89
all 38457
imp 38458 89
imp 38452 38459
imp 38444 38460
+ 394 2654
= 38462 2666
imp 38463 89
all 38464
imp 38465 89
imp 38466 89
all 38467
imp 38468 89
= 38462 2657
imp 38470 89
all 38471
imp 38472 89
imp 38473 89
all 38474
imp 38475 89
imp 2664 38476
imp 38469 38477
all 38478
spec 2402 1 5350
spec 2401 5 38480
spec 38479 17 38481
spec 38461 0 38482
+ 127 70
= 38420 38484
imp 38485 89
all 38486
imp 38487 89
imp 38488 89
all 38489
imp 38490 89
= 935 38437
imp 38492 89
all 38493
imp 38494 89
imp 38495 89
all 38496
imp 38497 89
imp 38452 38498
spec 2676 1 5350
spec 2675 17 38500
spec 38499 5 38501
= 70 394
imp 38503 89
all 38504
imp 38505 89
= 2470 2481
imp 38507 89
all 38508
imp 38509 89
imp 38510 89
all 38511
imp 38512 89
imp 38513 38452
imp 38506 38514
= 268 542
imp 38516 89
all 38517
imp 38518 89
+ 127 4168
+ 17 4170
= 38520 38521
imp 38522 89
all 38523
imp 38524 89
imp 38525 89
all 38526
imp 38527 89
imp 38528 2664
imp 38519 38529
all 38530
spec 2686 1 5350
spec 2685 127 38532
spec 38531 17 38533
spec 38515 5 38534
mp 2693 5350 5350
intro 38536
intro 38537
mp 2695 5350 38538
intro 38539
dne 38540
mp 527 5350 5350
intro 38542
intro 38543
mp 2692 38541 38544
intro 38545
dne 38546
mp 527 38535 38547
mp 2381 38548 5350
mp 38491 38502 38549
mp 38435 38483 38550
spec 2532 1 5350
spec 2531 17 38552
mp 446 5350 5350
intro 38554
intro 38555
mp 2695 5350 38556
intro 38557
dne 38558
mp 446 38553 38559
mp 38427 38551 38560
mp 38417 38419 38561
mp 298 5350 38562
mp 527 5350 38547
imp 2873 446
imp 398 38565
all 38566
imp 38567 89
imp 38506 38568
imp 38569 89
imp 38570 89
imp 36554 38571
mp 38570 5350 5350
intro 38573
intro 38574
mp 38572 5350 38575
intro 38576
dne 38577
mp 38567 5350 5350
intro 38579
intro 38580
mp 38569 38578 38581
intro 38582
dne 38583
spec 38566 1 38584
+ 394 69
= 38586 38410
imp 38587 89
all 38588
imp 38589 89
imp 38590 89
all 38591
imp 38592 89
spec 2651 127 38418
= 38586 38428
imp 38595 89
all 38596
imp 38597 89
imp 38598 89
all 38599
imp 38600 89
+ 542 163
= 38602 38437
imp 38603 89
all 38604
imp 38605 89
imp 38606 89
all 38607
imp 38608 89
= 38602 936
imp 38610 89
all 38611
imp 38612 89
imp 38613 89
all 38614
imp 38615 89
imp 38452 38616
imp 38609 38617
+ 549 2654
= 38619 2666
imp 38620 89
all 38621
imp 38622 89
imp 38623 89
all 38624
imp 38625 89
= 38619 2657
imp 38627 89
all 38628
imp 38629 89
imp 38630 89
all 38631
imp 38632 89
imp 2664 38633
imp 38626 38634
all 38635
spec 2401 127 38480
spec 38636 17 38637
spec 38618 0 38638
+ 394 70
= 38420 38640
imp 38641 89
all 38642
imp 38643 89
imp 38644 89
all 38645
imp 38646 89
spec 38499 127 38501
= 70 542
imp 38649 89
all 38650
imp 38651 89
= 37471 38521
imp 38653 89
all 38654
imp 38655 89
imp 38656 89
all 38657
imp 38658 89
imp 38659 38452
imp 38652 38660
= 268 549
imp 38662 89
all 38663
imp 38664 89
+ 127 1887
= 38666 24189
imp 38667 89
all 38668
imp 38669 89
imp 38670 89
all 38671
imp 38672 89
imp 38673 2664
imp 38665 38674
all 38675
spec 2685 142 38532
spec 38676 17 38677
spec 38661 127 38678
mp 398 38679 5350
+ 542 4168
= 38681 38521
imp 38682 89
all 38683
imp 38684 89
imp 38685 89
all 38686
imp 38687 89
+ 17 4168
+ 542 4170
= 38689 38690
imp 38691 89
all 38692
imp 38693 89
imp 38694 89
all 38695
imp 38696 89
imp 38688 38697
= 24845 37491
imp 38699 89
all 38700
imp 38701 89
imp 38702 89
all 38703
imp 38704 89
imp 38673 38705
all 38706
spec 2676 142 5350
spec 38707 127 38708
spec 38698 17 38709
mp 2479 38710 5350
mp 37468 38680 38711
mp 38647 38648 38712
mp 38601 38639 38713
mp 446 38553 5350
mp 38427 38714 38715
mp 38593 38594 38716
mp 527 38585 38717
mp 398 38718 5350
intro 38719
intro 38720
gen 38721
mp 2698 38564 38722
intro 38723
mp 2701 38563 38724
intro 38725
intro 38726
intro 38727
gen 38728
gen 38729
gen 38730
gen 38731
mp 2710 38408 38732
intro 38733
+ 127 2471
= 37460 38735
imp 38736 89
all 38737
imp 38738 89
imp 38739 89
all 38740
imp 38741 89
+ 142 4170
= 37471 38743
imp 38744 89
all 38745
imp 38746 89
imp 38747 89
all 38748
imp 38749 89
+ 542 1887
+ 394 1889
= 38751 38752
imp 38753 89
all 38754
imp 38755 89
imp 38756 89
all 38757
imp 38758 89
* 549 378
+ 394 38760
= 38761 38743
imp 38762 89
all 38763
imp 38764 89
spec 38757 69 5350
* 542 69
+ 142 38767
* 542 70
+ 127 38769
= 38768 38770
spec 38763 70 5350
= 38761 1
* 25562 5
+ 142 38774
* 549 127
* 38776 17
+ 394 38777
= 38778 1
+ 394 25562
= 38780 1
= 37460 1
+ 127 36757
* 38776 5
+ 142 38784
= 38785 1
* 1 18315
+ 38787 127
* 549 163
+ 142 38789
= 1 38790
= 38790 1
+ 127 38787
spec 33197 38787 33198
= 38790 143
= 38789 1
* 542 27660
* 549 33133
= 38798 1
* 1 25562
* 5 38776
= 38801 59
= 4170 16178
spec 66 542 5350
spec 38803 17 38804
refl 38800
law 38806
subst 38802 25562 18315 38805 38807
* 1 542
* 38809 17
* 5 549
* 38811 1
* 5 4170
= 38812 38813
spec 85 542 34537
spec 38814 17 38815
* 2471 17
* 4168 127
= 38818 33147
spec 38803 1 38804
refl 38817
law 38821
subst 38819 2471 38809 38820 38822
= 1 38818
* 4168 1
* 549 59
= 38825 38826
* 1887 1
* 720 59
= 38828 38829
all 38830
spec 86 542 5350
spec 38831 1 38832
spec 38827 17 38833
subst 38824 38817 38797 38834 38822
subst 38799 38817 38810 38823 38835
subst 38799 38810 38800 38816 38836
subst 38799 38800 38787 38808 38837
= 38789 4170
refl 38769
law 38840
subst 38839 70 27660 35699 38841
subst 38796 38797 38787 38838 38842
refl 38770
law 38844
subst 38795 38769 38787 38843 38845
subst 38792 38793 38788 38794 38846
subst 38791 38770 38788 38847 38845
= 38785 143
= 38784 1
* 18315 1
* 127 549
* 38852 5
= 38853 1
* 17 38809
* 127 38811
= 38856 1
* 27660 542
spec 37040 542 37041
* 70 542
* 163 549
= 38861 16178
refl 38860
law 38863
subst 38862 70 27660 35699 38864
= 1 38861
spec 36917 542 37051
subst 38866 38860 38855 38867 38864
subst 38857 38860 38858 38865 38868
subst 38857 38858 38787 38859 38869
* 17 2471
* 127 4168
= 38872 268
refl 38871
law 38874
subst 38873 2471 38809 38820 38875
* 38852 1
* 127 4170
= 38877 38878
spec 37049 542 37050
spec 38879 1 38880
subst 38854 38871 38855 38876 38881
subst 38854 38855 38787 38870 38882
= 38784 64
refl 36757
law 38885
subst 38884 25562 18315 38805 38886
subst 38850 38851 38787 38883 38887
refl 38783
law 38889
subst 38849 36757 38787 38888 38890
subst 38786 38793 38788 38794 38891
subst 38786 38788 38770 38848 38892
+ 142 64
= 37460 38894
= 1 38776
refl 25562
law 38897
subst 38896 25562 394 5350 38898
refl 2374
law 38900
subst 38895 394 25562 38899 38901
subst 38782 38783 38770 38893 38902
subst 38781 2374 38770 38903 5350
+ 394 27660
= 38778 38905
refl 38775
law 38907
subst 38906 25562 394 5350 38908
subst 38779 2372 38770 38904 38909
* 5 18315
+ 38911 142
= 1 38778
+ 142 38911
spec 35749 38911 35750
= 38778 1797
= 38777 1
* 18315 5
* 38852 17
= 38919 1
* 17 14194
* 17 549
* 127 38922
= 38923 1
* 33128 542
= 37033 37056
spec 36918 17 36919
spec 38926 542 38927
* 69 542
* 378 549
= 38930 16178
refl 38929
law 38932
subst 38931 69 33128 33150 38933
= 1 38930
= 2847 36994
spec 37049 5 37050
spec 38936 542 38937
subst 38935 38929 38921 38938 38933
subst 38924 38929 38925 38934 38939
subst 38924 38925 38911 38928 38940
* 17 2469
* 549 17
* 127 38943
= 38944 268
spec 38803 5 38804
refl 38942
law 38947
subst 38945 2469 14194 38946 38948
spec 38879 5 38880
subst 38920 38942 38921 38949 38950
subst 38920 38921 38911 38941 38951
= 38777 27660
refl 38774
law 38954
subst 38953 25562 18315 38805 38955
subst 38917 38918 38911 38952 38956
subst 38916 38774 38911 38957 38908
subst 38779 38914 38912 38915 38958
subst 38913 38775 38912 38959 38908
= 38761 1797
= 38760 1
* 542 33128
* 549 2893
= 38964 1
* 5 25562
* 17 38776
= 38967 70
refl 38966
law 38969
subst 38968 25562 18315 38805 38970
* 14194 17
* 38922 1
* 17 4170
= 38973 38974
spec 36918 542 36919
spec 38975 17 38976
* 2469 17
* 38943 127
= 38979 33147
refl 38978
law 38981
subst 38980 2469 14194 38946 38982
= 1 38979
* 38943 1
* 549 70
= 38985 38986
spec 38831 5 38832
spec 38987 17 38988
subst 38984 38978 38963 38989 38982
subst 38965 38978 38972 38983 38990
subst 38965 38972 38966 38977 38991
subst 38965 38966 38911 38971 38992
= 38760 4170
refl 38767
law 38995
subst 38994 69 33128 33150 38996
subst 38962 38963 38911 38993 38997
refl 38768
law 38999
subst 38961 38767 38911 38998 39000
subst 38773 38914 38912 38915 39001
subst 38773 38912 38775 38960 39002
subst 38773 38775 38770 38910 39003
mp 38771 38772 39004
intro 39005
mp 38765 38766 39006
intro 39007
mp 38759 5350 39008
intro 39009
gen 39010
mp 2377 5350 39011
intro 39012
dne 39013
mp 38750 5350 39014
intro 39015
gen 39016
mp 2380 5350 39017
intro 39018
dne 39019
mp 38742 5350 39020
intro 39021
gen 39022
mp 2680 5350 39023
intro 39024
dne 39025
intro 39026
intro 39027
gen 39028
gen 39029
gen 39030
gen 39031
mp 2687 38734 39032
intro 39033
spec 37466 1 5350
= 2657 2655
spec 37454 5 5350
+ 142 8356
= 1 39038
refl 2655
law 39040
subst 39039 2655 2657 5350 39041
mp 39036 39037 39042
intro 39043
mp 37456 39035 39044
intro 39045
mp 37468 5350 39046
intro 39047
gen 39048
mp 2660 5350 39049
intro 39050
dne 39051
mp 37459 5350 39052
intro 39053
gen 39054
mp 2663 5350 39055
intro 39056
dne 39057
intro 39058
gen 39059
gen 39060
gen 39061
mp 2677 39034 39062
intro 39063
+ 127 161
= 2656 39065
imp 39066 89
all 39067
imp 39068 89
= 2656 161
imp 39070 89
all 39071
imp 39072 89
= 2373 33186
imp 39074 89
all 39075
imp 39076 89
= 2373 142
imp 39078 89
all 39079
imp 39080 89
imp 39077 39081
imp 3130 39082
= 2471 18
imp 39084 89
all 39085
imp 39086 89
imp 39087 34234
imp 34027 39088
all 39089
spec 2649 127 5350
spec 39090 17 39091
spec 39083 163 39092
= 163 163
spec 39071 5 5350
refl 163
law 39096
mp 39094 39095 39097
intro 39098
mp 39073 39093 39099
= 268 935
spec 39067 1 5350
= 1 39065
refl 935
law 39104
subst 39103 935 2523 5350 39105
+ 0 2654
= 1 39107
= 39107 1
+ 0 33147
spec 3 33147 5350
= 39107 2
refl 2523
law 39113
subst 39112 268 33147 34542 39114
subst 39109 39110 33147 39111 39115
subst 39108 2523 33147 39116 39114
subst 35937 33147 2523 39117 34542
subst 35937 2523 935 39106 39118
mp 39101 39102 39119
intro 39120
mp 39069 39100 39121
mp 2681 5350 39122
intro 39123
gen 39124
mp 2526 5350 39125
intro 39126
dne 39127
mp 272 5350 39128
intro 39129
gen 39130
mp 2529 5350 39131
intro 39132
dne 39133
intro 39134
gen 39135
gen 39136
mp 2653 39064 39137
intro 39138
= 268 19885
imp 39140 89
all 39141
imp 39142 89
= 2656 18
imp 39144 89
all 39145
imp 39146 89
imp 39147 3185
imp 34957 39148
= 2373 18
imp 39150 89
all 39151
imp 39152 89
imp 39153 3130
imp 33960 39154
all 39155
spec 2644 17 5350
spec 39156 1 39157
spec 39149 5 39158
mp 2640 39159 5350
subst 3185 8 13 19896 5350
mp 39143 39160 39161
intro 39162
intro 39163
gen 39164
gen 39165
gen 39166
mp 2650 39139 39167
intro 39168
= 2656 2439
imp 39170 89
all 39171
+ 1912 1
= 39173 142
imp 39174 89
all 39175
imp 39176 89
spec 102 142 5350
subst 34027 0 17 38390 39178
intro 39179
spec 2547 17 5350
+ 33164 1
+ 0 142
= 39182 39183
imp 39184 89
all 39185
imp 39186 89
+ 0 5
= 35758 39188
imp 39189 89
all 39190
imp 39191 89
imp 39192 4601
+ 505 1
= 39194 18
imp 39195 89
all 39196
imp 39197 89
imp 39198 3095
all 39199
spec 181 17 5350
spec 39200 0 39201
spec 39193 127 39202
= 39173 39183
imp 39204 89
all 39205
imp 39206 89
= 39182 1912
imp 39208 89
all 39209
imp 39210 89
+ 142 394
+ 39212 1
= 39213 2165
imp 39214 89
all 39215
imp 39216 89
+ 2165 1
= 39218 5
imp 39219 89
all 39220
imp 39221 89
= 39213 5
imp 39223 89
all 39224
imp 39225 89
imp 39222 39226
imp 39217 39227
+ 394 542
+ 39229 1
= 39230 17
imp 39231 89
all 39232
imp 39233 89
= 39230 5
imp 39235 89
all 39236
imp 39237 89
imp 123 39238
imp 39234 39239
all 39240
spec 140 2455 5350
spec 39241 2439 39242
spec 39228 1478 39243
= 2455 2439
= 33164 1
imp 39246 39226
spec 125 2455 5350
spec 39247 2439 39248
= 1 1912
refl 2439
law 39251
subst 39250 2439 2455 33199 39252
mp 39245 39249 39253
mp 39211 39244 39254
= 143 39183
imp 39256 89
all 39257
imp 39258 89
= 39218 394
imp 39260 89
all 39261
imp 39262 89
imp 13486 39222
imp 39263 39264
+ 14233 1
= 39266 17
imp 39267 89
all 39268
imp 39269 89
= 39266 5
imp 39271 89
all 39272
imp 39273 89
imp 123 39274
imp 39270 39275
all 39276
spec 140 2439 5350
spec 39277 127 39278
spec 39265 1478 39279
mp 39177 39280 5350
= 127 1478
imp 27775 13486
spec 125 127 5350
spec 39283 1478 39284
= 1 39183
spec 3 127 5350
refl 1478
law 39288
subst 39286 1478 127 39287 39289
mp 39282 39285 39290
mp 39259 39281 39291
mp 39207 39255 39292
mp 39187 39203 39293
mp 28490 39181 39294
mp 1588 39180 39295
intro 39296
= 37885 142
imp 39298 89
all 39299
imp 39300 89
= 39173 2371
imp 39302 89
all 39303
imp 39304 89
= 39218 25562
imp 39306 89
all 39307
imp 39308 89
+ 25562 1
= 39310 5
imp 39311 89
all 39312
imp 39313 89
imp 39314 39222
imp 39309 39315
spec 39277 2656 39278
spec 39316 127 39317
= 2439 2656
= 1912 1
imp 39320 39222
spec 125 2439 5350
spec 39321 2656 39322
= 1 2371
refl 2656
law 39325
subst 39324 2656 2439 5350 39326
mp 39319 39323 39327
mp 39305 39318 39328
= 37675 142
imp 39330 89
all 39331
imp 39332 89
= 37885 8356
imp 39334 89
all 39335
imp 39336 89
= 39310 34433
imp 39338 89
all 39339
imp 39340 89
+ 34433 1
= 39342 5
imp 39343 89
all 39344
imp 39345 89
imp 39346 39314
imp 39341 39347
+ 38776 1
= 39349 17
imp 39350 89
all 39351
imp 39352 89
= 39349 5
imp 39354 89
all 39355
imp 39356 89
imp 123 39357
imp 39353 39358
all 39359
spec 140 2656 5350
spec 39360 2654 39361
spec 39348 127 39362
= 1797 394
imp 39364 89
all 39365
imp 39366 89
= 1205 542
imp 39368 89
all 39369
imp 39370 89
= 39310 2469
imp 39372 89
all 39373
imp 39374 89
imp 123 39375
imp 39371 39376
+ 38943 1
= 39378 4168
imp 39379 89
all 39380
imp 39381 89
imp 123 39382
imp 27671 39383
all 39384
= 6181 127
imp 39386 89
all 39387
imp 39388 89
* 720 17
+ 39390 1
= 39391 163
imp 39392 89
all 39393
imp 39394 89
imp 123 39395
imp 39389 39396
all 39397
all 39398
spec 172 142 5350
spec 39399 142 39400
spec 39385 1 39401
spec 39377 5 39402
spec 107 142 5350
mp 39367 39403 39404
imp 302 294
spec 221 5 5350
spec 39406 1 39407
mp 215 39408 5350
mp 219 39405 39409
mp 39337 39363 39410
= 2654 127
= 8356 1
imp 39413 39346
spec 125 2654 5350
spec 39414 127 39415
mp 39412 39416 5350
mp 39333 39411 39417
mp 39301 39329 39418
mp 39177 39297 39419
mp 37092 5350 39420
intro 39421
= 2471 142
imp 39423 89
all 39424
imp 39425 89
spec 39424 1 5350
= 37452 1912
+ 1 2469
= 39429 33196
= 2469 142
imp 39430 39431
+ 1 38943
= 39433 13
= 38943 5
imp 39434 39435
all 39436
spec 46 2373 5350
spec 39437 127 39438
spec 39432 142 39439
= 2470 1
+ 8356 2373
+ 34433 2469
= 39443 1
* 394 25
* 542 150
= 39446 1
= 39446 2471
refl 39445
law 39449
subst 39448 25 5 5350 39450
subst 39447 2371 1912 5350 39451
= 1 39446
* 542 128
+ 34433 2471
= 39454 39455
* 549 8
+ 4168 4170
= 39457 39458
all 39459
spec 74 394 5350
spec 39460 17 39461
spec 39456 1 39462
subst 39453 39445 39442 39463 39450
subst 39444 39445 1912 39452 39464
= 2470 39429
= 1 34433
refl 8356
law 39468
subst 39467 8356 142 5350 39469
refl 37452
law 39471
subst 39466 142 8356 39470 39472
subst 39441 39442 1912 39465 39473
mp 39428 39440 39474
mp 37089 39427 39475
intro 39476
mp 39426 5350 39477
intro 39478
gen 39479
mp 122 5350 39480
intro 39481
dne 39482
mp 37092 5350 39483
intro 39484
mp 215 39422 39485
intro 39486
dne 39487
mp 37092 5350 39488
intro 39489
gen 39490
mp 39172 5350 39491
intro 39492
dne 39493
mp 34957 5350 39494
intro 39495
gen 39496
mp 271 5350 39497
intro 39498
dne 39499
intro 39500
intro 39501
gen 39502
gen 39503
gen 39504
mp 2645 39169 39505
intro 39506
mp 2616 5350 5350
intro 39508
intro 39509
mp 2618 5350 39510
intro 39511
dne 39512
mp 298 5350 5350
intro 39514
intro 39515
mp 2615 39513 39516
intro 39517
dne 39518
mp 298 5350 39519
mp 2618 5350 38556
intro 39521
dne 39522
mp 446 5350 39523
imp 527 446
imp 398 39525
all 39526
imp 39527 89
imp 36262 39528
imp 39529 89
imp 39530 89
imp 36554 39531
mp 39530 5350 5350
intro 39533
intro 39534
mp 39532 5350 39535
intro 39536
dne 39537
mp 39527 5350 5350
intro 39539
intro 39540
mp 39529 39538 39541
intro 39542
dne 39543
spec 39526 1 39544
mp 527 39545 5350
mp 446 39546 5350
intro 39547
intro 39548
gen 39549
mp 2622 39524 39550
intro 39551
mp 2625 39520 39552
intro 39553
intro 39554
gen 39555
gen 39556
gen 39557
mp 2632 39507 39558
intro 39559
imp 2586 89
all 39561
imp 39562 89
imp 37671 89
all 39564
imp 39565 89
spec 39564 1 5350
imp 2720 37671
imp 2761 37698
all 39569
imp 37791 37724
all 39571
all 39572
spec 2590 127 5350
spec 39573 17 39574
spec 39570 5 39575
spec 39568 1 39576
mp 2563 39577 5350
mp 2586 39567 39578
intro 39579
mp 39566 5350 39580
intro 39581
gen 39582
mp 2565 5350 39583
intro 39584
dne 39585
mp 39563 5350 39586
intro 39587
gen 39588
mp 2568 38300 39589
intro 39590
dne 39591
mp 2608 5350 39592
intro 39593
= 5 5
imp 206 39595
+ 59 17
= 39597 17
imp 39598 89
all 39599
imp 39600 89
imp 39601 89
imp 201 39602
imp 39603 89
imp 259 39604
imp 39605 89
imp 39596 39606
imp 39607 89
spec 2606 5 5350
intro 16401
mp 39596 5350 39610
mp 39605 39611 38363
intro 39612
mp 39608 39609 39613
intro 39614
mp 2608 5350 39615
intro 39616
mp 207 39594 39617
intro 39618
dne 39619
gen 39620
gen 39621
mp 2610 39560 39622
intro 39623
mp 2574 5350 38394
mp 453 5350 38387
spec 2577 5 5350
mp 2562 5350 37806
intro 39628
dne 39629
mp 2560 39627 39630
intro 39631
mp 2579 39626 39632
intro 39633
intro 39634
mp 2583 39625 39635
intro 39636
intro 39637
gen 39638
gen 39639
gen 39640
gen 39641
mp 2591 39624 39642
intro 39643
spec 367 1 5350
mp 259 39645 5350
imp 37581 89
all 39647
imp 39648 89
imp 37594 89
all 39650
imp 39651 89
subst 2592 5 208 5350 16401
= 7 183
imp 39654 89
all 39655
imp 39656 89
+ 1154 5
= 39658 142
imp 39659 89
all 39660
imp 39661 89
imp 39662 89
imp 39657 39663
imp 39664 89
imp 39665 89
all 39666
spec 330 1 5350
spec 329 17 39668
+ 35187 1
= 39670 394
imp 39671 89
imp 37238 39672
imp 39673 89
imp 39674 89
all 39675
imp 39676 89
imp 39677 89
all 39678
imp 39679 89
= 7 593
imp 39681 89
all 39682
imp 39683 89
+ 598 1
= 39685 542
imp 39686 89
imp 39684 39687
imp 39688 89
imp 39689 89
all 39690
imp 39691 89
imp 39692 89
all 39693
imp 39694 89
spec 39693 1 5350
imp 616 39660
imp 39697 89
spec 39675 5 5350
mp 616 5350 5350
mp 39659 39700 5350
intro 39701
mp 39698 39699 39702
intro 39703
mp 39677 39696 39704
intro 39705
mp 39695 5350 39706
intro 39707
gen 39708
mp 39661 5350 39709
intro 39710
dne 39711
intro 39712
mp 39662 5350 5350
intro 39714
intro 39715
mp 39664 5350 39716
intro 39717
dne 39718
mp 39662 39713 39719
intro 39720
mp 39657 5350 5350
intro 39722
intro 39723
mp 39664 5350 39724
intro 39725
dne 39726
mp 39657 39721 39727
intro 39728
mp 39665 39729 5350
mp 39680 5350 39730
intro 39731
gen 39732
mp 39667 39669 39733
intro 39734
dne 39735
subst 39652 208 5 39653 39736
mp 39649 5350 39737
intro 39738
gen 39739
mp 211 39646 39740
intro 39741
dne 39742
intro 39743
gen 39744
gen 39745
mp 2572 39644 39746
intro 39747
mp 102 5350 36860
spec 92 1 5350
mp 92 5350 39750
intro 5350
intro 39752
gen 39753
mp 2551 39751 39754
intro 39755
mp 2554 39749 39756
intro 39757
gen 39758
mp 2558 39748 39759
intro 39760
spec 229 1 5350
spec 228 0 39762
mp 2546 39763 5350
mp 112 39764 36417
intro 39765
gen 39766
mp 2548 39761 39767
intro 39768
imp 1337 402
imp 147 206
imp 39771 89
imp 39770 39772
imp 39773 89
imp 39774 89
all 39775
imp 39776 89
spec 39775 1 5350
mp 2534 5350 39752
mp 132 5350 5350
intro 39780
dne 39781
intro 39782
mp 2535 39779 39783
intro 39784
mp 2538 39778 39785
intro 39786
mp 39777 5350 39787
intro 39788
gen 39789
mp 218 39409 39790
intro 39791
dne 39792
mp 2541 5350 39793
intro 39794
= 15799 5
imp 219 39796
imp 123 1910
imp 39798 89
imp 39797 39799
imp 39800 89
spec 2539 0 5350
= 33801 1
spec 228 5 39762
mp 219 39804 5350
mp 123 39805 5350
subst 39803 1 5 39806 33805
intro 39807
mp 39797 5350 39808
mp 39798 39809 38356
intro 39810
mp 39801 39802 39811
intro 39812
mp 2541 5350 39813
intro 39814
mp 215 39795 39815
intro 39816
dne 39817
gen 39818
gen 39819
mp 2543 39769 39820
intro 39821
+ 0 2656
= 2655 39823
imp 39824 89
all 39825
imp 39826 89
imp 39827 89
all 39828
imp 39829 89
+ 17 37620
= 39831 2523
imp 39832 89
all 39833
imp 39834 89
spec 39828 0 5350
+ 5 36432
= 39837 38410
spec 39833 1 5350
= 39831 1
+ 0 163
= 1 39841
= 39841 1
+ 0 27660
spec 3 27660 5350
= 39841 2
refl 38410
law 39847
subst 39846 70 27660 35699 39848
subst 39843 39844 27660 39845 39849
subst 39842 38410 27660 39850 39848
subst 36425 27660 38410 39851 35699
subst 2763 70 38410 39852 36441
= 39831 25
refl 39837
law 39855
subst 39854 36432 0 36434 39856
subst 39840 33801 5 35642 39857
subst 39840 5 38410 39853 39858
mp 39838 39839 39859
intro 39860
mp 39835 39836 39861
intro 39862
mp 39830 5350 39863
intro 39864
gen 39865
mp 2521 5350 39866
intro 39867
dne 39868
intro 39869
gen 39870
gen 39871
mp 2533 39822 39872
intro 39873
+ 14202 2469
+ 2747 2471
= 39875 39876
imp 39877 89
all 39878
imp 39879 89
imp 39880 89
all 39881
imp 39882 89
+ 14238 4168
+ 3704 4170
= 39884 39885
imp 39886 89
all 39887
imp 39888 89
imp 39889 89
all 39890
imp 39891 89
* 542 378
+ 14202 39893
= 39894 39876
imp 39895 89
all 39896
imp 39897 89
spec 39890 69 5350
+ 161 37095
+ 378 37105
= 39900 39901
spec 39896 70 5350
= 39894 1
* 2372 17
* 38780 127
= 39906 1
* 2374 17
* 37460 127
= 39909 1
* 1 2883
+ 39911 2893
* 542 163
+ 2747 39913
= 1 39914
= 39914 1
+ 2893 39911
+ 36219 1
+ 1 36219
= 39918 39919
spec 15 2893 5350
spec 39920 39911 39921
+ 2893 37105
+ 36219 39913
= 39924 39918
= 39913 1
* 394 27660
* 542 33133
= 39928 1
* 1 8356
* 5 34433
= 39931 59
= 2471 38809
spec 66 394 5350
spec 39933 17 39934
refl 39930
law 39936
subst 39932 8356 2883 39935 39937
* 19892 17
* 14194 1
* 5 2471
= 39940 39941
spec 85 394 34537
spec 39942 17 39943
* 2373 17
* 2469 127
= 39946 33147
spec 39933 1 39934
refl 39945
law 39949
subst 39947 2373 19892 39948 39950
= 1 39946
all 38827
spec 86 394 5350
spec 39953 1 39954
spec 37109 17 39955
subst 39952 39945 39927 39956 39950
subst 39929 39945 39939 39951 39957
subst 39929 39939 39930 39944 39958
subst 39929 39930 39911 39938 39959
= 39913 2471
refl 37105
law 39962
subst 39961 70 27660 35699 39963
subst 39926 39927 39911 39960 39964
refl 39923
law 39966
subst 39925 37105 39911 39965 39967
+ 1 39913
= 39914 39969
refl 39901
law 39971
subst 39970 378 2893 37009 39972
subst 39916 39923 39917 39968 39973
subst 39916 39917 39912 39922 39974
subst 39915 39901 39912 39975 39972
+ 19892 127
* 39977 17
+ 14194 142
* 39979 127
= 39980 1
+ 39939 378
* 14194 127
+ 39983 2747
= 39984 1
+ 39911 378
* 5 18325
+ 39987 2747
+ 39987 1
= 39988 39989
refl 39986
law 39991
subst 39990 378 2893 37009 39992
+ 1 2747
= 39984 39994
= 39983 1
subst 39996 39930 39911 39938 39944
refl 39982
law 39998
subst 39995 39939 39911 39997 39999
subst 39985 39986 39912 39993 40000
* 39979 1
+ 39940 2656
= 40002 40003
+ 38922 5
* 40005 1
+ 38973 59
= 40006 40007
all 40008
spec 80 19892 5350
spec 40009 127 40010
spec 40004 17 40011
subst 39981 39982 39912 40001 40012
= 39909 33147
+ 127 19892
spec 33197 19892 33198
= 37460 143
subst 40017 2373 19892 39948 38901
subst 38782 40015 39977 40016 40018
refl 39908
law 40020
subst 40014 2374 39977 40019 40021
subst 39910 39978 39912 40013 40022
subst 39910 39912 39901 39976 40023
= 39906 33147
refl 39905
law 40026
subst 40025 2372 2374 5350 40027
subst 39907 39908 39901 40024 40028
* 5 2883
+ 40030 2888
= 1 39906
+ 19873 142
* 40033 17
+ 18315 394
* 40035 127
= 40036 1
* 19873 17
+ 40038 161
* 18315 127
+ 40040 14202
= 40041 1
+ 40030 161
* 17 18325
+ 40044 14202
+ 40044 1
= 40045 40046
refl 40043
law 40048
subst 40047 161 2888 36901 40049
+ 1 14202
= 40041 40051
= 40040 1
* 5 8356
* 17 34433
= 40055 70
refl 40054
law 40057
subst 40056 8356 2883 39935 40058
= 38851 38871
spec 36918 394 36919
spec 40060 17 40061
subst 40053 40054 40030 40059 40062
refl 40039
law 40064
subst 40052 40038 40030 40063 40065
subst 40042 40043 40031 40050 40066
* 40035 1
+ 38851 2373
= 40068 40069
+ 38852 5
* 40071 1
+ 38877 59
= 40072 40073
all 40074
spec 80 19873 5350
spec 40075 142 40076
spec 40070 17 40077
subst 40037 40039 40031 40067 40078
+ 142 19873
spec 35749 19873 35750
= 38780 1797
spec 39933 5 39934
refl 2372
law 40084
subst 40082 2371 19873 40083 40085
subst 38781 40080 40033 40081 40086
subst 40025 2372 40033 40087 40027
subst 39907 40034 40031 40079 40088
subst 40032 39905 40031 40089 40027
+ 2888 40030
+ 36605 1
+ 1 36605
= 40092 40093
spec 15 2888 5350
spec 40094 40030 40095
+ 2888 37095
+ 36605 39893
= 40098 40092
= 39893 1
* 394 33128
* 542 2893
= 40102 1
* 2371 17
* 25562 127
= 40105 33147
refl 40104
law 40107
subst 40106 2371 19873 40083 40108
= 1 40105
= 36757 38769
spec 39953 5 39954
spec 40111 17 40112
subst 40110 40104 40101 40113 40108
subst 40103 40104 40038 40109 40114
subst 40103 40038 40054 40062 40115
subst 40103 40054 40030 40059 40116
= 39893 2471
refl 37095
law 40119
subst 40118 69 33128 33150 40120
subst 40100 40101 40030 40117 40121
refl 40097
law 40123
subst 40099 37095 40030 40122 40124
+ 1 39893
= 39894 40126
refl 39900
law 40128
subst 40127 161 2888 36901 40129
subst 39904 40097 40091 40125 40130
subst 39904 40091 40031 40096 40131
subst 39904 40031 39905 40090 40132
subst 39904 39905 39901 40029 40133
mp 39902 39903 40134
intro 40135
mp 39898 39899 40136
intro 40137
mp 39892 5350 40138
intro 40139
gen 40140
mp 2377 5350 40141
intro 40142
dne 40143
mp 39883 5350 40144
intro 40145
gen 40146
mp 2380 5350 40147
intro 40148
dne 40149
intro 40150
gen 40151
gen 40152
gen 40153
gen 40154
mp 2518 39874 40155
intro 40156
+ 1912 2469
= 40158 2490
imp 40159 89
all 40160
imp 40161 89
imp 40162 89
all 40163
imp 40164 89
+ 1912 2471
= 2489 40166
imp 40167 89
all 40168
imp 40169 89
imp 40170 89
all 40171
imp 40172 89
+ 3009 4168
+ 2165 4170
= 40174 40175
imp 40176 89
all 40177
imp 40178 89
imp 40179 89
all 40180
imp 40181 89
+ 2165 4168
= 40183 38521
imp 40184 89
all 40185
imp 40186 89
imp 40187 89
all 40188
imp 40189 89
= 40174 38521
imp 40191 89
all 40192
imp 40193 89
imp 40194 89
all 40195
imp 40196 89
imp 40190 40197
imp 40182 40198
+ 35390 1887
= 40200 37491
imp 40201 89
all 40202
imp 40203 89
imp 40204 89
all 40205
imp 40206 89
= 40200 24189
imp 40208 89
all 40209
imp 40210 89
imp 40211 89
all 40212
imp 40213 89
imp 38673 40214
imp 40207 40215
all 40216
+ 127 4546
= 4545 40218
imp 40219 89
all 40220
imp 40221 89
imp 40222 89
all 40223
imp 40224 89
+ 127 4544
+ 17 4546
= 40226 40227
imp 40228 89
all 40229
imp 40230 89
imp 40231 89
all 40232
imp 40233 89
= 4545 40227
imp 40235 89
all 40236
imp 40237 89
imp 40238 89
all 40239
imp 40240 89
imp 40234 40241
imp 40225 40242
all 40243
all 40244
spec 2402 142 5350
spec 40245 150 40246
spec 40217 18 40247
spec 40199 25 40248
+ 394 4170
= 38681 40250
imp 40251 89
all 40252
imp 40253 89
imp 40254 89
all 40255
imp 40256 89
+ 34090 4168
+ 34042 4170
= 40258 40259
imp 40260 89
all 40261
imp 40262 89
imp 40263 89
all 40264
imp 40265 89
imp 40257 40266
+ 549 1887
= 40268 37491
imp 40269 89
all 40270
imp 40271 89
imp 40272 89
all 40273
imp 40274 89
+ 549 17
+ 40276 1887
+ 2439 1889
= 40277 40278
imp 40279 89
all 40280
imp 40281 89
imp 40282 89
all 40283
imp 40284 89
imp 40275 40285
all 40286
+ 148 4544
+ 2439 4546
= 40288 40289
imp 40290 89
all 40291
imp 40292 89
imp 40293 89
all 40294
imp 40295 89
imp 40225 40296
all 40297
all 40298
spec 2451 142 5350
spec 40299 127 40300
spec 40287 17 40301
spec 40267 5 40302
mp 2479 40303 5350
mp 40173 40249 40304
= 4169 37472
imp 40306 89
all 40307
imp 40308 89
imp 40309 89
all 40310
imp 40311 89
+ 2453 4168
+ 2455 4170
= 40313 40314
imp 40315 89
all 40316
imp 40317 89
imp 40318 89
all 40319
imp 40320 89
imp 40312 40321
= 24188 37491
imp 40323 89
all 40324
imp 40325 89
imp 40326 89
all 40327
imp 40328 89
+ 17 394
+ 40330 1887
+ 2455 1889
= 40331 40332
imp 40333 89
all 40334
imp 40335 89
imp 40336 89
all 40337
imp 40338 89
imp 40329 40339
all 40340
+ 2453 4544
+ 2455 4546
= 40342 40343
imp 40344 89
all 40345
imp 40346 89
imp 40347 89
all 40348
imp 40349 89
imp 40225 40350
all 40351
all 40352
spec 2467 142 5350
spec 40353 5 40354
spec 40341 1 40355
spec 40322 17 40356
mp 2488 40357 5350
mp 40165 40305 40358
intro 40359
intro 40360
gen 40361
gen 40362
gen 40363
gen 40364
gen 40365
mp 2504 40157 40366
intro 40367
+ 35671 2469
+ 33164 2471
= 40369 40370
imp 40371 89
all 40372
imp 40373 89
imp 40374 89
all 40375
imp 40376 89
+ 142 542
+ 40378 4168
+ 39212 4170
= 40379 40380
imp 40381 89
all 40382
imp 40383 89
imp 40384 89
all 40385
imp 40386 89
+ 35671 25562
= 40388 40370
imp 40389 89
all 40390
imp 40391 89
spec 40385 5 5350
spec 40390 1 5350
= 40388 1
+ 17 2372
+ 127 38780
= 40397 1
+ 17 2374
+ 127 37460
= 40400 1
+ 19892 2455
+ 33164 2469
= 1 40403
= 40403 1
+ 2455 19892
+ 33164 14194
= 40407 1
+ 17 39977
+ 14194 1
+ 127 40410
+ 14194 128
= 40411 40412
spec 35742 19892 35743
spec 40413 127 40414
+ 17 40015
+ 142 14194
+ 127 40417
= 40418 128
refl 40416
law 40420
subst 40419 40015 39977 40016 40421
+ 127 143
= 39182 40423
spec 35760 127 35761
spec 40424 19892 40425
subst 40408 40416 40409 40422 40426
subst 40408 40409 40402 40415 40427
= 40403 39182
refl 2456
law 40430
subst 40429 2373 19892 39948 40431
subst 40405 40406 40402 40428 40432
subst 40404 2456 40402 40433 40431
= 40400 128
refl 40399
law 40436
subst 40435 2374 39977 40019 40437
subst 40401 40409 40402 40415 40438
subst 40401 40402 2456 40434 40439
= 40397 128
refl 40396
law 40442
subst 40441 2372 2374 5350 40443
subst 40398 40399 2456 40440 40444
+ 19873 2453
= 1 40397
+ 17 40033
+ 18315 1
+ 127 40449
+ 18315 128
= 40450 40451
spec 35742 19873 35743
spec 40452 142 40453
subst 40441 2372 40033 40087 40443
subst 40398 40448 40446 40454 40455
subst 40447 40396 40446 40456 40443
+ 2453 19873
+ 35671 18315
= 40459 1
+ 17 40080
+ 394 18315
+ 127 40462
= 40463 128
refl 40461
law 40465
subst 40464 40080 40033 40081 40466
spec 35757 19873 35762
subst 40460 40461 40448 40467 40468
subst 40460 40448 40446 40454 40469
= 40388 35755
refl 2454
law 40472
subst 40471 2371 19873 40083 40473
subst 40395 40458 40446 40470 40474
subst 40395 40446 40396 40457 40475
subst 40395 40396 2456 40445 40476
mp 2457 40394 40477
intro 40478
mp 40392 40393 40479
intro 40480
mp 40387 5350 40481
intro 40482
gen 40483
mp 2377 5350 40484
intro 40485
dne 40486
mp 40377 5350 40487
intro 40488
gen 40489
mp 2380 5350 40490
intro 40491
dne 40492
intro 40493
gen 40494
gen 40495
gen 40496
gen 40497
mp 2468 40368 40498
intro 40499
+ 752 25562
= 40501 40166
imp 40502 89
all 40503
imp 40504 89
spec 40180 5 5350
spec 40503 1 5350
= 40501 1
+ 2372 17
+ 38780 127
= 40510 1
+ 2374 17
+ 37460 127
= 40513 1
= 1 40158
= 40158 1
= 40158 39429
refl 2440
law 40518
subst 40517 2439 2455 33199 40519
subst 40516 2456 40406 40432 40520
subst 40516 40406 40402 40428 40521
subst 40515 2440 40402 40522 40519
+ 39977 17
+ 39979 127
= 40525 1
+ 19892 2439
+ 14194 1912
= 40528 40410
refl 40527
law 40530
subst 40529 2439 2455 33199 40531
+ 39979 1
+ 14194 143
= 40533 40534
+ 40005 1
+ 38922 8
= 40536 40537
all 40538
spec 23 19892 5350
spec 40539 127 40540
spec 40535 17 40541
subst 40526 40527 40402 40532 40542
+ 1 127
= 40513 40544
refl 40512
law 40546
subst 40545 2374 39977 40019 40547
subst 40514 40524 40402 40543 40548
subst 40514 40402 2440 40523 40549
= 40510 40544
refl 40509
law 40552
subst 40551 2372 2374 5350 40553
subst 40511 40512 2440 40550 40554
= 1 40510
+ 40033 17
+ 40035 127
= 40558 1
+ 19873 148
+ 18315 752
= 40561 40449
refl 40560
law 40563
subst 40562 148 2453 35783 40564
+ 40035 1
+ 18315 1797
= 40566 40567
+ 40071 1
+ 38852 8
= 40569 40570
all 40571
spec 23 19873 5350
spec 40572 142 40573
spec 40568 17 40574
subst 40559 40560 40446 40565 40575
subst 40551 2372 40033 40087 40553
subst 40511 40557 40446 40576 40577
subst 40556 40509 40446 40578 40553
+ 1 25562
= 40501 40580
refl 2438
law 40582
subst 40581 148 2453 35783 40583
subst 40508 2454 40458 40474 40584
subst 40508 40458 40446 40470 40585
subst 40508 40446 40509 40579 40586
subst 40508 40509 2440 40555 40587
mp 2441 40507 40588
intro 40589
mp 40505 40506 40590
intro 40591
mp 40182 5350 40592
intro 40593
gen 40594
mp 2377 5350 40595
intro 40596
dne 40597
mp 40173 5350 40598
intro 40599
gen 40600
mp 2380 5350 40601
intro 40602
dne 40603
intro 40604
gen 40605
gen 40606
gen 40607
gen 40608
mp 2452 40500 40609
intro 40610
= 3617 593
imp 40612 89
all 40613
imp 40614 89
imp 40615 2800
= 799 872
imp 40617 89
all 40618
imp 40619 89
+ 837 127
= 40621 801
= 592 2139
imp 40623 89
all 40624
imp 40625 89
+ 2144 142
= 17 40627
imp 40628 89
all 40629
imp 40630 89
imp 40631 89
imp 40626 40632
imp 40633 89
imp 40634 89
imp 2136 40635
imp 40636 89
imp 40637 89
imp 770 40638
imp 40639 89
imp 40640 89
all 40641
imp 40642 89
imp 40643 89
all 40644
imp 40645 89
imp 40646 5625
imp 40647 89
imp 40648 89
imp 3662 40649
imp 40650 89
imp 40651 89
imp 40622 40652
imp 40653 89
imp 40654 89
all 40655
imp 40656 89
imp 40657 89
all 40658
imp 40659 89
imp 40660 89
all 40661
imp 40662 89
imp 40663 89
all 40664
imp 40665 89
imp 40620 40666
imp 40667 89
imp 40616 40668
imp 40669 89
imp 40615 206
imp 40646 905
imp 40672 89
imp 40673 89
imp 3662 40674
imp 40675 89
imp 40676 89
imp 40622 40677
imp 40678 89
imp 40679 89
all 40680
imp 40681 89
imp 40682 89
all 40683
imp 40684 89
imp 40685 89
all 40686
imp 40687 89
imp 40688 89
all 40689
imp 40690 89
imp 40620 40691
imp 40692 89
imp 40671 40693
imp 40694 89
imp 40695 24197
imp 40670 40696
= 5432 872
imp 40698 89
all 40699
imp 40700 89
imp 40701 1332
= 1569 1197
imp 40703 89
all 40704
imp 40705 89
+ 801 127
= 40707 1347
= 592 3637
imp 40709 89
all 40710
imp 40711 89
+ 3642 142
= 17 40713
imp 40714 89
all 40715
imp 40716 89
imp 40717 89
imp 40712 40718
imp 40719 89
imp 40720 89
imp 3634 40721
imp 40722 89
imp 40723 89
imp 770 40724
imp 40725 89
imp 40726 89
all 40727
imp 40728 89
imp 40729 89
all 40730
imp 40731 89
imp 40732 1404
imp 40733 89
imp 40734 89
imp 5477 40735
imp 40736 89
imp 40737 89
imp 40708 40738
imp 40739 89
imp 40740 89
all 40741
imp 40742 89
imp 40743 89
all 40744
imp 40745 89
imp 40746 89
all 40747
imp 40748 89
imp 40749 89
all 40750
imp 40751 89
imp 40706 40752
imp 40753 89
imp 40702 40754
imp 40755 89
imp 40701 206
imp 40732 905
imp 40758 89
imp 40759 89
imp 5477 40760
imp 40761 89
imp 40762 89
imp 40708 40763
imp 40764 89
imp 40765 89
all 40766
imp 40767 89
imp 40768 89
all 40769
imp 40770 89
imp 40771 89
all 40772
imp 40773 89
imp 40774 89
all 40775
imp 40776 89
imp 40706 40777
imp 40778 89
imp 40757 40779
imp 40780 89
imp 40781 119
imp 40756 40782
all 40783
= 7031 127
imp 40785 89
all 40786
imp 40787 89
imp 40788 1332
= 128 837
imp 40790 89
all 40791
imp 40792 89
= 1338 1835
imp 7076 1407
imp 40795 89
imp 40796 89
imp 40794 40797
imp 40798 89
imp 40799 89
all 40800
imp 40801 89
imp 40802 89
all 40803
imp 40804 89
imp 40805 89
all 40806
imp 40807 89
imp 40808 89
all 40809
imp 40810 89
imp 40793 40811
imp 40812 89
imp 40789 40813
imp 40814 89
imp 40788 206
imp 7076 1432
imp 40817 89
imp 40818 89
imp 40794 40819
imp 40820 89
imp 40821 89
all 40822
imp 40823 89
imp 40824 89
all 40825
imp 40826 89
imp 40827 89
all 40828
imp 40829 89
imp 40830 89
all 40831
imp 40832 89
imp 40793 40833
imp 40834 89
imp 40816 40835
imp 40836 89
imp 40837 119
imp 40815 40838
all 40839
all 40840
spec 1458 591 5350
spec 40841 313 40842
spec 40784 17 40843
spec 40697 8 40844
mp 2428 40845 5350
= 1569 394
imp 40847 89
all 40848
imp 40849 89
imp 40850 1588
= 1797 542
imp 40852 89
all 40853
imp 40854 89
= 1802 800
imp 1743 5653
imp 40857 89
imp 40858 89
imp 40856 40859
imp 40860 89
imp 40861 89
all 40862
imp 40863 89
imp 40864 89
all 40865
imp 40866 89
imp 40867 89
all 40868
imp 40869 89
imp 40870 89
all 40871
imp 40872 89
imp 40855 40873
imp 40874 89
imp 40851 40875
imp 40876 89
= 1569 593
imp 40878 89
all 40879
imp 40880 89
imp 40881 206
= 40621 800
imp 1743 40674
imp 40884 89
imp 40885 89
imp 40883 40886
imp 40887 89
imp 40888 89
all 40889
imp 40890 89
imp 40891 89
all 40892
imp 40893 89
imp 40894 89
all 40895
imp 40896 89
imp 40897 89
all 40898
imp 40899 89
imp 33991 40900
imp 40901 89
imp 40882 40902
imp 40903 89
imp 40615 33074
* 59 3009
= 40906 17
imp 40907 89
imp 899 40908
imp 40909 89
imp 40910 89
imp 40646 40911
imp 40912 89
imp 40913 89
imp 3662 40914
imp 40915 89
imp 40916 89
imp 40622 40917
imp 40918 89
imp 40919 89
all 40920
imp 40921 89
imp 40922 89
all 40923
imp 40924 89
imp 40925 89
all 40926
imp 40927 89
imp 40928 89
all 40929
imp 40930 89
imp 40620 40931
imp 40932 89
imp 40905 40933
imp 40934 89
imp 40904 40935
imp 40877 40936
imp 1202 1332
imp 1248 5892
imp 40939 89
imp 40940 89
imp 1211 40941
imp 40942 89
imp 40943 89
all 40944
imp 40945 89
imp 40946 89
all 40947
imp 40948 89
imp 40949 89
all 40950
imp 40951 89
imp 40952 89
all 40953
imp 40954 89
imp 1209 40955
imp 40956 89
imp 40938 40957
imp 40958 89
= 1198 872
imp 40960 89
all 40961
imp 40962 89
imp 40963 206
= 40707 829
imp 1248 40760
imp 40966 89
imp 40967 89
imp 40965 40968
imp 40969 89
imp 40970 89
all 40971
imp 40972 89
imp 40973 89
all 40974
imp 40975 89
imp 40976 89
all 40977
imp 40978 89
imp 40979 89
all 40980
imp 40981 89
imp 1573 40982
imp 40983 89
imp 40964 40984
imp 40985 89
imp 40701 231
imp 40732 2171
imp 40988 89
imp 40989 89
imp 5477 40990
imp 40991 89
imp 40992 89
imp 40708 40993
imp 40994 89
imp 40995 89
all 40996
imp 40997 89
imp 40998 89
all 40999
imp 41000 89
imp 41001 89
all 41002
imp 41003 89
imp 41004 89
all 41005
imp 41006 89
imp 40706 41007
imp 41008 89
imp 40987 41009
imp 41010 89
imp 40986 41011
imp 40959 41012
all 41013
= 5719 313
imp 41015 89
all 41016
imp 41017 89
imp 41018 206
= 2240 771
imp 5889 2279
imp 41021 89
imp 41022 89
imp 41020 41023
imp 41024 89
imp 41025 89
all 41026
imp 41027 89
imp 41028 89
all 41029
imp 41030 89
imp 41031 89
all 41032
imp 41033 89
imp 41034 89
all 41035
imp 41036 89
imp 34085 41037
imp 41038 89
imp 41019 41039
imp 41040 89
= 7031 313
imp 41042 89
all 41043
imp 41044 89
imp 41045 231
= 695 837
imp 41047 89
all 41048
imp 41049 89
= 2240 1835
imp 7076 2338
imp 41052 89
imp 41053 89
imp 41051 41054
imp 41055 89
imp 41056 89
all 41057
imp 41058 89
imp 41059 89
all 41060
imp 41061 89
imp 41062 89
all 41063
imp 41064 89
imp 41065 89
all 41066
imp 41067 89
imp 41050 41068
imp 41069 89
imp 41046 41070
imp 41071 89
imp 41041 41072
imp 24336 41073
all 41074
all 41075
spec 2364 142 5350
spec 41076 127 41077
spec 41014 5 41078
spec 40937 1 41079
mp 2051 41080 5350
mp 2121 41081 5350
mp 2195 40846 41082
intro 41083
intro 41084
intro 41085
gen 41086
gen 41087
gen 41088
gen 41089
gen 41090
mp 2437 40611 41091
intro 41092
= 2470 38735
imp 41094 89
all 41095
imp 41096 89
imp 41097 89
all 41098
imp 41099 89
= 38681 38743
imp 41101 89
all 41102
imp 41103 89
imp 41104 89
all 41105
imp 41106 89
= 40268 38752
imp 41108 89
all 41109
imp 41110 89
imp 41111 89
all 41112
imp 41113 89
+ 720 4544
+ 542 4546
= 41115 41116
imp 41117 89
all 41118
imp 41119 89
imp 41120 89
all 41121
imp 41122 89
* 720 148
+ 549 41124
= 41125 38752
imp 41126 89
all 41127
imp 41128 89
spec 41121 150 5350
* 549 150
+ 542 41131
* 549 25
+ 142 41133
= 41132 41134
spec 41127 25 5350
= 41125 1
+ 542 38776
+ 41138 4168
+ 549 25566
+ 41140 39390
= 41141 1
+ 394 38943
+ 41143 4168
+ 542 37928
+ 41145 39390
= 41146 1
+ 37471 38943
+ 542 39390
+ 41149 37928
= 41150 1
+ 38743 38943
+ 24188 37928
= 41153 1
+ 38922 142
+ 16178 41155
* 720 150
+ 394 41157
= 1 41158
= 41158 1
+ 16178 38922
+ 142 41161
* 5 720
+ 41163 14176
+ 394 41164
= 41165 1
+ 142 38922
+ 16178 41167
+ 394 14176
+ 41163 41169
+ 41163 1
= 41170 41171
spec 35749 38922 35750
refl 41168
law 41174
subst 41172 41167 41155 41173 41175
+ 394 41171
+ 41163 1797
= 41177 41178
+ 542 8
+ 5 1205
= 41180 41181
all 41182
spec 34 142 5350
spec 41183 16178 41184
spec 41179 38922 41185
subst 41166 41168 41156 41176 41186
= 41158 1797
= 41157 1
* 549 42
* 720 35550
= 41191 1
+ 4170 38943
+ 1887 37928
= 41194 1
+ 16178 38943
+ 41163 37928
= 41197 41171
= 1889 28387
spec 66 549 5350
spec 41199 17 41200
refl 41196
law 41202
subst 41198 38943 38922 41201 41203
+ 1 37928
= 41194 41205
spec 41199 1 41200
refl 41193
law 41208
subst 41206 4170 16178 41207 41209
subst 41195 41196 41161 41204 41210
* 720 8
+ 1887 1889
= 41212 41213
* 800 8
+ 4544 4546
= 41215 41216
all 41217
spec 74 549 5350
spec 41218 1 41219
spec 41214 17 41220
subst 41192 41193 41161 41211 41221
= 41157 1889
= 128 40544
spec 15 17 5350
spec 41224 1 41225
refl 41133
law 41227
subst 41223 25 42 41226 41228
subst 41189 41190 41161 41222 41229
refl 41134
law 41231
subst 41188 41133 41161 41230 41232
subst 41160 41162 41156 41187 41233
subst 41159 41134 41156 41234 41232
+ 16178 142
+ 41236 38922
+ 41163 394
+ 41238 14176
= 41239 1
+ 41238 1
= 41241 41178
* 17 800
+ 41243 5
+ 41244 1
+ 41243 8
= 41245 41246
all 41247
spec 23 16178 5350
spec 41248 142 41249
spec 41242 38922 41250
subst 41240 41168 41156 41176 41251
+ 41236 38943
+ 41238 37928
= 41254 41241
refl 41253
law 41256
subst 41255 38943 38922 41201 41257
= 41153 41205
= 24188 1
+ 142 16178
spec 35749 16178 35750
= 24188 1797
refl 38743
law 41264
subst 41263 4170 16178 41207 41265
subst 41260 41261 41236 41262 41266
refl 41152
law 41268
subst 41259 38743 41236 41267 41269
subst 41154 41253 41237 41258 41270
subst 41154 41237 41156 41252 41271
subst 41154 41156 41134 41235 41272
= 41150 41205
refl 41148
law 41275
subst 41274 37471 38743 5350 41276
subst 41151 41152 41134 41273 41277
+ 38922 394
+ 38811 41279
= 1 41150
+ 38811 394
+ 41282 38922
* 17 720
+ 41284 542
+ 41285 14176
= 41286 1
+ 394 38922
+ 38811 41288
+ 542 14176
+ 41284 41290
+ 41284 1
= 41291 41292
spec 15750 38922 15751
refl 41289
law 41295
subst 41293 41288 41279 41294 41296
+ 41285 1
+ 41284 1205
= 41298 41299
* 127 800
+ 41301 5
+ 41302 1
+ 41301 8
= 41303 41304
all 41305
spec 23 38811 5350
spec 41306 394 41307
spec 41300 38922 41308
subst 41287 41289 41280 41297 41309
+ 41282 38943
+ 41285 37928
= 41312 41298
refl 41311
law 41314
subst 41313 38943 38922 41201 41315
= 41149 1
+ 394 38811
spec 15750 38811 15751
= 41149 1205
spec 41199 5 41200
refl 37471
law 41322
subst 41320 4168 38811 41321 41323
subst 41317 41318 41282 41319 41324
subst 41274 37471 41282 41325 41276
subst 41151 41311 41283 41316 41326
subst 41151 41283 41280 41310 41327
subst 41281 41148 41280 41328 41276
+ 41279 38811
+ 14176 542
+ 41331 41284
= 41332 1
+ 38922 41282
+ 14176 41292
+ 14176 1
+ 41284 41336
= 41335 41337
* 142 800
+ 41339 8
+ 41339 1
+ 5 41341
= 41340 41342
all 41343
spec 34 38922 5350
spec 41344 38811 41345
spec 41338 394 41346
+ 38922 41318
+ 542 41284
+ 14176 41349
= 41350 41336
refl 41348
law 41352
subst 41351 41318 41282 41319 41353
+ 41331 1
+ 14176 1205
= 41355 41356
+ 41339 5
+ 41358 1
= 41359 41340
all 41360
spec 23 38922 5350
spec 41361 394 41362
spec 41357 38811 41363
subst 41333 41348 41334 41354 41364
subst 41333 41334 41280 41347 41365
+ 41279 4168
+ 41331 39390
= 41368 41355
refl 41367
law 41370
subst 41369 4168 38811 41321 41371
+ 1 39390
= 41146 41373
= 41145 1
= 41145 1205
refl 41143
law 41377
subst 41376 38943 38922 41201 41378
subst 41375 41288 41279 41294 41379
refl 41144
law 41381
subst 41374 41143 41279 41380 41382
subst 41147 41367 41330 41372 41383
subst 41147 41330 41280 41366 41384
subst 41147 41280 41148 41329 41385
subst 41147 41148 41134 41278 41386
= 41141 41373
refl 41139
law 41389
subst 41388 41138 41143 5350 41390
subst 41142 41144 41134 41387 41391
+ 38852 542
+ 38811 41393
= 1 41141
+ 41393 38811
* 142 720
+ 41397 549
+ 41398 41284
= 41399 1
+ 38811 542
+ 38852 41401
+ 41397 41292
+ 41397 1
+ 41284 41404
= 41403 41405
* 394 800
+ 41407 8
+ 41407 1
+ 5 41409
= 41408 41410
all 41411
spec 34 38852 5350
spec 41412 38811 41413
spec 41406 542 41414
+ 542 38811
+ 38852 41416
+ 549 41284
+ 41397 41418
= 41419 41404
spec 27104 38811 27105
refl 41417
law 41422
subst 41420 41416 41401 41421 41423
+ 41398 1
+ 41397 5915
= 41425 41426
+ 41407 5
+ 41428 1
= 41429 41408
all 41430
spec 23 38852 5350
spec 41431 542 41432
spec 41427 38811 41433
subst 41400 41417 41402 41424 41434
subst 41400 41402 41394 41415 41435
+ 41393 4168
+ 41398 39390
= 41438 41425
refl 41437
law 41440
subst 41439 4168 38811 41321 41441
= 41140 1
+ 542 38852
spec 27104 38852 27105
= 41140 5915
spec 41199 127 41200
refl 41138
law 41448
subst 41446 38776 38852 41447 41449
subst 41443 41444 41393 41445 41450
subst 41388 41138 41393 41451 41390
subst 41142 41437 41396 41442 41452
subst 41142 41396 41394 41436 41453
subst 41395 41139 41394 41454 41390
+ 38811 38852
+ 542 41456
+ 41284 41397
+ 549 41458
= 41459 1
+ 38811 41444
+ 549 41397
+ 41284 41462
= 41463 41292
refl 41461
law 41465
subst 41464 41444 41393 41445 41466
+ 549 41292
+ 41284 5915
= 41468 41469
spec 27013 38811 27014
spec 41470 38852 41471
subst 41460 41461 41394 41467 41472
= 41125 5915
= 41124 1
* 549 35550
* 720 2453
= 41477 1
+ 4168 38776
+ 39390 25566
= 41480 1
+ 38811 38776
+ 41284 25566
= 41483 41292
refl 41482
law 41485
subst 41484 38776 38852 41447 41486
+ 1 25566
= 41480 41488
refl 41479
law 41490
subst 41489 4168 38811 41321 41491
subst 41481 41482 41456 41487 41492
* 720 25
+ 39390 1889
= 41494 41495
spec 41218 5 41219
spec 41496 127 41497
subst 41478 41479 41456 41493 41498
= 41124 1889
refl 41131
law 41501
subst 41500 150 35550 35606 41502
subst 41475 41476 41456 41499 41503
refl 41132
law 41505
subst 41474 41131 41456 41504 41506
subst 41137 41457 41394 41473 41507
subst 41137 41394 41139 41455 41508
subst 41137 41139 41134 41392 41509
mp 41135 41136 41510
intro 41511
mp 41129 41130 41512
intro 41513
mp 41123 5350 41514
intro 41515
gen 41516
mp 38746 5350 41517
intro 41518
dne 41519
mp 41114 5350 41520
intro 41521
gen 41522
mp 38749 5350 41523
intro 41524
dne 41525
mp 41107 5350 41526
intro 41527
gen 41528
mp 2377 5350 41529
intro 41530
dne 41531
mp 41100 5350 41532
intro 41533
gen 41534
mp 2380 5350 41535
intro 41536
dne 41537
intro 41538
intro 41539
gen 41540
gen 41541
gen 41542
gen 41543
mp 2403 41093 41544
intro 41545
= 8623 17
imp 41547 89
all 41548
imp 41549 89
imp 41550 206
= 752 872
= 799 2251
imp 41553 89
all 41554
imp 41555 89
+ 2256 394
= 17 41557
imp 41558 89
all 41559
imp 41560 89
imp 41561 89
imp 41556 41562
imp 41563 89
imp 41564 89
imp 2248 41565
imp 41566 89
imp 41567 89
imp 770 41568
imp 41569 89
imp 41570 89
all 41571
imp 41572 89
imp 41573 89
all 41574
imp 41575 89
imp 41576 908
imp 41577 89
imp 41578 89
imp 41552 41579
imp 41580 89
imp 41581 89
all 41582
imp 41583 89
imp 41584 89
all 41585
imp 41586 89
imp 41587 89
all 41588
imp 41589 89
imp 41590 89
all 41591
imp 41592 89
imp 37166 41593
imp 41594 89
imp 41551 41595
imp 41596 89
imp 41597 89
all 41598
imp 41599 89
all 41600
imp 2369 41601
all 41602
imp 33099 89
all 41604
imp 41605 89
all 41606
ind 2369
imp 259 1910
imp 1827 1970
imp 41610 89
imp 41611 89
imp 22795 41612
imp 41613 89
imp 41614 89
all 41615
imp 41616 89
imp 41617 89
all 41618
imp 41619 89
imp 41620 89
all 41621
imp 41622 89
imp 41623 89
all 41624
imp 41625 89
imp 2546 41626
imp 41627 89
imp 41609 41628
imp 41629 89
spec 41604 0 5350
imp 259 41630
spec 1993 0 5350
spec 41632 1 41633
mp 259 41634 36422
mp 41630 41631 41635
intro 41636
mp 41606 5350 41637
intro 41638
imp 259 1476
imp 1827 2208
imp 41641 89
imp 41642 89
imp 22795 41643
imp 41644 89
imp 41645 89
all 41646
imp 41647 89
imp 41648 89
all 41649
imp 41650 89
imp 41651 89
all 41652
imp 41653 89
imp 41654 89
all 41655
imp 41656 89
imp 2546 41657
imp 41658 89
imp 41640 41659
imp 41660 89
spec 41604 51 5350
subst 41661 0 1 36351 28544
mp 41661 41662 41663
intro 41664
mp 41606 5350 41665
intro 41666
mp 207 41639 41667
intro 41668
dne 41669
gen 41670
mp 41607 41608 41671
spec 213 1 5350
mp 207 41673 5350
= 2301 127
imp 41675 89
all 41676
imp 41677 89
imp 41678 206
= 1338 1197
imp 2335 1432
imp 41681 89
imp 41682 89
imp 41680 41683
imp 41684 89
imp 41685 89
all 41686
imp 41687 89
imp 41688 89
all 41689
imp 41690 89
imp 41691 89
all 41692
imp 41693 89
imp 41694 89
all 41695
imp 41696 89
imp 37244 41697
imp 41698 89
imp 41679 41699
imp 41700 89
imp 41701 89
all 41702
imp 41703 89
= 592 17
imp 41705 89
all 41706
imp 41707 89
imp 41708 206
= 752 549
imp 1374 908
imp 41711 89
imp 41712 89
imp 41710 41713
imp 41714 89
imp 41715 89
all 41716
imp 41717 89
imp 41718 89
all 41719
imp 41720 89
imp 41721 89
all 41722
imp 41723 89
imp 41724 89
all 41725
imp 41726 89
imp 33946 41727
imp 41728 89
imp 41709 41729
imp 41730 89
imp 41731 89
all 41732
spec 25332 1 5350
= 2123 142
imp 41735 89
all 41736
imp 41737 89
imp 41738 206
= 143 593
imp 41740 89
all 41741
imp 41742 89
= 1718 837
imp 2164 3105
imp 41745 89
imp 41746 89
imp 41744 41747
imp 41748 89
imp 41749 89
all 41750
imp 41751 89
imp 41752 89
all 41753
imp 41754 89
imp 41755 89
all 41756
imp 41757 89
imp 41758 89
all 41759
imp 41760 89
imp 41743 41761
imp 41762 89
imp 41739 41763
imp 41764 89
imp 41765 89
all 41766
imp 41767 89
= 799 313
imp 41769 89
all 41770
imp 41771 89
imp 41772 206
= 2240 720
imp 2030 2279
imp 41775 89
imp 41776 89
imp 41774 41777
imp 41778 89
imp 41779 89
all 41780
imp 41781 89
imp 41782 89
all 41783
imp 41784 89
imp 41785 89
all 41786
imp 41787 89
imp 41788 89
all 41789
imp 41790 89
imp 2746 41791
imp 41792 89
imp 41773 41793
imp 41794 89
imp 41795 89
all 41796
spec 25379 6 5350
imp 3683 89
all 41799
imp 41800 89
imp 41738 231
imp 1767 2171
imp 41803 89
imp 41804 89
imp 2164 41805
imp 41806 89
imp 41807 89
imp 41744 41808
imp 41809 89
imp 41810 89
all 41811
imp 41812 89
imp 41813 89
all 41814
imp 41815 89
imp 41816 89
all 41817
imp 41818 89
imp 41819 89
all 41820
imp 41821 89
imp 41743 41822
imp 41823 89
imp 41802 41824
imp 41825 89
spec 41799 8 5350
= 3617 5
imp 41828 89
all 41829
imp 41830 89
= 18 0
imp 41831 41832
= 8 872
imp 41834 89
all 41835
imp 41836 89
= 1912 801
* 59 14233
= 41839 17
imp 41840 89
imp 899 41841
imp 41842 89
imp 41843 89
imp 1961 41844
imp 41845 89
imp 41846 89
imp 3662 41847
imp 41848 89
imp 41849 89
imp 41838 41850
imp 41851 89
imp 41852 89
all 41853
imp 41854 89
imp 41855 89
all 41856
imp 41857 89
imp 41858 89
all 41859
imp 41860 89
imp 41861 89
all 41862
imp 41863 89
imp 41837 41864
imp 41865 89
imp 41833 41866
imp 41867 89
subst 6950 127 183 5350 27841
= 799 127
imp 41870 89
all 41871
imp 41872 89
imp 41873 1332
= 1338 720
imp 2030 1407
imp 41876 89
imp 41877 89
imp 41875 41878
imp 41879 89
imp 41880 89
all 41881
imp 41882 89
imp 41883 89
all 41884
imp 41885 89
imp 41886 89
all 41887
imp 41888 89
imp 41889 89
all 41890
imp 41891 89
imp 38090 41892
imp 41893 89
imp 41874 41894
imp 41895 89
imp 1712 1588
imp 1767 1684
imp 41898 89
imp 41899 89
imp 1743 41900
imp 41901 89
imp 41902 89
imp 1719 41903
imp 41904 89
imp 41905 89
all 41906
imp 41907 89
imp 41908 89
all 41909
imp 41910 89
imp 41911 89
all 41912
imp 41913 89
imp 41914 89
all 41915
imp 41916 89
imp 1717 41917
imp 41918 89
imp 41897 41919
imp 41920 89
imp 4879 33074
imp 2097 40911
imp 41923 89
imp 41924 89
imp 3662 41925
imp 41926 89
imp 41927 89
imp 4885 41928
imp 41929 89
imp 41930 89
all 41931
imp 41932 89
imp 41933 89
all 41934
imp 41935 89
imp 41936 89
all 41937
imp 41938 89
imp 41939 89
all 41940
imp 41941 89
imp 4884 41942
imp 41943 89
imp 41922 41944
imp 41945 89
imp 5256 41946
imp 41921 41947
imp 4516 1332
imp 1862 1404
imp 41950 89
imp 41951 89
imp 1248 41952
imp 41953 89
imp 41954 89
imp 4522 41955
imp 41956 89
imp 41957 89
all 41958
imp 41959 89
imp 41960 89
all 41961
imp 41962 89
imp 41963 89
all 41964
imp 41965 89
imp 41966 89
all 41967
imp 41968 89
imp 4521 41969
imp 41970 89
imp 41949 41971
imp 41972 89
= 1198 593
imp 41974 89
all 41975
imp 41976 89
imp 41977 206
= 40621 829
imp 1248 40674
imp 41980 89
imp 41981 89
imp 41979 41982
imp 41983 89
imp 41984 89
all 41985
imp 41986 89
imp 41987 89
all 41988
imp 41989 89
imp 41990 89
all 41991
imp 41992 89
imp 41993 89
all 41994
imp 41995 89
imp 34568 41996
imp 41997 89
imp 41978 41998
imp 41999 89
= 5432 593
imp 42001 89
all 42002
imp 42003 89
imp 42004 231
= 799 1197
imp 42006 89
all 42007
imp 42008 89
= 40621 1347
imp 40646 2171
imp 42011 89
imp 42012 89
imp 5477 42013
imp 42014 89
imp 42015 89
imp 42010 42016
imp 42017 89
imp 42018 89
all 42019
imp 42020 89
imp 42021 89
all 42022
imp 42023 89
imp 42024 89
all 42025
imp 42026 89
imp 42027 89
all 42028
imp 42029 89
imp 42009 42030
imp 42031 89
imp 42005 42032
imp 42033 89
imp 42000 42034
imp 41973 42035
all 42036
spec 41076 17 41077
spec 42037 5 42038
spec 41948 1 42039
mp 41896 42040 5350
mp 41795 42041 5350
subst 41868 183 127 41869 42042
mp 41826 41827 42043
intro 42044
mp 41801 5350 42045
intro 42046
gen 42047
mp 41797 41798 42048
intro 42049
dne 42050
mp 41768 5350 42051
intro 42052
gen 42053
mp 41733 41734 42054
intro 42055
dne 42056
mp 41704 5350 42057
intro 42058
gen 42059
mp 211 41674 42060
intro 42061
dne 42062
mp 41600 5350 42063
intro 42064
= 8147 5
imp 42066 89
all 42067
imp 42068 89
imp 42069 1476
= 8 183
imp 42071 89
all 42072
imp 42073 89
= 1912 593
= 799 8284
imp 42076 89
all 42077
imp 42078 89
+ 8289 394
= 17 42080
imp 42081 89
all 42082
imp 42083 89
imp 42084 89
imp 42079 42085
imp 42086 89
imp 42087 89
imp 8282 42088
imp 42089 89
imp 42090 89
imp 770 42091
imp 42092 89
imp 42093 89
all 42094
imp 42095 89
imp 42096 89
all 42097
imp 42098 89
imp 42099 2208
imp 42100 89
imp 42101 89
imp 42075 42102
imp 42103 89
imp 42104 89
all 42105
imp 42106 89
imp 42107 89
all 42108
imp 42109 89
imp 42110 89
all 42111
imp 42112 89
imp 42113 89
all 42114
imp 42115 89
imp 42074 42116
imp 42117 89
imp 42070 42118
imp 42119 89
spec 41598 51 5350
= 8623 5
imp 42122 89
all 42123
imp 42124 89
imp 42125 1476
= 8 313
imp 42127 89
all 42128
imp 42129 89
= 1912 872
imp 41576 2208
imp 42132 89
imp 42133 89
imp 42131 42134
imp 42135 89
imp 42136 89
all 42137
imp 42138 89
imp 42139 89
all 42140
imp 42141 89
imp 42142 89
all 42143
imp 42144 89
imp 42145 89
all 42146
imp 42147 89
imp 42130 42148
imp 42149 89
imp 42126 42150
imp 42151 89
spec 1567 6 5350
subst 42152 0 1 36351 42153
mp 42120 42121 42154
intro 42155
mp 41600 5350 42156
intro 42157
mp 207 42065 42158
intro 42159
dne 42160
gen 42161
intro 42162
gen 42163
mp 41603 41672 42164
mp 2370 41546 42165
intro 42166
imp 1331 89
= 127 17
imp 42169 89
imp 37291 89
imp 37906 38050
imp 665 42172
spec 225 17 5350
spec 42173 127 42174
imp 34182 89
= 8 394
imp 42177 89
all 42178
imp 42179 89
imp 42176 42180
spec 948 127 5350
spec 42181 17 42182
mp 42168 42183 5350
mp 1337 42175 42184
subst 2573 17 127 5350 16505
mp 42169 5350 42186
intro 42187
mp 42171 42185 42188
imp 2127 41832
imp 2097 41844
imp 42191 89
imp 42192 89
imp 2164 42193
imp 42194 89
imp 42195 89
imp 2129 42196
imp 42197 89
imp 42198 89
all 42199
imp 42200 89
imp 42201 89
all 42202
imp 42203 89
imp 42204 89
all 42205
imp 42206 89
imp 42207 89
all 42208
imp 42209 89
imp 597 42210
imp 42211 89
imp 42190 42212
imp 42213 89
imp 2055 1332
imp 2030 3594
imp 42216 89
imp 42217 89
imp 2062 42218
imp 42219 89
imp 42220 89
all 42221
imp 42222 89
imp 42223 89
all 42224
imp 42225 89
imp 42226 89
all 42227
imp 42228 89
imp 42229 89
all 42230
imp 42231 89
imp 2060 42232
imp 42233 89
imp 42215 42234
imp 42235 89
imp 2000 1588
imp 2030 41900
imp 42238 89
imp 42239 89
imp 2006 42240
imp 42241 89
imp 42242 89
all 42243
imp 42244 89
imp 42245 89
all 42246
imp 42247 89
imp 42248 89
all 42249
imp 42250 89
imp 42251 89
all 42252
imp 42253 89
imp 2005 42254
imp 42255 89
imp 42237 42256
imp 42257 89
+ 591 5
= 42259 394
imp 40850 2800
imp 1862 5625
imp 42262 89
imp 42263 89
imp 1743 42264
imp 42265 89
imp 42266 89
imp 40856 42267
imp 42268 89
imp 42269 89
all 42270
imp 42271 89
imp 42272 89
all 42273
imp 42274 89
imp 42275 89
all 42276
imp 42277 89
imp 42278 89
all 42279
imp 42280 89
imp 40855 42281
imp 42282 89
imp 42261 42283
imp 42284 89
imp 40615 28487
+ 549 142
* 59 42287
= 42288 17
imp 42289 89
imp 899 42290
imp 42291 89
imp 42292 89
imp 40646 42293
imp 42294 89
imp 42295 89
imp 3662 42296
imp 42297 89
imp 42298 89
imp 40622 42299
imp 42300 89
imp 42301 89
all 42302
imp 42303 89
imp 42304 89
all 42305
imp 42306 89
imp 42307 89
all 42308
imp 42309 89
imp 42310 89
all 42311
imp 42312 89
imp 40620 42313
imp 42314 89
imp 42286 42315
imp 42316 89
imp 40904 42317
imp 42285 42318
imp 42260 42319
+ 593 17
= 42321 542
imp 42322 41013
all 42323
+ 872 17
= 42325 549
= 5719 549
imp 42327 89
all 42328
imp 42329 89
imp 42330 1332
= 5915 720
imp 42332 89
all 42333
imp 42334 89
= 5920 771
imp 5889 6154
imp 42337 89
imp 42338 89
imp 42336 42339
imp 42340 89
imp 42341 89
all 42342
imp 42343 89
imp 42344 89
all 42345
imp 42346 89
imp 42347 89
all 42348
imp 42349 89
imp 42350 89
all 42351
imp 42352 89
imp 42335 42353
imp 42354 89
imp 42331 42355
imp 42356 89
= 5719 1197
imp 42358 89
all 42359
imp 42360 89
imp 42361 206
+ 1347 127
= 42363 771
= 592 5452
imp 42365 89
all 42366
imp 42367 89
+ 5457 142
= 17 42369
imp 42370 89
all 42371
imp 42372 89
imp 42373 89
imp 42368 42374
imp 42375 89
imp 42376 89
imp 5449 42377
imp 42378 89
imp 42379 89
imp 770 42380
imp 42381 89
imp 42382 89
all 42383
imp 42384 89
imp 42385 89
all 42386
imp 42387 89
imp 42388 905
imp 42389 89
imp 42390 89
imp 5889 42391
imp 42392 89
imp 42393 89
imp 42364 42394
imp 42395 89
imp 42396 89
all 42397
imp 42398 89
imp 42399 89
all 42400
imp 42401 89
imp 42402 89
all 42403
imp 42404 89
imp 42405 89
all 42406
imp 42407 89
imp 5516 42408
imp 42409 89
imp 42362 42410
imp 42411 89
= 7031 1197
imp 42413 89
all 42414
imp 42415 89
imp 42416 231
= 1198 837
imp 42418 89
all 42419
imp 42420 89
= 42363 1835
imp 42388 2171
imp 42423 89
imp 42424 89
imp 7076 42425
imp 42426 89
imp 42427 89
imp 42422 42428
imp 42429 89
imp 42430 89
all 42431
imp 42432 89
imp 42433 89
all 42434
imp 42435 89
imp 42436 89
all 42437
imp 42438 89
imp 42439 89
all 42440
imp 42441 89
imp 42421 42442
imp 42443 89
imp 42417 42444
imp 42445 89
imp 42412 42446
imp 42357 42447
imp 42326 42448
all 42449
all 42450
= 1995 720
imp 14006 1332
imp 6151 1770
imp 42454 89
imp 42455 89
imp 14012 42456
imp 42457 89
imp 42458 89
all 42459
imp 42460 89
imp 42461 89
all 42462
imp 42463 89
imp 42464 89
all 42465
imp 42466 89
imp 42467 89
all 42468
imp 42469 89
imp 14011 42470
imp 42471 89
imp 42453 42472
imp 42473 89
= 5987 591
imp 42475 89
all 42476
imp 42477 89
imp 42478 206
= 2061 1257
imp 6151 2100
imp 42481 89
imp 42482 89
imp 42480 42483
imp 42484 89
imp 42485 89
all 42486
imp 42487 89
imp 42488 89
all 42489
imp 42490 89
imp 42491 89
all 42492
imp 42493 89
imp 42494 89
all 42495
imp 42496 89
imp 6730 42497
imp 42498 89
imp 42479 42499
imp 42500 89
= 8617 591
imp 42502 89
all 42503
imp 42504 89
imp 42505 231
= 592 801
imp 42507 89
all 42508
imp 42509 89
= 2061 1258
imp 8792 2174
imp 42512 89
imp 42513 89
imp 42511 42514
imp 42515 89
imp 42516 89
all 42517
imp 42518 89
imp 42519 89
all 42520
imp 42521 89
imp 42522 89
all 42523
imp 42524 89
imp 42525 89
all 42526
imp 42527 89
imp 42510 42528
imp 42529 89
imp 42506 42530
imp 42531 89
imp 42501 42532
imp 42474 42533
imp 42452 42534
all 42535
all 42536
all 42537
spec 2202 142 5350
spec 42538 127 42539
spec 42451 1 42540
spec 42324 17 42541
spec 42320 5 42542
mp 2236 42543 5350
mp 42258 42544 5350
mp 42236 42545 5350
mp 42214 5350 42546
intro 42547
gen 42548
mp 2238 42189 42549
intro 42550
dne 42551
mp 2359 5350 42552
intro 42553
= 1 18
= 13 51
= 695 127
imp 42557 89
all 42558
imp 42559 89
imp 42560 1476
= 1338 542
imp 1398 1543
imp 42563 89
imp 42564 89
imp 828 42565
imp 42566 89
imp 42567 89
imp 42562 42568
imp 42569 89
imp 42570 89
all 42571
imp 42572 89
imp 42573 89
all 42574
imp 42575 89
imp 42576 89
all 42577
imp 42578 89
imp 42579 89
all 42580
imp 42581 89
imp 37140 42582
imp 42583 89
imp 42561 42584
imp 42585 89
imp 42560 1332
imp 828 1407
imp 42588 89
imp 42589 89
imp 42562 42590
imp 42591 89
imp 42592 89
all 42593
imp 42594 89
imp 42595 89
all 42596
imp 42597 89
imp 42598 89
all 42599
imp 42600 89
imp 42601 89
all 42602
imp 42603 89
imp 37140 42604
imp 42605 89
imp 42587 42606
imp 42607 89
imp 25269 1588
imp 1374 41900
imp 42610 89
imp 42611 89
imp 25275 42612
imp 42613 89
imp 42614 89
all 42615
imp 42616 89
imp 42617 89
all 42618
imp 42619 89
imp 42620 89
all 42621
imp 42622 89
imp 42623 89
all 42624
imp 42625 89
imp 25274 42626
imp 42627 89
imp 42609 42628
imp 42629 89
imp 25296 2763
imp 42630 42631
= 799 394
imp 42633 89
all 42634
imp 42635 89
imp 42636 1332
= 1802 720
imp 2030 41952
imp 42639 89
imp 42640 89
imp 42638 42641
imp 42642 89
imp 42643 89
all 42644
imp 42645 89
imp 42646 89
all 42647
imp 42648 89
imp 42649 89
all 42650
imp 42651 89
imp 42652 89
all 42653
imp 42654 89
imp 39367 42655
imp 42656 89
imp 42637 42657
imp 42658 89
imp 42636 206
imp 2030 1865
imp 42661 89
imp 42662 89
imp 42638 42663
imp 42664 89
imp 42665 89
all 42666
imp 42667 89
imp 42668 89
all 42669
imp 42670 89
imp 42671 89
all 42672
imp 42673 89
imp 42674 89
all 42675
imp 42676 89
imp 39367 42677
imp 42678 89
imp 42660 42679
imp 42680 89
imp 42681 119
imp 42659 42682
all 42683
= 1569 127
imp 42685 89
all 42686
imp 42687 89
imp 42688 1332
= 128 542
imp 42690 89
all 42691
imp 42692 89
= 1338 800
imp 1743 1407
imp 42695 89
imp 42696 89
imp 42694 42697
imp 42698 89
imp 42699 89
all 42700
imp 42701 89
imp 42702 89
all 42703
imp 42704 89
imp 42705 89
all 42706
imp 42707 89
imp 42708 89
all 42709
imp 42710 89
imp 42693 42711
imp 42712 89
imp 42689 42713
imp 42714 89
imp 42688 206
imp 1743 1432
imp 42717 89
imp 42718 89
imp 42694 42719
imp 42720 89
imp 42721 89
all 42722
imp 42723 89
imp 42724 89
all 42725
imp 42726 89
imp 42727 89
all 42728
imp 42729 89
imp 42730 89
all 42731
imp 42732 89
imp 42693 42733
imp 42734 89
imp 42716 42735
imp 42736 89
imp 42737 119
imp 42715 42738
all 42739
all 42740
spec 1458 17 5350
spec 42741 17 42742
spec 42684 5 42743
spec 42632 51 42744
imp 2715 1588
= 1718 142
imp 1513 41900
imp 42748 89
imp 42749 89
imp 42747 42750
imp 42751 89
imp 42752 89
all 42753
imp 42754 89
imp 42755 89
all 42756
imp 42757 89
imp 42758 89
all 42759
imp 42760 89
imp 42761 89
all 42762
imp 42763 89
imp 665 42764
imp 42765 89
imp 42746 42766
imp 42767 89
subst 42768 127 17 5350 5350
mp 42608 42745 42769
spec 2229 17 5350
mp 42586 42770 42771
subst 2592 5 51 42772 16401
= 246 51
imp 2121 206
imp 2055 42775
imp 25376 206
imp 25349 42777
all 42778
spec 933 127 5350
spec 42779 183 42780
spec 42776 1 42781
subst 6950 127 17 5350 27841
spec 107 183 5350
subst 37238 17 127 42783 42784
mp 2234 42782 42785
mp 2300 42786 5350
subst 2969 1 0 42787 24371
add0 51
law 42789
subst 42774 0 1 42788 42790
subst 42556 51 5 42773 42791
refl 8
law 42793
subst 42555 8 51 42792 42794
imp 37238 1476
= 2061 142
imp 2097 1543
imp 42798 89
imp 42799 89
imp 1513 42800
imp 42801 89
imp 42802 89
imp 42797 42803
imp 42804 89
imp 42805 89
all 42806
imp 42807 89
imp 42808 89
all 42809
imp 42810 89
imp 42811 89
all 42812
imp 42813 89
imp 42814 89
all 42815
imp 42816 89
imp 38050 42817
imp 42818 89
imp 42796 42819
imp 42820 89
= 313 208
refl 183
law 42823
subst 42822 17 127 42783 42824
spec 2229 183 5350
subst 42821 183 313 42825 42826
subst 4167 51 8 42795 42827
mp 2359 5350 42828
intro 42829
mp 42170 42554 42830
intro 42831
dne 42832
mp 2359 5350 42833
intro 42834
= 13 0
imp 2000 206
imp 2030 3105
imp 42838 89
imp 42839 89
imp 2006 42840
imp 42841 89
imp 42842 89
all 42843
imp 42844 89
imp 42845 89
all 42846
imp 42847 89
imp 42848 89
all 42849
imp 42850 89
imp 42851 89
all 42852
imp 42853 89
imp 2005 42854
imp 42855 89
imp 42837 42856
imp 42857 89
imp 42858 206
imp 2000 42859
spec 42779 17 42780
spec 42860 5 42861
mp 1331 42862 5350
mp 1428 42863 5350
subst 2592 5 0 42864 16401
imp 665 34182
imp 2000 42866
spec 34201 17 34202
spec 42867 183 42868
mp 1331 42869 5350
mp 33908 42870 36159
mp 2234 42782 42871
mp 2300 42872 5350
subst 2969 1 0 42873 24371
subst 4117 0 1 42874 24795
subst 42836 0 5 42865 42875
subst 42555 8 0 42876 42794
= 2123 5
imp 42878 89
all 42879
imp 42880 89
imp 42881 1910
= 8 593
imp 42883 89
all 42884
imp 42885 89
= 1912 837
imp 2164 1970
imp 42888 89
imp 42889 89
imp 42887 42890
imp 42891 89
imp 42892 89
all 42893
imp 42894 89
imp 42895 89
all 42896
imp 42897 89
imp 42898 89
all 42899
imp 42900 89
imp 42901 89
all 42902
imp 42903 89
imp 42886 42904
imp 42905 89
imp 42882 42906
imp 42907 89
imp 42881 42908
spec 1993 313 5350
spec 42909 183 42910
= 2123 6
imp 42912 89
all 42913
imp 42914 89
imp 34182 42915
spec 190 313 5350
spec 42916 17 42917
mp 1331 42918 5350
mp 2305 42911 42919
subst 4167 0 8 42877 42920
mp 2359 5350 42921
intro 42922
mp 42168 42835 42923
intro 42924
dne 42925
intro 42926
intro 42927
gen 42928
gen 42929
gen 42930
gen 42931
mp 2365 42167 42932
intro 42933
spec 1067 1 5350
= 184 17
imp 42936 89
all 42937
imp 42938 89
imp 42939 1476
= 752 394
imp 864 1543
imp 42942 89
imp 42943 89
imp 1937 42944
imp 42945 89
imp 42946 89
imp 42941 42947
imp 42948 89
imp 42949 89
all 42950
imp 42951 89
imp 42952 89
all 42953
imp 42954 89
imp 42955 89
all 42956
imp 42957 89
imp 42958 89
all 42959
imp 42960 89
imp 33740 42961
imp 42962 89
imp 42940 42963
imp 42964 89
* 52 51
= 42966 1
= 33801 5
= 35373 17
= 1538 5
imp 42970 42586
imp 1092 42971
imp 1191 42972
imp 1191 42973
imp 42969 42974
= 37624 127
imp 25269 1476
imp 1767 1543
imp 42978 89
imp 42979 89
imp 1374 42980
imp 42981 89
imp 42982 89
imp 25275 42983
imp 42984 89
imp 42985 89
all 42986
imp 42987 89
imp 42988 89
all 42989
imp 42990 89
imp 42991 89
all 42992
imp 42993 89
imp 42994 89
all 42995
imp 42996 89
imp 25274 42997
imp 42998 89
imp 42977 42999
imp 43000 89
imp 1539 43001
imp 1092 43002
imp 3067 43003
imp 35339 43004
imp 42976 43005
all 43006
+ 142 0
= 43008 142
imp 42636 1476
imp 1862 1543
imp 43011 89
imp 43012 89
imp 2030 43013
imp 43014 89
imp 43015 89
imp 42638 43016
imp 43017 89
imp 43018 89
all 43019
imp 43020 89
imp 43021 89
all 43022
imp 43023 89
imp 43024 89
all 43025
imp 43026 89
imp 43027 89
all 43028
imp 43029 89
imp 39367 43030
imp 43031 89
imp 43010 43032
imp 43033 89
imp 1539 43034
imp 1092 43035
imp 1961 43036
imp 1513 43037
imp 43009 43038
all 43039
all 43040
= 1569 542
imp 43042 89
all 43043
imp 43044 89
imp 43045 1476
= 1210 800
imp 1285 1543
imp 43048 89
imp 43049 89
imp 1743 43050
imp 43051 89
imp 43052 89
imp 43047 43053
imp 43054 89
imp 43055 89
all 43056
imp 43057 89
imp 43058 89
all 43059
imp 43060 89
imp 43061 89
all 43062
imp 43063 89
imp 43064 89
all 43065
imp 43066 89
imp 39371 43067
imp 43068 89
imp 43046 43069
imp 43070 89
imp 1539 43071
imp 899 43072
imp 864 43073
imp 1937 43074
imp 42941 43075
all 43076
all 43077
all 43078
imp 27666 1203
imp 5945 1291
imp 43081 89
imp 43082 89
imp 1248 43083
imp 43084 89
imp 43085 89
imp 27672 43086
imp 43087 89
imp 43088 89
all 43089
imp 43090 89
imp 43091 89
all 43092
imp 43093 89
imp 43094 89
all 43095
imp 43096 89
imp 43097 89
all 43098
imp 43099 89
imp 27671 43100
imp 43101 89
imp 43080 43102
imp 43103 89
imp 901 43104
imp 899 43105
imp 1398 43106
imp 828 43107
imp 42562 43108
all 43109
all 43110
all 43111
all 43112
imp 5849 1203
imp 5889 1294
imp 43115 89
imp 43116 89
imp 5855 43117
imp 43118 89
imp 43119 89
all 43120
imp 43121 89
imp 43122 89
all 43123
imp 43124 89
imp 43125 89
all 43126
imp 43127 89
imp 43128 89
all 43129
imp 43130 89
imp 5854 43131
imp 43132 89
imp 43114 43133
imp 43134 89
imp 901 43135
imp 899 43136
imp 864 43137
imp 1374 43138
imp 41710 43139
all 43140
all 43141
all 43142
all 43143
all 43144
spec 1470 5 5350
spec 43145 5 43146
spec 43113 51 43147
spec 43079 0 43148
spec 43041 1 43149
spec 43007 1 43150
spec 42975 51 43151
mp 42968 43152 35642
mp 1023 43153 5350
mp 1023 43154 5350
mp 968 43155 5350
* 24201 51
= 43157 1
= 43157 52
refl 42966
law 43160
subst 43159 52 1 35816 43161
subst 43158 52 1 35816 43162
mp 42967 43156 43163
mp 42965 5350 43164
intro 43165
gen 43166
mp 1066 42935 43167
intro 43168
dne 43169
gen 43170
mp 2230 42934 43171
intro 43172
imp 40615 41832
imp 40646 41844
imp 43175 89
imp 43176 89
imp 3662 43177
imp 43178 89
imp 43179 89
imp 40622 43180
imp 43181 89
imp 43182 89
all 43183
imp 43184 89
imp 43185 89
all 43186
imp 43187 89
imp 43188 89
all 43189
imp 43190 89
imp 43191 89
all 43192
imp 43193 89
imp 40620 43194
imp 43195 89
imp 43174 43196
imp 43197 89
= 2439 0
imp 40701 43199
* 59 14269
= 43201 17
imp 43202 89
imp 899 43203
imp 43204 89
imp 43205 89
imp 40732 43206
imp 43207 89
imp 43208 89
imp 5477 43209
imp 43210 89
imp 43211 89
imp 40708 43212
imp 43213 89
imp 43214 89
all 43215
imp 43216 89
imp 43217 89
all 43218
imp 43219 89
imp 43220 89
all 43221
imp 43222 89
imp 43223 89
all 43224
imp 43225 89
imp 40706 43226
imp 43227 89
imp 43200 43228
imp 43229 89
imp 42416 22795
* 59 14305
= 43232 17
imp 43233 89
imp 899 43234
imp 43235 89
imp 43236 89
imp 42388 43237
imp 43238 89
imp 43239 89
imp 7076 43240
imp 43241 89
imp 43242 89
imp 42422 43243
imp 43244 89
imp 43245 89
all 43246
imp 43247 89
imp 43248 89
all 43249
imp 43250 89
imp 43251 89
all 43252
imp 43253 89
imp 43254 89
all 43255
imp 43256 89
imp 42421 43257
imp 43258 89
imp 43231 43259
imp 43260 89
* 593 1
* 873 43262
* 43263 1912
* 1197 17
= 43264 43265
* 837 127
s 43267
+ 43268 1
= 43269 8284
imp 43270 89
all 43271
imp 43272 89
+ 8289 43267
= 17 43274
imp 43275 89
all 43276
imp 43277 89
imp 43278 89
imp 43273 43279
imp 43280 89
imp 43281 89
imp 8282 43282
imp 43283 89
imp 43284 89
imp 770 43285
imp 43286 89
imp 43287 89
all 43288
imp 43289 89
imp 43290 89
all 43291
imp 43292 89
* 801 142
s 43294
+ 43295 1
= 43296 2251
imp 43297 89
all 43298
imp 43299 89
+ 2256 43294
= 17 43301
imp 43302 89
all 43303
imp 43304 89
imp 43305 89
imp 43300 43306
imp 43307 89
imp 43308 89
imp 2248 43309
imp 43310 89
imp 43311 89
imp 770 43312
imp 43313 89
imp 43314 89
all 43315
imp 43316 89
imp 43317 89
all 43318
imp 43319 89
* 1347 394
s 43321
+ 43322 1
= 43323 2072
imp 43324 89
all 43325
imp 43326 89
+ 2077 43321
= 17 43328
imp 43329 89
all 43330
imp 43331 89
imp 43332 89
imp 43327 43333
imp 43334 89
imp 43335 89
imp 2069 43336
imp 43337 89
imp 43338 89
imp 770 43339
imp 43340 89
imp 43341 89
all 43342
imp 43343 89
imp 43344 89
all 43345
imp 43346 89
+ 872 593
= 43348 1197
+ 1197 872
= 43350 837
* 1835 542
s 43352
+ 43353 1
= 43354 2139
imp 43355 89
all 43356
imp 43357 89
+ 2144 43352
= 17 43359
imp 43360 89
all 43361
imp 43362 89
imp 43363 89
imp 43358 43364
imp 43365 89
imp 43366 89
imp 2136 43367
imp 43368 89
imp 43369 89
imp 770 43370
imp 43371 89
imp 43372 89
all 43373
imp 43374 89
imp 43375 89
all 43376
imp 43377 89
= 695 2251
imp 43379 89
all 43380
imp 43381 89
+ 2256 127
= 17 43383
imp 43384 89
all 43385
imp 43386 89
imp 43387 89
imp 43382 43388
imp 43389 89
imp 43390 89
imp 2248 43391
imp 43392 89
imp 43393 89
imp 770 43394
imp 43395 89
imp 43396 89
all 43397
imp 43398 89
imp 43399 89
all 43400
imp 43401 89
* 43265 1
* 43403 2165
= 43404 43267
= 8617 837
imp 43406 89
all 43407
imp 43408 89
= 2165 0
imp 43409 43410
= 5719 801
imp 43412 89
all 43413
imp 43414 89
= 18253 1258
* 59 25597
= 43417 17
imp 43418 89
imp 899 43419
imp 43420 89
imp 43421 89
imp 18278 43422
imp 43423 89
imp 43424 89
imp 8792 43425
imp 43426 89
imp 43427 89
imp 43416 43428
imp 43429 89
imp 43430 89
all 43431
imp 43432 89
imp 43433 89
all 43434
imp 43435 89
imp 43436 89
all 43437
imp 43438 89
imp 43439 89
all 43440
imp 43441 89
imp 43415 43442
imp 43443 89
imp 43411 43444
imp 43445 89
imp 43405 43446
imp 43402 43447
imp 43347 43448
imp 43378 43449
imp 43351 43450
+ 837 1197
= 43452 801
* 1258 549
s 43454
+ 43455 1
= 43456 3637
imp 43457 89
all 43458
imp 43459 89
+ 3642 43454
= 17 43461
imp 43462 89
all 43463
imp 43464 89
imp 43465 89
imp 43460 43466
imp 43467 89
imp 43468 89
imp 3634 43469
imp 43470 89
imp 43471 89
imp 770 43472
imp 43473 89
imp 43474 89
all 43475
imp 43476 89
imp 43477 89
all 43478
imp 43479 89
= 695 2072
imp 43481 89
all 43482
imp 43483 89
+ 2077 127
= 17 43485
imp 43486 89
all 43487
imp 43488 89
imp 43489 89
imp 43484 43490
imp 43491 89
imp 43492 89
imp 2069 43493
imp 43494 89
imp 43495 89
imp 770 43496
imp 43497 89
imp 43498 89
all 43499
imp 43500 89
imp 43501 89
all 43502
imp 43503 89
= 41839 43294
= 9109 801
imp 43506 89
all 43507
imp 43508 89
= 14233 0
imp 43509 43510
= 5987 1347
imp 43512 89
all 43513
imp 43514 89
= 19968 1221
+ 829 800
* 59 43517
= 43518 17
imp 43519 89
imp 899 43520
imp 43521 89
imp 43522 89
imp 19993 43523
imp 43524 89
imp 43525 89
imp 9273 43526
imp 43527 89
imp 43528 89
imp 43516 43529
imp 43530 89
imp 43531 89
all 43532
imp 43533 89
imp 43534 89
all 43535
imp 43536 89
imp 43537 89
all 43538
imp 43539 89
imp 43540 89
all 43541
imp 43542 89
imp 43515 43543
imp 43544 89
imp 43511 43545
imp 43546 89
imp 43505 43547
imp 43504 43548
imp 40646 43549
imp 43480 43550
imp 43453 43551
all 43552
+ 801 837
= 43554 1347
= 695 2139
imp 43556 89
all 43557
imp 43558 89
+ 2144 127
= 17 43560
imp 43561 89
all 43562
imp 43563 89
imp 43564 89
imp 43559 43565
imp 43566 89
imp 43567 89
imp 2136 43568
imp 43569 89
imp 43570 89
imp 770 43571
imp 43572 89
imp 43573 89
all 43574
imp 43575 89
imp 43576 89
all 43577
imp 43578 89
= 9579 1347
imp 43580 89
all 43581
imp 43582 89
= 14269 0
imp 43583 43584
= 4920 1835
imp 43586 89
all 43587
imp 43588 89
= 17404 3481
+ 771 829
* 59 43591
= 43592 17
imp 43593 89
imp 899 43594
imp 43595 89
imp 43596 89
imp 17429 43597
imp 43598 89
imp 43599 89
imp 9745 43600
imp 43601 89
imp 43602 89
imp 43590 43603
imp 43604 89
imp 43605 89
all 43606
imp 43607 89
imp 43608 89
all 43609
imp 43610 89
imp 43611 89
all 43612
imp 43613 89
imp 43614 89
all 43615
imp 43616 89
imp 43589 43617
imp 43618 89
imp 43585 43619
imp 43620 89
imp 43202 43621
imp 43579 43622
imp 40732 43623
imp 5477 43624
imp 43555 43625
all 43626
all 43627
= 14305 0
imp 27898 43629
+ 1257 771
* 59 43631
= 43632 17
imp 43633 89
imp 899 43634
imp 43635 89
imp 43636 89
imp 17590 43637
imp 43638 89
imp 43639 89
imp 10246 43640
imp 43641 89
imp 43642 89
imp 27904 43643
imp 43644 89
imp 43645 89
all 43646
imp 43647 89
imp 43648 89
all 43649
imp 43650 89
imp 43651 89
all 43652
imp 43653 89
imp 43654 89
all 43655
imp 43656 89
imp 27903 43657
imp 43658 89
imp 43630 43659
imp 43660 89
imp 43233 43661
imp 899 43662
imp 42388 43663
imp 7076 43664
imp 42422 43665
all 43666
all 43667
all 43668
imp 27932 1203
imp 17723 1291
imp 43671 89
imp 43672 89
imp 16689 43673
imp 43674 89
imp 43675 89
imp 27938 43676
imp 43677 89
imp 43678 89
all 43679
imp 43680 89
imp 43681 89
all 43682
imp 43683 89
imp 43684 89
all 43685
imp 43686 89
imp 43687 89
all 43688
imp 43689 89
imp 27937 43690
imp 43691 89
imp 43670 43692
imp 43693 89
imp 901 43694
imp 899 43695
imp 18278 43696
imp 8792 43697
imp 43416 43698
all 43699
all 43700
all 43701
all 43702
= 752 1221
= 16736 542
imp 43705 89
all 43706
imp 43707 89
imp 43708 1203
= 1205 3481
imp 43710 89
all 43711
imp 43712 89
= 1210 3913
imp 16781 1294
imp 43715 89
imp 43716 89
imp 43714 43717
imp 43718 89
imp 43719 89
all 43720
imp 43721 89
imp 43722 89
all 43723
imp 43724 89
imp 43725 89
all 43726
imp 43727 89
imp 43728 89
all 43729
imp 43730 89
imp 43713 43731
imp 43732 89
imp 43709 43733
imp 43734 89
imp 901 43735
imp 899 43736
imp 864 43737
imp 9273 43738
imp 43704 43739
all 43740
all 43741
all 43742
all 43743
all 43744
spec 1470 1197 5350
spec 43745 872 43746
spec 43703 1912 43747
spec 43669 593 43748
spec 43628 43265 43749
spec 43553 873 43750
spec 43451 43262 43751
= 43350 1
+ 872 394
s 43754
+ 1197 542
s 43756
= 43757 208
refl 43755
law 43759
subst 43758 43754 549 5350 43760
+ 51 39229
+ 51 43762
= 1 43757
= 43757 1
+ 43762 51
+ 542 549
+ 51 43767
+ 43768 51
= 43769 1
+ 39229 51
+ 51 43771
+ 43767 51
+ 51 43773
= 43774 246
= 43773 1
+ 394 15722
spec 15649 542 15655
+ 394 15753
+ 542 19590
= 43780 1205
refl 43779
law 43782
subst 43781 15753 15722 27106 43783
+ 43767 1
+ 542 5915
= 43785 43786
spec 15676 542 15677
spec 43787 51 43788
subst 43776 43779 43777 43784 43789
subst 43776 43777 43762 43778 43790
refl 43772
law 43792
subst 43775 43771 43762 43791 43793
+ 43768 1
+ 51 43785
= 43795 43796
+ 51 8
= 33758 43798
all 43799
spec 23 51 5350
spec 43800 39229 43801
spec 43797 51 43802
subst 43770 43772 43763 43794 43803
s 43762
= 1 43769
+ 43762 0
s 43807
+ 43768 0
s 43809
= 43810 208
add0 43762
law 43812
refl 43808
law 43814
subst 43811 43807 43762 43813 43815
addS 43762 0
law 43817
subst 43770 43808 43805 43816 43818
refl 43766
law 43820
subst 43806 43766 43805 43819 43821
= 43756 1
+ 15722 394
+ 19563 542
= 43825 1
+ 51 14233
+ 51 14269
= 43828 246
spec 27104 394 27105
refl 43827
law 43831
subst 43829 14233 39229 43830 43832
+ 19563 1
= 43834 27008
spec 43800 542 43801
spec 43835 394 43836
subst 43826 43827 43762 43833 43837
= 43756 15704
refl 43754
law 43840
subst 43839 872 15722 27121 43841
subst 43823 43824 43762 43838 43842
subst 43758 43754 43762 43843 43760
subst 43765 43805 43766 43822 43844
subst 43765 43766 43763 43804 43845
subst 43764 43755 43763 43846 43760
+ 15722 15720
+ 19563 15722
= 43849 1
+ 542 15720
+ 51 43851
+ 549 15722
+ 51 43853
= 43854 246
= 43853 1
spec 27009 394 27015
subst 43856 43827 43762 43833 43857
refl 43852
law 43859
subst 43855 43851 43762 43858 43860
spec 43835 15720 43836
subst 43850 43852 43763 43861 43862
+ 15722 593
+ 19563 872
= 43865 43834
refl 43864
law 43867
subst 43866 593 15720 15772 43868
= 43350 15776
refl 43348
law 43871
subst 43870 872 15722 27121 43872
subst 43753 43864 43848 43869 43873
subst 43753 43848 43763 43863 43874
subst 43753 43763 43755 43847 43875
subst 43753 43755 1197 43761 43876
mp 43349 43752 43877
* 1835 127
s 43879
+ 43880 1
= 43881 2139
imp 43882 89
all 43883
imp 43884 89
+ 2144 43879
= 17 43886
imp 43887 89
all 43888
imp 43889 89
imp 43890 89
imp 43885 43891
imp 43892 89
imp 43893 89
imp 2136 43894
imp 43895 89
imp 43896 89
imp 770 43897
imp 43898 89
imp 43899 89
all 43900
imp 43901 89
imp 43902 89
all 43903
imp 43904 89
imp 34490 43905
spec 1063 549 5350
spec 43906 17 43907
mp 1374 43908 5350
mp 43347 43878 43909
* 1347 127
s 43911
+ 43912 1
= 43913 2072
imp 43914 89
all 43915
imp 43916 89
+ 2077 43911
= 17 43918
imp 43919 89
all 43920
imp 43921 89
imp 43922 89
imp 43917 43923
imp 43924 89
imp 43925 89
imp 2069 43926
imp 43927 89
imp 43928 89
imp 770 43929
imp 43930 89
imp 43931 89
all 43932
imp 43933 89
imp 43934 89
all 43935
imp 43936 89
imp 34357 43937
spec 1063 542 5350
spec 43938 5 43939
mp 1398 43940 5350
mp 43320 43910 43941
* 801 127
s 43943
+ 43944 1
= 43945 2251
imp 43946 89
all 43947
imp 43948 89
+ 2256 43943
= 17 43950
imp 43951 89
all 43952
imp 43953 89
imp 43954 89
imp 43949 43955
imp 43956 89
imp 43957 89
imp 2248 43958
imp 43959 89
imp 43960 89
imp 770 43961
imp 43962 89
imp 43963 89
all 43964
imp 43965 89
imp 43966 89
all 43967
imp 43968 89
imp 34671 43969
spec 1063 394 5350
spec 43970 1 43971
mp 34258 43972 5350
mp 43293 43942 43973
* 43265 873
* 43975 2165
= 43976 1
* 5 43262
* 43978 142
* 872 43979
* 873 1
* 43981 127
* 593 43982
+ 43980 43983
* 17 873
* 43985 394
* 1197 43986
* 43265 5
* 43988 142
* 872 43989
+ 43987 43990
= 43991 1
* 872 17
+ 43993 36113
* 1197 127
* 872 127
+ 43995 43996
* 208 127
= 43997 43998
= 1 43756
subst 44000 43754 549 5350 43841
subst 21247 549 43754 44001 12561
= 43997 1
+ 2883 18315
+ 17 44004
+ 17 44005
* 43755 17
* 43757 127
= 1 44008
= 44008 1
* 43763 17
+ 51 43768
* 44012 127
= 44013 1
* 43762 17
+ 27492 44015
* 51 127
* 43768 127
+ 44017 44018
= 44019 1
+ 17 44015
+ 127 44018
= 44022 128
= 44018 1
* 39229 17
+ 27492 44025
* 43767 127
+ 44017 44027
= 44028 1
+ 17 44025
+ 127 44027
= 44031 128
= 44027 1
+ 8356 25562
+ 34433 38776
= 44035 1
+ 2883 25562
+ 18325 38776
+ 18325 1
= 44038 44039
refl 44037
law 44041
subst 44040 25562 18315 38805 44042
+ 1 38776
= 44035 44044
refl 44034
law 44046
subst 44045 8356 2883 39935 44047
subst 44036 44037 44004 44043 44048
* 43767 1
+ 2471 4170
= 44050 44051
* 15673 1
+ 4170 59
= 44053 44054
all 44055
spec 80 394 5350
spec 44056 542 44057
spec 44052 17 44058
subst 44033 44034 44004 44049 44059
refl 44030
law 44061
subst 44032 44025 44004 44060 44062
+ 1 44027
= 44028 44064
spec 56 17 5350
refl 44026
law 44067
subst 44065 27492 17 44066 44068
subst 44029 44030 44005 44063 44069
* 43768 1
+ 55 44050
= 44071 44072
spec 35725 39229 35726
spec 44073 17 44074
subst 44024 44026 44005 44070 44075
refl 44021
law 44077
subst 44023 44015 44005 44076 44078
+ 1 44018
= 44019 44080
refl 44016
law 44082
subst 44081 27492 17 44066 44083
subst 44020 44021 44006 44079 44084
* 44012 1
+ 55 44071
= 44086 44087
spec 35725 43762 35726
spec 44088 17 44089
subst 44014 44016 44006 44085 44090
= 44008 33147
refl 44007
law 44093
subst 44092 43755 43763 43846 44094
subst 44010 44011 44006 44091 44095
subst 44009 44007 44006 44096 44094
+ 17 18315
+ 17 2883
+ 44098 44099
+ 127 38852
+ 127 18325
+ 44101 44102
= 44103 1
+ 18315 44099
+ 17 44105
+ 38852 44102
+ 127 44107
= 44108 128
= 44107 1
+ 18315 2883
+ 17 44111
+ 38852 18325
+ 127 44113
= 44114 128
+ 38852 1
+ 1 38852
= 44116 44117
spec 15 18315 5350
spec 44118 2883 44119
refl 44112
law 44121
subst 44115 44111 44004 44120 44122
+ 38852 128
+ 127 44116
= 44124 44125
+ 41397 8
+ 5 41404
= 44127 44128
all 44129
spec 34 18315 5350
spec 44130 17 44131
spec 44126 2883 44132
subst 44110 44112 44005 44123 44133
refl 44106
law 44135
subst 44109 44105 44005 44134 44136
+ 44101 1
= 44138 44125
spec 35760 18315 35761
spec 44139 44099 44140
subst 44104 44106 44006 44137 44141
+ 44098 36113
+ 44101 43996
= 44144 44138
= 43996 1
* 15720 17
* 15722 127
= 44148 1
+ 27492 8356
+ 44017 34433
= 44151 1
+ 17 8356
+ 127 34433
= 44154 128
refl 44153
law 44156
subst 44155 8356 2883 39935 44157
+ 1 34433
= 44151 44159
refl 44150
law 44161
subst 44160 27492 17 44066 44162
subst 44152 44153 44099 44158 44163
* 15722 1
+ 55 2471
= 44165 44166
spec 35725 394 35726
spec 44167 17 44168
subst 44149 44150 44099 44164 44169
= 43996 33147
refl 36113
law 44172
subst 44171 593 15720 15772 44173
subst 44146 44147 44099 44170 44174
refl 44143
law 44176
subst 44145 36113 44099 44175 44177
+ 1 43996
= 43997 44179
= 43995 1
* 15722 17
* 19563 127
= 44183 1
+ 27492 25562
+ 44017 38776
= 44186 1
+ 17 25562
+ 127 38776
= 44189 128
refl 44188
law 44191
subst 44190 25562 18315 38805 44192
= 44186 44044
refl 44185
law 44195
subst 44194 27492 17 44066 44196
subst 44187 44188 44098 44193 44197
* 19563 1
+ 55 4170
= 44199 44200
spec 35725 542 35726
spec 44201 17 44202
subst 44184 44185 44098 44198 44203
= 43995 33147
refl 43993
law 44206
subst 44205 872 15722 27121 44207
subst 44181 44182 44098 44204 44208
refl 43994
law 44210
subst 44180 43993 44098 44209 44211
subst 44003 44143 44100 44178 44212
subst 44003 44100 44006 44142 44213
subst 44003 44006 44007 44097 44214
subst 43999 43754 549 44002 44215
* 1197 1
+ 44217 43990
= 44218 43997
= 1 43986
+ 542 593
= 44221 549
imp 42330 1203
imp 5889 43083
imp 44224 89
imp 44225 89
imp 42336 44226
imp 44227 89
imp 44228 89
all 44229
imp 44230 89
imp 44231 89
all 44232
imp 44233 89
imp 44234 89
all 44235
imp 44236 89
imp 44237 89
all 44238
imp 44239 89
imp 42335 44240
imp 44241 89
imp 44223 44242
imp 44243 89
= 5987 720
imp 44245 89
all 44246
imp 44247 89
imp 44248 8635
= 6181 800
imp 44250 89
all 44251
imp 44252 89
= 6186 1257
imp 6211 8723
imp 44255 89
imp 44256 89
imp 6151 44257
imp 44258 89
imp 44259 89
imp 44254 44260
imp 44261 89
imp 44262 89
all 44263
imp 44264 89
imp 44265 89
all 44266
imp 44267 89
imp 44268 89
all 44269
imp 44270 89
imp 44271 89
all 44272
imp 44273 89
imp 44253 44274
imp 44275 89
imp 44249 44276
imp 44277 89
+ 549 872
= 44279 720
= 1569 1837
imp 44281 89
all 44282
imp 44283 89
+ 1842 542
= 17 44285
imp 44286 89
all 44287
imp 44288 89
imp 44289 89
imp 44284 44290
imp 44291 89
imp 44292 89
imp 1834 44293
imp 44294 89
imp 44295 89
imp 770 44296
imp 44297 89
imp 44298 89
all 44299
imp 44300 89
imp 44301 89
all 44302
imp 44303 89
* 70 394
= 44305 127
imp 43402 44306
imp 1374 44307
imp 44304 44308
imp 44280 44309
imp 44278 44310
= 4920 800
imp 44312 89
all 44313
imp 44314 89
imp 44315 13605
= 6379 829
imp 44317 89
all 44318
imp 44319 89
= 6384 1220
imp 6409 16952
imp 44322 89
imp 44323 89
imp 5039 44324
imp 44325 89
imp 44326 89
imp 44321 44327
imp 44328 89
imp 44329 89
all 44330
imp 44331 89
imp 44332 89
all 44333
imp 44334 89
imp 44335 89
all 44336
imp 44337 89
imp 44338 89
all 44339
imp 44340 89
imp 44320 44341
imp 44342 89
imp 44316 44343
imp 44344 89
+ 720 1197
= 44346 800
= 1198 1260
imp 44348 89
all 44349
imp 44350 89
+ 1265 549
= 17 44352
imp 44353 89
all 44354
imp 44355 89
imp 44356 89
imp 44351 44357
imp 44358 89
imp 44359 89
imp 1256 44360
imp 44361 89
imp 44362 89
imp 770 44363
imp 44364 89
imp 44365 89
all 44366
imp 44367 89
imp 44368 89
all 44369
imp 44370 89
= 1679 142
imp 43504 44372
imp 1862 44373
imp 44371 44374
imp 44347 44375
imp 44345 44376
all 44377
imp 25394 16553
imp 9802 16560
imp 44380 89
imp 44381 89
imp 3940 44382
imp 44383 89
imp 44384 89
imp 25400 44385
imp 44386 89
imp 44387 89
all 44388
imp 44389 89
imp 44390 89
all 44391
imp 44392 89
imp 44393 89
all 44394
imp 44395 89
imp 44396 89
all 44397
imp 44398 89
imp 25399 44399
imp 44400 89
imp 44379 44401
imp 44402 89
+ 800 837
= 44404 829
imp 43579 5621
imp 1285 44406
imp 1248 44407
imp 44405 44408
imp 44403 44409
all 44410
all 44411
imp 27867 14698
imp 16904 14745
imp 44414 89
imp 44415 89
imp 3409 44416
imp 44417 89
imp 44418 89
imp 27873 44419
imp 44420 89
imp 44421 89
all 44422
imp 44423 89
imp 44424 89
all 44425
imp 44426 89
imp 44427 89
all 44428
imp 44429 89
imp 44430 89
all 44431
imp 44432 89
imp 27872 44433
imp 44434 89
imp 44413 44435
imp 44436 89
imp 899 1287
imp 5945 44438
imp 5889 44439
imp 42336 44440
imp 44437 44441
all 44442
all 44443
all 44444
imp 27966 1203
imp 7854 32082
imp 44447 89
imp 44448 89
imp 27972 44449
imp 44450 89
imp 44451 89
all 44452
imp 44453 89
imp 44454 89
all 44455
imp 44456 89
imp 44457 89
all 44458
imp 44459 89
imp 44460 89
all 44461
imp 44462 89
imp 27971 44463
imp 44464 89
imp 44446 44465
imp 44466 89
imp 6151 34836
imp 44254 44468
imp 44467 44469
all 44470
all 44471
all 44472
all 44473
= 8055 542
imp 44475 89
all 44476
imp 44477 89
imp 44478 1203
= 1205 1249
imp 44480 89
all 44481
imp 44482 89
= 1210 3801
imp 8100 1294
imp 44485 89
imp 44486 89
imp 44484 44487
imp 44488 89
imp 44489 89
all 44490
imp 44491 89
imp 44492 89
all 44493
imp 44494 89
imp 44495 89
all 44496
imp 44497 89
imp 44498 89
all 44499
imp 44500 89
imp 44483 44501
imp 44502 89
imp 44479 44503
imp 44504 89
imp 5039 1317
imp 14045 44506
imp 44505 44507
all 44508
all 44509
all 44510
all 44511
all 44512
spec 1326 549 5350
spec 44513 542 44514
spec 44474 142 44515
spec 44445 593 44516
spec 44412 17 44517
spec 44378 5 44518
spec 44311 43262 44519
mp 44244 44520 5350
= 44279 1
subst 44000 43754 43762 43843 43841
= 44279 5915
refl 44221
law 44525
subst 44524 593 15720 15772 44526
subst 44522 43851 43762 43858 44527
subst 44522 43762 43754 44523 44528
subst 44522 43754 549 5350 44529
mp 44222 44521 44530
mp 1374 44531 5350
mp 1398 44532 5350
mp 43293 44533 43973
refl 43979
law 44535
subst 44220 43979 17 44534 44536
* 872 1
+ 43995 44538
= 44539 43997
= 1 43989
= 43754 549
imp 42361 2800
imp 42388 5625
imp 44544 89
imp 44545 89
imp 5889 44546
imp 44547 89
imp 44548 89
imp 42364 44549
imp 44550 89
imp 44551 89
all 44552
imp 44553 89
imp 44554 89
all 44555
imp 44556 89
imp 44557 89
all 44558
imp 44559 89
imp 44560 89
all 44561
imp 44562 89
imp 5516 44563
imp 44564 89
imp 44543 44565
imp 44566 89
= 5987 837
imp 44568 89
all 44569
imp 44570 89
imp 44571 1203
= 18253 1257
imp 18278 1291
imp 44574 89
imp 44575 89
imp 6151 44576
imp 44577 89
imp 44578 89
imp 44573 44579
imp 44580 89
imp 44581 89
all 44582
imp 44583 89
imp 44584 89
all 44585
imp 44586 89
imp 44587 89
all 44588
imp 44589 89
imp 44590 89
all 44591
imp 44592 89
imp 5723 44593
imp 44594 89
imp 44572 44595
imp 44596 89
= 43756 720
* 43403 142
= 44599 127
imp 34671 44600
imp 43347 44601
imp 44304 44602
imp 44598 44603
imp 44597 44604
= 4920 801
imp 44606 89
all 44607
imp 44608 89
imp 44609 8635
= 19968 1220
imp 19993 8723
imp 44612 89
imp 44613 89
imp 5039 44614
imp 44615 89
imp 44616 89
imp 44611 44617
imp 44618 89
imp 44619 89
all 44620
imp 44621 89
imp 44622 89
all 44623
imp 44624 89
imp 44625 89
all 44626
imp 44627 89
imp 44628 89
all 44629
imp 44630 89
imp 5991 44631
imp 44632 89
imp 44610 44633
imp 44634 89
+ 837 549
= 44636 800
imp 40646 34731
imp 44371 44638
imp 44637 44639
imp 44635 44640
all 44641
= 3895 1347
imp 44643 89
all 44644
imp 44645 89
imp 44646 13605
= 17404 1249
imp 3940 17432
imp 44649 89
imp 44650 89
imp 44648 44651
imp 44652 89
imp 44653 89
all 44654
imp 44655 89
imp 44656 89
all 44657
imp 44658 89
imp 44659 89
all 44660
imp 44661 89
imp 44662 89
all 44663
imp 44664 89
imp 6254 44665
imp 44666 89
imp 44647 44667
imp 44668 89
+ 801 720
= 44670 829
imp 40732 34764
imp 1248 44672
imp 44671 44673
imp 44669 44674
all 44675
all 44676
imp 25468 16553
imp 3409 27907
imp 44679 89
imp 44680 89
imp 25470 44681
imp 44682 89
imp 44683 89
all 44684
imp 44685 89
imp 44686 89
all 44687
imp 44688 89
imp 44689 89
all 44690
imp 44691 89
imp 44692 89
all 44693
imp 44694 89
imp 6456 44695
imp 44696 89
imp 44678 44697
imp 44698 89
imp 42388 34801
imp 5889 44700
imp 42364 44701
imp 44699 44702
all 44703
all 44704
all 44705
imp 28000 1203
imp 7854 43673
imp 44708 89
imp 44709 89
imp 28006 44710
imp 44711 89
imp 44712 89
all 44713
imp 44714 89
imp 44715 89
all 44716
imp 44717 89
imp 44718 89
all 44719
imp 44720 89
imp 44721 89
all 44722
imp 44723 89
imp 28005 44724
imp 44725 89
imp 44707 44726
imp 44727 89
imp 18278 1316
imp 6151 44729
imp 44573 44730
imp 44728 44731
all 44732
all 44733
all 44734
all 44735
spec 44513 872 44514
spec 44736 127 44737
spec 44706 394 44738
spec 44677 17 44739
spec 44642 873 44740
spec 44605 1 44741
mp 44567 44742 5350
mp 44542 44743 5350
mp 1374 44744 5350
mp 43320 44745 43941
mp 34258 44746 5350
refl 43982
law 44748
subst 44541 43982 17 44747 44749
subst 44540 17 43982 44750 44211
subst 44219 17 43979 44537 44751
subst 43992 43994 43265 44216 44752
* 5 36605
* 1 44754
* 127 36746
* 5 44756
* 1 44757
* 1 39987
* 1 18334
* 5 36686
* 1 44761
* 142 36746
* 5 44763
* 1 44764
* 5 36614
* 1 44766
+ 44765 44767
+ 44762 44768
+ 44760 44769
+ 44759 44770
+ 44758 44771
+ 44755 44772
+ 34522 44773
= 1 43991
+ 44758 44759
+ 44755 44776
+ 34522 44777
+ 44770 44778
* 17 36746
* 5 44780
* 542 549
* 394 44782
* 17 44783
* 5 44784
* 17 36709
* 5 44786
+ 44785 44787
+ 44781 44788
+ 40030 44789
* 5 2888
* 17 36614
* 5 44792
* 142 44782
* 17 44794
* 5 44795
* 17 18342
* 5 44797
+ 44796 44798
+ 44793 44799
+ 44791 44800
+ 44790 44801
= 44802 1
+ 44759 44769
+ 44758 44804
+ 44755 44805
+ 34522 44806
+ 44760 44807
+ 44798 44789
+ 44796 44809
+ 44793 44810
+ 44791 44811
+ 40030 44812
= 44813 1
+ 44760 44806
+ 34522 44815
+ 40030 44811
+ 44791 44817
+ 44791 1
= 44818 44819
= 44817 1
+ 44760 44805
+ 44755 44822
+ 40030 44810
+ 44793 44824
+ 44793 1
= 44825 44826
= 44824 1
+ 44760 44804
+ 44758 44829
+ 40030 44809
+ 44796 44831
+ 44796 1
= 44832 44833
+ 44798 1
+ 40030 44835
+ 40030 1
+ 44798 44837
= 44836 44838
+ 40044 8
+ 5 40046
= 44840 44841
all 44842
spec 34 44760 5350
spec 44843 44759 44844
spec 44839 44769 44845
refl 44830
law 44847
subst 44834 44829 44771 44846 44848
+ 40030 44833
+ 44796 44837
= 44850 44851
spec 44843 44758 44844
spec 44852 44804 44853
subst 44828 44830 44772 44849 44854
refl 44823
law 44856
subst 44827 44822 44772 44855 44857
+ 40030 44826
+ 44793 44837
= 44859 44860
spec 44843 44755 44844
spec 44861 44805 44862
subst 44821 44823 44773 44858 44863
refl 44816
law 44865
subst 44820 44815 44773 44864 44866
+ 40030 44819
+ 44791 44837
= 44868 44869
spec 44843 34522 44844
spec 44870 44806 44871
subst 44814 44816 44774 44867 44872
+ 44769 44778
+ 44760 44874
+ 44789 44801
+ 40030 44876
= 44877 44837
= 44876 1
+ 44759 44768
+ 44758 44880
+ 44755 44881
+ 34522 44882
+ 44762 44883
+ 44798 44788
+ 44796 44885
+ 44793 44886
+ 44791 44887
+ 44781 44888
= 44889 1
+ 44762 44882
+ 34522 44891
+ 44781 44887
+ 44791 44893
= 44894 44819
= 44893 1
+ 44762 44881
+ 44755 44897
+ 44781 44886
+ 44793 44899
= 44900 44826
= 44899 1
+ 44762 44880
+ 44758 44903
+ 44781 44885
+ 44796 44905
= 44906 44833
+ 44781 44835
+ 44781 1
+ 44798 44909
= 44908 44910
* 127 44782
* 17 44912
+ 44913 8
+ 44913 1
+ 5 44915
= 44914 44916
all 44917
spec 34 44762 5350
spec 44918 44759 44919
spec 44911 44768 44920
refl 44904
law 44922
subst 44907 44903 44804 44921 44923
+ 44781 44833
+ 44796 44909
= 44925 44926
spec 44918 44758 44919
spec 44927 44880 44928
subst 44902 44904 44805 44924 44929
refl 44898
law 44931
subst 44901 44897 44805 44930 44932
+ 44781 44826
+ 44793 44909
= 44934 44935
spec 44918 44755 44919
spec 44936 44881 44937
subst 44896 44898 44806 44933 44938
refl 44892
law 44940
subst 44895 44891 44806 44939 44941
+ 44781 44819
+ 44791 44909
= 44943 44944
spec 44918 34522 44919
spec 44945 44882 44946
subst 44890 44892 44807 44942 44947
+ 44768 44778
+ 44762 44949
+ 44788 44801
+ 44781 44951
= 44952 44909
= 44951 1
+ 44759 44767
+ 44758 44955
+ 44755 44956
+ 34522 44957
+ 44765 44958
+ 44798 44787
+ 44796 44960
+ 44793 44961
+ 44791 44962
+ 44785 44963
= 44964 1
+ 44765 44957
+ 34522 44966
+ 44785 44962
+ 44791 44968
= 44969 44819
= 44968 1
+ 44765 44956
+ 44755 44972
+ 44785 44961
+ 44793 44974
= 44975 44826
= 44974 1
+ 44765 44955
+ 44758 44978
+ 44785 44960
+ 44796 44980
= 44981 44833
+ 44785 44835
+ 44785 1
+ 44798 44984
= 44983 44985
* 549 720
* 542 44987
* 127 44988
* 17 44989
+ 44990 8
+ 44990 1
+ 5 44992
= 44991 44993
all 44994
spec 34 44765 5350
spec 44995 44759 44996
spec 44986 44767 44997
refl 44979
law 44999
subst 44982 44978 44880 44998 45000
+ 44785 44833
+ 44796 44984
= 45002 45003
spec 44995 44758 44996
spec 45004 44955 45005
subst 44977 44979 44881 45001 45006
refl 44973
law 45008
subst 44976 44972 44881 45007 45009
+ 44785 44826
+ 44793 44984
= 45011 45012
spec 44995 44755 44996
spec 45013 44956 45014
subst 44971 44973 44882 45010 45015
refl 44967
law 45017
subst 44970 44966 44882 45016 45018
+ 44785 44819
+ 44791 44984
= 45020 45021
spec 44995 34522 44996
spec 45022 44957 45023
subst 44965 44967 44883 45019 45024
+ 44767 44778
+ 44765 45026
+ 44787 44801
+ 44785 45028
= 45029 44984
= 45028 1
+ 44767 44777
+ 34522 45032
+ 44787 44800
+ 44791 45034
= 45035 44819
= 45034 1
+ 44767 44776
+ 44755 45038
+ 44787 44799
+ 44793 45040
= 45041 44826
= 45040 1
+ 44767 44759
+ 44758 45044
+ 44787 44798
+ 44796 45046
= 45047 44833
+ 44787 1
+ 1 44787
= 45049 45050
spec 15 44767 5350
spec 45051 44759 45052
refl 45045
law 45054
subst 45048 45044 44955 45053 45055
+ 44787 44833
+ 44796 45049
= 45057 45058
* 542 720
* 127 45060
* 17 45061
+ 45062 8
+ 45062 1
+ 5 45064
= 45063 45065
all 45066
spec 34 44767 5350
spec 45067 44758 45068
spec 45059 44759 45069
subst 45043 45045 44956 45056 45070
refl 45039
law 45072
subst 45042 45038 44956 45071 45073
+ 44787 44826
+ 44793 45049
= 45075 45076
spec 45067 44755 45068
spec 45077 44776 45078
subst 45037 45039 44957 45074 45079
refl 45033
law 45081
subst 45036 45032 44957 45080 45082
+ 44787 44819
+ 44791 45049
= 45084 45085
spec 45067 34522 45068
spec 45086 44777 45087
subst 45031 45033 44958 45083 45088
refl 45027
law 45090
subst 45030 45026 44958 45089 45091
+ 44788 1
+ 44785 45049
= 45093 45094
+ 44990 5
+ 45096 1
= 45097 44991
all 45098
spec 23 44765 5350
spec 45099 44767 45100
spec 45095 44778 45101
subst 44954 45027 44959 45092 45102
subst 44954 44959 44883 45025 45103
refl 44950
law 45105
subst 44953 44949 44883 45104 45106
+ 44789 1
+ 44781 45093
= 45108 45109
+ 44913 5
+ 45111 1
= 45112 44914
all 45113
spec 23 44762 5350
spec 45114 44768 45115
spec 45110 44778 45116
subst 44879 44950 44884 45107 45117
subst 44879 44884 44807 44948 45118
refl 44875
law 45120
subst 44878 44874 44807 45119 45121
+ 44790 1
+ 40030 45108
= 45123 45124
+ 40044 5
+ 45126 1
= 45127 44840
all 45128
spec 23 44760 5350
spec 45129 44769 45130
spec 45125 44778 45131
subst 44803 44875 44808 45122 45132
subst 44803 44808 44774 44873 45133
+ 44770 43983
+ 44790 43990
= 45136 45123
= 43990 1
+ 34522 44759
* 15720 45139
+ 44791 44798
* 15722 45141
= 45142 1
+ 44755 44758
+ 45139 45144
+ 44793 44796
+ 45141 45146
= 45147 1
+ 44759 45144
+ 34522 45149
+ 44798 45146
+ 44791 45151
= 45152 44819
= 45151 1
+ 44759 44758
+ 44755 45155
+ 44798 44796
+ 44793 45157
= 45158 44826
+ 1 44798
= 44835 45160
spec 15 44759 5350
spec 45161 44758 45162
refl 45156
law 45164
subst 45159 45155 44776 45163 45165
+ 44798 44826
+ 44793 44835
= 45167 45168
* 127 18373
* 17 45170
+ 45171 8
+ 45171 1
+ 5 45173
= 45172 45174
all 45175
spec 34 44759 5350
spec 45176 44755 45177
spec 45169 44758 45178
subst 45154 45156 44777 45166 45179
refl 45150
law 45181
subst 45153 45149 44777 45180 45182
+ 45141 1
+ 44791 44835
= 45184 45185
* 17 36605
+ 45187 5
+ 45188 1
+ 45187 8
= 45189 45190
all 45191
spec 23 34522 5350
spec 45192 44759 45193
spec 45186 45144 45194
subst 45148 45150 44778 45183 45195
* 51 45139
* 394 45139
+ 45197 45198
* 51 45141
* 542 45141
+ 45200 45201
= 45202 1
+ 45139 45198
+ 45141 45201
= 45205 45184
= 45201 1
* 394 34522
* 394 44759
+ 45208 45209
* 542 44791
* 542 44798
+ 45211 45212
= 45213 1
+ 44755 45209
+ 44793 45212
= 45216 44826
= 45212 1
* 394 39987
* 1 45219
* 542 44797
* 5 45221
= 45222 59
= 45221 1
* 394 18325
* 5 45225
* 542 18342
* 17 45227
= 45228 70
= 45227 1
* 36605 542
* 36614 1
* 142 2471
= 45232 45233
spec 36933 394 36934
spec 45234 542 45235
* 14202 542
* 14238 549
= 45238 16178
spec 39933 127 39934
refl 45237
law 45241
subst 45239 14202 36605 45240 45242
= 1 45238
* 14238 1
* 542 2656
= 45245 45246
spec 39953 127 39954
spec 45247 542 45248
subst 45244 45237 45225 45249 45242
subst 45230 45237 45231 45243 45250
subst 45230 45231 44756 45236 45251
refl 45226
law 45253
subst 45229 45225 44756 45252 45254
* 19873 18325
spec 40060 18325 40061
* 2371 18325
* 25562 18342
* 1 18342
= 45259 45260
refl 45258
law 45262
subst 45261 2371 19873 40083 45263
= 1 45259
spec 40111 18325 40112
subst 45265 45258 45219 45266 45263
subst 45224 45258 45256 45264 45267
subst 45224 45256 45226 45257 45268
subst 45224 45226 44757 45255 45269
refl 45220
law 45271
subst 45223 45219 44757 45270 45272
* 19892 39987
spec 39942 39987 39943
* 2373 39987
* 2469 44797
* 1 44797
= 45277 45278
refl 45276
law 45280
subst 45279 2373 19892 39948 45281
= 1 45277
spec 37109 39987 39955
subst 45283 45276 45209 45284 45281
subst 45218 45276 45274 45282 45285
subst 45218 45274 45220 45275 45286
subst 45218 45220 44758 45273 45287
refl 45215
law 45289
subst 45217 45209 44758 45288 45290
+ 1 45212
= 45213 45292
= 45211 1
* 394 33133
* 1 45295
* 542 2888
* 5 45297
= 45298 59
= 45297 1
* 5 14202
* 17 14238
= 45302 70
refl 45301
law 45304
subst 45303 14202 36605 45240 45305
* 19873 127
spec 40060 127 40061
* 2371 127
* 25562 142
= 45310 18335
refl 45309
law 45312
subst 45311 2371 19873 40083 45313
= 1 45310
spec 40111 127 40112
subst 45315 45309 45295 45316 45313
subst 45300 45309 45307 45314 45317
subst 45300 45307 45301 45308 45318
subst 45300 45301 44754 45306 45319
refl 45296
law 45321
subst 45299 45295 44754 45320 45322
* 19892 33133
spec 39942 33133 39943
* 2373 33133
* 2469 2888
* 1 2888
= 45327 45328
refl 45326
law 45330
subst 45329 2373 19892 39948 45331
= 1 45327
spec 37109 33133 39955
subst 45333 45326 45208 45334 45331
subst 45294 45326 45324 45332 45335
subst 45294 45324 45296 45325 45336
subst 45294 45296 44755 45323 45337
refl 45210
law 45339
subst 45293 45208 44755 45338 45340
subst 45214 45215 45144 45291 45341
* 542 44819
+ 45211 2471
= 45343 45344
spec 39460 34522 39461
spec 45345 44759 45346
subst 45207 45210 45144 45342 45347
refl 45204
law 45349
subst 45206 45198 45144 45348 45350
+ 1 45201
= 45202 45352
= 45200 1
* 51 34522
* 51 44759
+ 45355 45356
* 51 44791
* 51 44798
+ 45358 45359
= 45360 1
+ 34522 45356
+ 44791 45359
= 45363 44819
spec 56 44759 5350
refl 45362
law 45366
subst 45364 45356 44759 45365 45367
+ 1 45359
= 45360 45369
spec 56 34522 5350
refl 45357
law 45372
subst 45370 45355 34522 45371 45373
subst 45361 45362 45139 45368 45374
* 51 44819
+ 45358 55
= 45376 45377
* 51 8
= 45379 27491
all 45380
spec 74 51 5350
spec 45381 34522 45382
spec 45378 44759 45383
subst 45354 45357 45139 45375 45384
refl 45199
law 45386
subst 45353 45197 45139 45385 45387
subst 45203 45204 45145 45351 45388
spec 44167 45139 44168
subst 45143 45199 45145 45389 45390
subst 45143 45145 44778 45196 45391
* 15720 43982
* 15722 43989
= 45394 44165
= 43989 1
* 1 14194
+ 64 45397
* 45398 127
* 5 38922
+ 33128 45400
* 45401 142
= 45402 1
* 45397 127
+ 34548 45404
* 33128 142
* 45400 142
+ 45406 45407
= 45408 1
+ 34522 45404
+ 44791 45407
= 45411 44819
= 45407 1
* 1 39983
* 38922 142
* 5 45415
= 45416 59
= 45415 1
* 17 13355
= 45419 70
spec 38803 127 38804
refl 39931
law 45422
subst 45420 34433 18325 45421 45423
spec 38975 127 38976
subst 45418 39931 39987 45424 45425
refl 45414
law 45427
subst 45417 39983 39987 45426 45428
* 45400 1
* 5 38973
= 45430 45431
spec 85 14194 34537
spec 45432 127 45433
subst 45413 45414 44759 45429 45434
refl 45410
law 45436
subst 45412 45404 44759 45435 45437
+ 1 45407
= 45408 45439
refl 45405
law 45441
subst 45440 34548 34522 34553 45442
subst 45409 45410 45139 45438 45443
* 45401 1
+ 34549 45430
= 45445 45446
+ 2893 5
* 45448 1
+ 37033 59
= 45449 45450
all 45451
spec 80 64 5350
spec 45452 45397 45453
spec 45447 127 45454
subst 45403 45405 45139 45444 45455
= 43989 18335
= 43988 1
+ 5 14194
* 45459 1
+ 17 38922
* 45461 5
= 45462 1
+ 59 39940
* 38922 5
+ 69 45465
= 45466 1
+ 64 39940
+ 33128 45465
+ 33128 1
= 45469 45470
= 45465 1
* 5 38809
* 17 38811
= 45474 1
* 64 542
spec 34551 542 34552
* 69 549
= 45478 16178
refl 1679
law 45480
subst 45479 59 64 34557 45481
= 1 45478
spec 36918 1 36919
spec 84 542 45484
subst 45483 1679 45473 45485 45481
subst 45475 1679 45476 45482 45486
subst 45475 45476 45397 45477 45487
* 17 4168
= 45489 70
refl 39941
law 45491
subst 45490 2471 38809 38820 45492
spec 38975 1 38976
subst 45472 39941 45473 45493 45494
subst 45472 45473 45397 45488 45495
refl 45468
law 45497
subst 45471 39940 45397 45496 45498
+ 1 45465
= 45466 45500
refl 45464
law 45502
subst 45501 59 64 34557 45503
subst 45467 45468 45398 45499 45504
* 45461 1
+ 70 38973
= 45506 45507
* 150 1
+ 268 59
= 45509 45510
all 45511
spec 80 5 5350
spec 45512 14194 45513
spec 45508 1 45514
subst 45463 45464 45398 45505 45515
= 43988 64
= 43265 1
* 15722 5
* 19563 17
= 45520 1
+ 756 2469
+ 27492 38943
= 45523 1
+ 5 2469
+ 17 38943
= 45526 25
refl 45525
law 45528
subst 45527 2469 14194 38946 45529
= 45523 39433
refl 45522
law 45532
subst 45531 756 5 27857 45533
subst 45524 45525 45459 45530 45534
spec 44201 5 44202
subst 45521 45522 45459 45535 45536
= 43265 27660
refl 873
law 45539
subst 45538 872 15722 27121 45540
subst 45518 45519 45459 45537 45541
refl 43981
law 45543
subst 45517 873 45459 45542 45544
subst 45458 45460 45398 45516 45545
subst 45457 43981 45398 45546 44749
subst 45396 45399 45139 45456 45547
refl 45393
law 45549
subst 45395 43982 45139 45548 45550
* 1 43989
= 43990 45552
refl 43983
law 45554
subst 45553 593 15720 15772 45555
subst 45138 45393 45140 45551 45556
subst 45138 45140 44778 45392 45557
refl 45135
law 45559
subst 45137 43983 44778 45558 45560
+ 1 43990
= 43991 45562
= 43987 1
+ 44760 44762
* 15722 45565
+ 40030 44781
* 19563 45567
= 45568 1
+ 45565 44768
+ 45567 1
+ 40030 44909
= 45571 45572
spec 45129 44762 45130
spec 45573 44768 45574
* 51 45565
* 542 45565
+ 45576 45577
* 51 45567
* 549 45567
+ 45579 45580
= 45581 1
+ 45565 45577
+ 45567 45580
= 45584 45571
= 45580 1
+ 44767 44765
spec 45051 44765 45052
* 542 44760
* 542 44762
+ 45589 45590
* 549 40030
* 549 44781
+ 45592 45593
= 45594 1
+ 44767 45590
+ 44787 45593
= 45597 45049
= 45593 1
* 542 44761
* 1 45600
* 549 44780
* 5 45602
= 45603 59
= 45602 1
* 542 36686
* 5 45606
* 549 36746
* 17 45608
= 45609 70
= 45608 1
* 142 4192
* 394 3699
= 45613 2373
spec 38803 394 38804
refl 45612
law 45616
subst 45614 4192 36746 45615 45617
* 36614 394
* 36709 1
* 394 4170
= 45620 45621
spec 37110 542 37111
spec 45622 394 45623
* 14238 394
* 1582 542
= 45626 38809
spec 38803 142 38804
refl 45625
law 45629
subst 45627 14238 36614 45628 45630
= 1 45626
* 1582 1
* 549 2373
= 45633 45634
spec 38831 142 38832
spec 45635 394 45636
subst 45632 45625 45606 45637 45630
subst 45611 45625 45619 45631 45638
subst 45611 45619 45612 45624 45639
subst 45611 45612 44763 45618 45640
refl 45607
law 45642
subst 45610 45606 44763 45641 45643
* 14194 36686
spec 38975 36686 38976
* 2469 36686
* 38943 36746
* 1 36746
= 45648 45649
refl 45647
law 45651
subst 45650 2469 14194 38946 45652
= 1 45648
spec 38987 36686 38988
subst 45654 45647 45600 45655 45652
subst 45605 45647 45645 45653 45656
subst 45605 45645 45607 45646 45657
subst 45605 45607 44764 45644 45658
refl 45601
law 45660
subst 45604 45600 44764 45659 45661
* 38809 44761
spec 38814 44761 38815
* 2471 44761
* 4168 44780
* 1 44780
= 45666 45667
refl 45665
law 45669
subst 45668 2471 38809 38820 45670
= 1 45666
spec 38827 44761 38833
subst 45672 45665 45590 45673 45670
subst 45599 45665 45663 45671 45674
subst 45599 45663 45601 45664 45675
subst 45599 45601 44765 45662 45676
refl 45596
law 45678
subst 45598 45590 44765 45677 45679
+ 1 45593
= 45594 45681
= 45592 1
* 542 18334
* 1 45684
* 549 2883
* 5 45686
= 45687 59
= 45686 1
* 5 14238
* 17 1582
= 45691 70
refl 45690
law 45693
subst 45692 14238 36614 45628 45694
* 14194 142
spec 38975 142 38976
* 2469 142
* 38943 394
= 45699 19892
refl 45698
law 45701
subst 45700 2469 14194 38946 45702
= 1 45699
spec 38987 142 38988
subst 45704 45698 45684 45705 45702
subst 45689 45698 45696 45703 45706
subst 45689 45696 45690 45697 45707
subst 45689 45690 44766 45695 45708
refl 45685
law 45710
subst 45688 45684 44766 45709 45711
* 38809 18334
spec 38814 18334 38815
* 2471 18334
* 4168 2883
= 45716 39911
refl 45715
law 45718
subst 45717 2471 38809 38820 45719
= 1 45716
spec 38827 18334 38833
subst 45721 45715 45589 45722 45719
subst 45683 45715 45713 45720 45723
subst 45683 45713 45685 45714 45724
subst 45683 45685 44767 45712 45725
refl 45591
law 45727
subst 45682 45589 44767 45726 45728
subst 45595 45596 45587 45680 45729
* 549 44837
+ 45592 4170
= 45731 45732
all 41214
spec 74 542 5350
spec 45734 44760 45735
spec 45733 44762 45736
subst 45586 45591 45587 45730 45737
subst 45586 45587 44768 45588 45738
refl 45583
law 45740
subst 45585 45577 44768 45739 45741
+ 1 45580
= 45581 45743
= 45579 1
* 51 44760
* 51 44762
+ 45746 45747
* 51 40030
* 51 44781
+ 45749 45750
= 45751 1
+ 44760 45747
+ 40030 45750
= 45754 44837
spec 56 44762 5350
refl 45753
law 45757
subst 45755 45747 44762 45756 45758
+ 1 45750
= 45751 45760
spec 56 44760 5350
refl 45748
law 45763
subst 45761 45746 44760 45762 45764
subst 45752 45753 45565 45759 45765
* 51 44837
+ 45749 55
= 45767 45768
spec 45381 44760 45382
spec 45769 44762 45770
subst 45745 45748 45565 45766 45771
refl 45578
law 45773
subst 45744 45576 45565 45772 45774
subst 45582 45583 45570 45742 45775
spec 44201 45565 44202
subst 45569 45578 45570 45776 45777
subst 45569 45570 44770 45575 45778
* 15722 43979
* 19563 43986
= 45781 44199
= 43986 1
* 1 19873
+ 64 45784
* 45785 142
+ 33128 38911
* 45787 394
= 45788 1
* 64 142
* 45784 142
+ 45790 45791
* 33128 394
* 38911 394
+ 45793 45794
= 45795 1
+ 44760 45791
+ 40030 45794
= 45798 44837
= 45794 1
* 19873 142
* 1 45801
* 18315 394
* 5 45803
= 45804 59
= 45803 1
* 5 3704
* 17 4192
= 45808 70
spec 39933 142 39934
refl 45807
law 45811
subst 45809 3704 36686 45810 45812
spec 40060 142 40061
subst 45806 45807 44761 45813 45814
refl 45802
law 45816
subst 45805 45801 44761 45815 45817
* 38911 1
* 5 38851
= 45819 45820
spec 85 19873 34537
spec 45821 142 45822
subst 45800 45802 44762 45818 45823
refl 45797
law 45825
subst 45799 45791 44762 45824 45826
+ 1 45794
= 45795 45828
spec 34551 142 34552
refl 45792
law 45831
subst 45829 45790 44760 45830 45832
subst 45796 45797 45565 45827 45833
* 45787 1
+ 34549 45819
= 45835 45836
spec 45452 45784 45453
spec 45837 142 45838
subst 45789 45792 45565 45834 45839
= 43986 19892
= 43985 1
+ 1 19892
* 5 45843
* 17 45459
= 45845 1
* 5 19892
+ 59 45847
+ 69 38921
= 45849 1
+ 64 45847
+ 33128 38921
= 45852 45470
= 38921 1
* 64 394
spec 34551 394 34552
= 38929 38809
refl 1399
law 45858
subst 45857 59 64 34557 45859
= 1 38929
spec 84 394 45484
subst 45861 1399 45847 45862 45859
subst 45854 1399 45855 45860 45863
subst 45854 45855 45784 45856 45864
refl 45851
law 45866
subst 45853 45847 45784 45865 45867
+ 1 38921
= 45849 45869
refl 45848
law 45871
subst 45870 59 64 34557 45872
subst 45850 45851 45785 45868 45873
* 127 8
+ 163 268
= 45875 45876
all 45877
spec 74 5 5350
spec 45878 1 45879
spec 72 19892 45880
subst 45846 45848 45785 45874 45881
= 43985 70
= 873 1
* 15720 1
= 45519 1
+ 55 2373
= 45522 1
+ 1 2373
= 45525 8
refl 45889
law 45891
subst 45890 2373 19892 39948 45892
= 45522 39429
refl 45887
law 45895
subst 45894 55 1 27851 45896
subst 45888 45889 45843 45893 45897
spec 44167 1 44168
subst 45886 45887 45843 45898 45899
= 873 64
refl 43262
law 45902
subst 45901 593 15720 15772 45903
subst 45884 45885 45843 45900 45904
refl 43978
law 45906
subst 45883 43262 45843 45905 45907
subst 45842 45844 45785 45882 45908
subst 45841 43978 45785 45909 44536
subst 45783 45786 45565 45840 45910
refl 45780
law 45912
subst 45782 43979 45565 45911 45913
* 1 43986
= 43987 45915
refl 43980
law 45917
subst 45916 872 15722 27121 45918
subst 45564 45780 45566 45914 45919
subst 45564 45566 44770 45779 45920
refl 43984
law 45922
subst 45563 43980 44770 45921 45923
subst 43992 45135 44779 45561 45924
subst 43992 44779 44774 45134 45925
subst 44775 43984 44774 45926 45923
* 5 36746
* 1 45928
+ 45929 45397
+ 45784 45930
+ 64 45931
* 45932 33164
* 17 44782
* 5 45934
+ 45935 45400
+ 38911 45936
+ 33128 45937
* 45938 39212
= 45939 1
+ 34522 44760
+ 45941 44806
+ 44791 40030
+ 45943 44811
= 45944 1
+ 45943 1
= 45946 44869
spec 45192 44760 45193
spec 45947 44806 45948
subst 45945 44816 44774 44867 45949
* 64 33164
* 45931 33164
+ 45951 45952
* 33128 39212
* 45937 39212
+ 45954 45955
= 45956 1
+ 45941 45952
+ 45943 45955
= 45959 45946
= 45955 1
+ 44755 44762
+ 45962 44881
+ 44793 44781
+ 45964 44886
= 45965 1
+ 45964 1
= 45967 44935
* 127 36709
* 17 45969
+ 45970 5
+ 45971 1
+ 45970 8
= 45972 45973
all 45974
spec 23 44755 5350
spec 45975 44762 45976
spec 45968 44881 45977
subst 45966 44898 44806 44933 45978
* 45784 33164
* 45930 33164
+ 45980 45981
* 38911 39212
* 45936 39212
+ 45983 45984
= 45985 1
+ 45962 45981
+ 45964 45984
= 45988 45967
= 45984 1
+ 44758 44765
+ 45991 44955
+ 44796 44785
+ 45993 44960
= 45994 1
+ 45993 1
= 45996 45003
* 394 44987
* 127 45998
* 17 45999
+ 46000 5
+ 46001 1
+ 46000 8
= 46002 46003
all 46004
spec 23 44758 5350
spec 46005 44765 46006
spec 45997 44955 46007
subst 45995 44979 44881 45001 46008
* 45929 33164
* 45397 33164
+ 46010 46011
* 45935 39212
* 45400 39212
+ 46013 46014
= 46015 1
+ 45991 46011
+ 45993 46014
= 46018 45996
= 46014 1
* 45397 142
+ 45404 46021
* 45400 394
+ 45407 46023
= 46024 1
+ 44759 46021
+ 44798 46023
= 46027 44835
= 46023 1
* 1 45696
* 38922 394
* 5 46031
= 46032 59
= 46031 1
subst 46034 45690 44766 45695 45697
refl 46030
law 46036
subst 46033 45696 44766 46035 46037
spec 45432 142 45433
subst 46029 46030 44767 46038 46039
refl 46026
law 46041
subst 46028 46021 44767 46040 46042
+ 1 46023
= 46024 46044
refl 46022
law 46046
subst 46045 45404 44759 45435 46047
subst 46025 46026 44955 46043 46048
* 45400 143
+ 45407 45430
= 46050 46051
* 17 14176
* 46053 8
* 46053 5
* 46053 1
+ 46055 46056
= 46054 46057
all 46058
spec 74 45397 5350
spec 46059 127 46060
spec 46052 142 46061
subst 46020 46022 44955 46049 46062
refl 46017
law 46064
subst 46019 46011 44955 46063 46065
+ 1 46014
= 46015 46067
= 46013 1
* 45929 127
* 45929 142
+ 46070 46071
* 45935 142
* 45935 394
+ 46073 46074
= 46075 1
+ 44758 46071
+ 44796 46074
= 46078 44833
= 46074 1
* 45928 142
* 1 46081
* 45934 394
* 5 46083
= 46084 59
= 46083 1
* 36746 142
* 5 46087
* 44782 394
* 17 46089
= 46090 70
= 46089 1
* 394 36614
* 542 36709
= 46094 1
* 36686 542
* 36746 1
* 394 2471
= 46097 46098
spec 37110 394 37111
spec 46099 542 46100
* 3704 542
* 4192 549
= 46103 16178
refl 46102
law 46105
subst 46104 3704 36686 45810 46106
= 1 46103
* 4192 1
* 542 2373
= 46109 46110
spec 39953 142 39954
spec 46111 542 46112
subst 46108 46102 46093 46113 46106
subst 46095 46102 46096 46107 46114
subst 46095 46096 44763 46101 46115
* 394 14238
* 542 1582
= 46118 2471
refl 46117
law 46120
subst 46119 14238 36614 45628 46121
* 44782 1
* 542 4170
= 46123 46124
spec 39953 542 39954
spec 46125 142 46126
subst 46092 46117 46093 46122 46127
subst 46092 46093 44763 46116 46128
refl 46088
law 46130
subst 46091 46087 44763 46129 46131
* 45934 1
* 17 46123
= 46133 46134
spec 36918 36746 36919
spec 46135 142 46136
subst 46086 46088 44764 46132 46137
refl 46082
law 46139
subst 46085 46081 44764 46138 46140
* 45935 1
* 5 46133
= 46142 46143
spec 85 45928 34537
spec 46144 142 46145
subst 46080 46082 44765 46141 46146
refl 46077
law 46148
subst 46079 46071 44765 46147 46149
+ 1 46074
= 46075 46151
= 46073 1
* 45928 127
* 1 46154
* 45934 142
* 5 46156
= 46157 59
= 46156 1
* 36746 127
* 5 46160
* 44782 142
* 17 46162
= 46163 70
= 46162 1
* 394 34433
* 542 13355
= 46167 2471
refl 46166
law 46169
subst 46168 34433 18325 45421 46170
spec 46125 127 46126
subst 46165 46166 45225 46171 46172
subst 46165 45225 44756 45252 46173
refl 46161
law 46175
subst 46164 46160 44756 46174 46176
spec 46135 127 46136
subst 46159 46161 44757 46177 46178
refl 46155
law 46180
subst 46158 46154 44757 46179 46181
spec 46144 127 46145
subst 46153 46155 44758 46182 46183
refl 46072
law 46185
subst 46152 46070 44758 46184 46186
subst 46076 46077 45991 46150 46187
* 45935 143
+ 46073 46142
= 46189 46190
* 127 44987
* 17 46192
* 46193 8
* 46193 5
* 46193 1
+ 46195 46196
= 46194 46197
all 46198
spec 74 45929 5350
spec 46199 127 46200
spec 46191 142 46201
subst 46069 46072 45991 46188 46202
refl 46012
law 46204
subst 46068 46010 45991 46203 46205
subst 46016 46017 45992 46066 46206
* 45936 1
+ 46142 45430
= 46208 46209
+ 46193 5
* 46211 1
+ 46196 59
= 46212 46213
all 46214
spec 80 45929 5350
spec 46215 45397 46216
spec 46210 33164 46217
subst 45990 46012 45992 46207 46218
subst 45990 45992 44881 46009 46219
refl 45987
law 46221
subst 45989 45981 44881 46220 46222
+ 1 45984
= 45985 46224
= 45983 1
* 45784 127
+ 46227 45791
* 38911 142
+ 46229 45794
= 46230 1
+ 44755 45791
+ 44793 45794
= 46233 44826
refl 46232
law 46235
subst 46234 45791 44762 45824 46236
= 46230 45828
= 46229 1
* 1 45307
* 18315 142
* 5 46241
= 46242 59
= 46241 1
subst 46244 45301 44754 45306 45308
refl 46240
law 46246
subst 46243 45307 44754 46245 46247
spec 45821 127 45822
subst 46239 46240 44755 46248 46249
refl 46228
law 46251
subst 46238 46227 44755 46250 46252
subst 46231 46232 45962 46237 46253
* 38911 143
+ 46229 45819
= 46255 46256
* 17 38852
* 46258 8
* 46258 5
* 46258 1
+ 46260 46261
= 46259 46262
all 46263
spec 74 45784 5350
spec 46264 127 46265
spec 46257 142 46266
subst 46226 46228 45962 46254 46267
refl 45982
law 46269
subst 46225 45980 45962 46268 46270
subst 45986 45987 45963 46223 46271
* 45937 1
+ 45819 46208
= 46273 46274
+ 46258 5
* 46276 1
+ 46261 59
= 46277 46278
all 46279
spec 80 45784 5350
spec 46280 45930 46281
spec 46275 33164 46282
subst 45961 45982 45963 46272 46283
subst 45961 45963 44806 45979 46284
refl 45958
law 46286
subst 45960 45952 44806 46285 46287
+ 1 45955
= 45956 46289
= 45954 1
+ 34548 45790
+ 45406 45793
= 46293 1
+ 34522 45790
+ 44791 45793
= 46296 44819
refl 46295
law 46298
subst 46297 45790 44760 45830 46299
+ 1 45793
= 46293 46301
refl 46292
law 46303
subst 46302 34548 34522 34553 46304
subst 46294 46295 45941 46300 46305
* 33128 143
+ 45406 34549
= 46307 46308
* 2893 8
* 2893 5
+ 46311 37033
= 46310 46312
all 46313
spec 74 64 5350
spec 46314 127 46315
spec 46309 142 46316
subst 46291 46292 45941 46306 46317
refl 45953
law 46319
subst 46290 45951 45941 46318 46320
subst 45957 45958 45942 46288 46321
* 45938 1
+ 34549 46273
= 46323 46324
spec 45452 45931 45453
spec 46325 33164 46326
subst 45940 45953 45942 46322 46327
subst 45940 45942 44774 45950 46328
* 45932 1912
* 45938 2165
= 46331 46323
spec 35749 127 35750
refl 46330
law 46334
subst 46332 1912 33164 46333 46335
* 1 2165
= 43976 46337
= 43975 1
* 45459 45843
* 45461 45459
= 46341 1
+ 45785 45930
+ 45787 1
+ 38911 1
+ 33128 46345
= 46344 46346
+ 45448 1
+ 2893 8
= 46348 46349
all 46350
spec 23 64 5350
spec 46351 45784 46352
spec 46347 45930 46353
* 14194 45843
+ 45844 46355
* 38922 45459
+ 45845 46357
= 46358 1
+ 45785 46355
+ 45787 46357
= 46361 46344
= 46357 1
+ 45397 45929
+ 45400 1
+ 1 45400
= 46365 46366
spec 15 45397 5350
spec 46367 45929 46368
* 14194 19892
+ 39940 46370
* 38922 14194
+ 45465 46372
= 46373 1
+ 45397 46370
+ 45400 46372
= 46376 46365
= 46372 1
* 5 45649
* 5 44782
* 17 46380
= 46381 1
* 64 36746
spec 34551 36746 34552
* 59 36746
* 69 44782
* 1 44782
= 46386 46387
refl 46385
law 46389
subst 46388 59 64 34557 46390
= 1 46386
spec 84 36746 45484
subst 46392 46385 46379 46393 46390
subst 46382 46385 46383 46391 46394
subst 46382 46383 45929 46384 46395
* 542 19892
* 5 46397
* 549 14194
* 17 46399
= 46400 70
= 46399 1
* 1 4192
* 5 3699
= 46404 59
refl 46403
law 46406
subst 46405 4192 36746 45615 46407
* 38809 394
spec 38814 394 38815
* 2471 394
* 4168 542
= 46412 38809
refl 46411
law 46414
subst 46413 2471 38809 38820 46415
= 1 46412
spec 38827 394 38833
subst 46417 46411 46397 46418 46415
subst 46402 46411 46409 46416 46419
subst 46402 46409 46403 46410 46420
subst 46402 46403 45649 46408 46421
refl 46398
law 46423
subst 46401 46397 45649 46422 46424
spec 38975 19892 38976
subst 46378 46398 46379 46425 46426
subst 46378 46379 45929 46396 46427
refl 46375
law 46429
subst 46377 46370 45929 46428 46430
+ 1 46372
= 46373 46432
refl 46371
law 46434
subst 46433 39940 45397 45496 46435
subst 46374 46375 46364 46431 46436
* 38922 8
+ 45465 38973
= 46438 46439
* 14176 8
* 14176 5
* 14176 1
+ 46442 46443
= 46441 46444
all 46445
spec 74 14194 5350
spec 46446 1 46447
spec 46440 19892 46448
subst 46363 46371 46364 46437 46449
subst 46363 46364 45930 46369 46450
refl 46360
law 46452
subst 46362 46355 45930 46451 46453
+ 1 46357
= 46358 46455
refl 46356
law 46457
subst 46456 45844 45785 45882 46458
subst 46359 46360 46343 46454 46459
spec 45508 45843 45514
subst 46342 46356 46343 46460 46461
subst 46342 46343 45932 46354 46462
* 45459 43262
* 45461 873
= 46465 45506
refl 46464
law 46467
subst 46466 43262 45843 45905 46468
* 1 873
= 43975 46470
refl 43263
law 46472
subst 46471 873 45459 45542 46473
subst 46339 46464 46340 46469 46474
subst 46339 46340 45932 46463 46475
refl 43264
law 46477
subst 46338 43263 45932 46476 46478
subst 43977 46330 45933 46336 46479
subst 43977 45933 44774 46329 46480
subst 43977 44774 43984 45927 46481
subst 43977 43984 43265 44753 46482
mp 43266 43974 46483
mp 43261 5350 46484
intro 46485
gen 46486
mp 34260 34261 46487
intro 46488
dne 46489
mp 43230 5350 46490
intro 46491
gen 46492
mp 34260 34261 46493
intro 46494
dne 46495
mp 43198 5350 46496
intro 46497
gen 46498
mp 34260 34261 46499
intro 46500
dne 46501
intro 46502
intro 46503
intro 46504
gen 46505
gen 46506
gen 46507
gen 46508
gen 46509
mp 2203 43173 46510
intro 46511
mp 1911 5350 38356
spec 196 5 5350
imp 123 38050
imp 41708 46515
all 46516
spec 140 6 5350
spec 46517 1 46518
spec 33784 5 46519
mp 201 46520 5350
mp 219 46521 5350
mp 42939 46514 46522
intro 46523
dne 46524
intro 46525
mp 1988 46513 46526
intro 46527
intro 46528
gen 46529
gen 46530
mp 1994 46512 46531
intro 46532
= 5705 40227
imp 46534 89
all 46535
imp 46536 89
imp 46537 89
all 46538
imp 46539 89
= 36432 70
imp 5704 206
imp 3987 46542
spec 33102 142 33103
spec 46543 1 46544
= 0 142
imp 46546 89
spec 33879 142 33880
spec 112 142 5350
mp 4349 46548 46549
subst 206 0 142 5350 22818
mp 1203 5350 46551
intro 46552
mp 46547 46550 46553
mp 1795 46545 46554
mp 1886 46555 5350
subst 2969 1 0 46556 24371
refl 38342
law 46558
subst 46541 0 1 46557 46559
= 1 36432
mul0 5
law 46562
subst 46561 38342 0 46563 46559
subst 13609 38342 59 46560 46564
imp 5530 206
imp 5619 905
imp 46567 89
imp 46568 89
imp 5580 46569
imp 46570 89
imp 46571 89
imp 5542 46572
imp 46573 89
imp 46574 89
all 46575
imp 46576 89
imp 46577 89
all 46578
imp 46579 89
imp 46580 89
all 46581
imp 46582 89
imp 46583 89
all 46584
imp 46585 89
imp 5536 46586
imp 46587 89
imp 46566 46588
imp 46589 89
imp 46590 206
imp 5530 46591
= 5730 17
imp 46593 89
all 46594
imp 46595 89
imp 46596 206
= 25 5728
imp 46598 89
all 46599
imp 46600 89
= 752 5746
imp 5784 908
imp 46603 89
imp 46604 89
imp 46602 46605
imp 46606 89
imp 46607 89
all 46608
imp 46609 89
imp 46610 89
all 46611
imp 46612 89
imp 46613 89
all 46614
imp 46615 89
imp 46616 89
all 46617
imp 46618 89
imp 46601 46619
imp 46620 89
imp 46597 46621
imp 46622 89
imp 46623 206
imp 46596 46624
all 46625
+ 4196 394
spec 933 46627 5350
spec 46626 24061 46628
spec 46592 17 46629
= 1569 1583
imp 46631 89
all 46632
imp 46633 89
= 1581 872
imp 46635 89
all 46636
imp 46637 89
= 5524 1197
imp 46639 89
all 46640
imp 46641 89
= 5524 5
imp 46643 89
all 46644
imp 46645 89
imp 17388 46646
imp 46642 46647
= 5730 5
imp 46649 89
all 46650
imp 46651 89
imp 123 46652
imp 46596 46653
all 46654
s 46627
spec 140 46656 5350
spec 46655 593 46657
spec 46648 24061 46658
= 46656 593
= 1580 1
imp 46661 46646
spec 125 46656 5350
spec 46662 593 46663
= 1 872
subst 46665 593 15720 15772 13510
= 1580 208
= 1579 1
+ 0 394
spec 3 394 5350
= 1579 15704
mul0 542
law 46672
refl 46627
law 46674
subst 46671 4196 0 46673 46675
subst 46668 46669 394 46670 46676
refl 46656
law 46678
subst 46667 46627 394 46677 46679
subst 46661 593 15749 15771 46680
subst 46661 15749 15720 15752 46681
subst 46661 15720 593 46666 46682
mp 46660 46664 46683
mp 46638 46659 46684
= 1590 1583
imp 46686 89
all 46687
imp 46688 89
= 1198 5526
imp 46690 89
all 46691
imp 46692 89
imp 24084 17388
imp 46693 46694
= 5719 17
imp 46696 89
all 46697
imp 46698 89
imp 123 13517
imp 46699 46700
all 46701
spec 140 593 5350
spec 46702 24061 46703
spec 46695 24061 46704
= 5915 1583
imp 46706 89
all 46707
imp 46708 89
= 6181 5
imp 46710 89
all 46711
imp 46712 89
imp 46713 17388
imp 5516 46714
spec 46702 542 46703
spec 46715 24061 46716
mp 1573 46717 5350
* 549 51
+ 46719 0
+ 46720 1
= 46721 1583
imp 46722 89
all 46723
imp 46724 89
= 5915 46720
imp 46726 89
all 46727
imp 46728 89
* 720 51
+ 46730 0
= 6181 46731
imp 46732 89
all 46733
imp 46734 89
+ 46731 1
= 46736 5
imp 46737 89
all 46738
imp 46739 89
imp 46740 46713
imp 46735 46741
imp 123 34896
imp 34134 46743
all 46744
* 542 51
+ 46746 0
spec 140 542 5350
spec 46745 46747 46748
spec 46742 24061 46749
= 542 46747
imp 16171 46713
spec 125 542 5350
spec 46752 46747 46753
= 1 46720
= 46720 1
= 46720 15799
spec 53 542 5350
refl 46747
law 46759
subst 46757 46746 542 46758 46760
subst 46756 15758 542 27111 46761
subst 46755 46747 542 46762 46760
mp 46751 46754 46763
mp 46729 46750 46764
= 46736 5526
imp 46766 89
all 46767
imp 46768 89
imp 24084 46740
imp 46769 46770
* 800 51
+ 46772 0
+ 46773 1
= 46774 17
imp 46775 89
all 46776
imp 46777 89
= 46774 5
imp 46779 89
all 46780
imp 46781 89
imp 123 46782
imp 46778 46783
all 46784
spec 140 46747 5350
spec 46785 24061 46786
spec 46771 24061 46787
+ 46719 1
= 46789 1582
imp 46790 89
all 46791
imp 46792 89
+ 46730 1
= 46794 5525
imp 46795 89
all 46796
imp 46797 89
+ 5525 5
= 46736 46799
imp 46800 89
all 46801
imp 46802 89
imp 112 46803
imp 46798 46804
+ 46772 1
= 46806 5731
imp 46807 89
all 46808
imp 46809 89
+ 46772 17
+ 46811 1
+ 5731 5
= 46812 46813
imp 46814 89
all 46815
imp 46816 89
imp 123 46817
imp 46810 46818
all 46819
* 829 51
+ 46821 1
= 46822 127
imp 46823 89
all 46824
imp 46825 89
+ 46821 17
+ 46827 1
= 46828 150
imp 46829 89
all 46830
imp 46831 89
imp 123 46832
imp 46826 46833
all 46834
all 46835
spec 159 46746 5350
spec 46836 14238 46837
spec 46820 0 46838
spec 46805 127 46839
= 46794 1887
imp 46841 89
all 46842
imp 46843 89
imp 259 46844
imp 27727 46845
* 800 17
+ 46847 1
= 46848 4544
imp 46849 89
all 46850
imp 46851 89
imp 123 46852
imp 27786 46853
all 46854
= 9772 127
imp 46856 89
all 46857
imp 46858 89
* 829 17
+ 46860 1
= 46861 163
imp 46862 89
all 46863
imp 46864 89
imp 123 46865
imp 46859 46866
all 46867
all 46868
spec 172 542 5350
spec 46869 542 46870
spec 46855 51 46871
spec 46846 142 46872
spec 107 542 5350
mp 27671 46873 46874
mp 1795 46875 46554
mp 46793 46840 46876
spec 112 127 5350
mp 4318 46877 46878
mp 46725 46788 46879
= 24061 24061
imp 24062 24084
spec 125 24061 5350
spec 46882 24061 46883
mp 46881 46884 24073
mp 46689 46880 46885
mp 46725 46765 46886
mp 46709 46718 46887
mp 46634 46705 46888
mp 46689 46889 46885
mp 46634 46685 46890
mp 1587 46630 46891
mp 1708 46892 5350
subst 24197 0 59 46565 46893
+ 17 4544
= 46895 40227
imp 46896 89
all 46897
imp 46898 89
imp 46899 89
all 46900
imp 46901 89
spec 944 542 5350
spec 46902 17 46903
subst 46540 17 59 46894 46904
mp 1897 5350 46905
intro 46906
spec 28485 1 28540
spec 28484 51 46908
imp 259 1332
imp 1827 13526
imp 46911 89
imp 46912 89
imp 22795 46913
imp 46914 89
imp 46915 89
all 46916
imp 46917 89
imp 46918 89
all 46919
imp 46920 89
imp 46921 89
all 46922
imp 46923 89
imp 46924 89
all 46925
imp 46926 89
imp 2546 46927
imp 46928 89
imp 46910 46929
imp 46930 89
subst 13569 0 0 22818 5350
subst 46931 142 0 5350 46932
mp 28479 46909 46933
mp 28410 46934 28544
subst 2969 1 51 46935 24371
subst 24203 51 1 46936 24374
= 1 24202
spec 53 5 5350
subst 46938 24201 5 46939 24374
subst 2763 24201 59 46937 46940
imp 4516 2800
imp 1248 42264
imp 46943 89
imp 46944 89
imp 4522 46945
imp 46946 89
imp 46947 89
all 46948
imp 46949 89
imp 46950 89
all 46951
imp 46952 89
imp 46953 89
all 46954
imp 46955 89
imp 46956 89
all 46957
imp 46958 89
imp 4521 46959
imp 46960 89
imp 46942 46961
imp 46962 89
imp 4543 24197
imp 46963 46964
imp 5849 206
imp 5889 5683
imp 46967 89
imp 46968 89
imp 5855 46969
imp 46970 89
imp 46971 89
all 46972
imp 46973 89
imp 46974 89
all 46975
imp 46976 89
imp 46977 89
all 46978
imp 46979 89
imp 46980 89
all 46981
imp 46982 89
imp 5854 46983
imp 46984 89
imp 46966 46985
imp 46986 89
imp 46987 119
imp 5913 46988
all 46989
= 5987 127
imp 46991 89
all 46992
imp 46993 89
imp 46994 1332
= 128 800
imp 46996 89
all 46997
imp 46998 89
= 1338 1257
imp 6151 1407
imp 47001 89
imp 47002 89
imp 47000 47003
imp 47004 89
imp 47005 89
all 47006
imp 47007 89
imp 47008 89
all 47009
imp 47010 89
imp 47011 89
all 47012
imp 47013 89
imp 47014 89
all 47015
imp 47016 89
imp 46999 47017
imp 47018 89
imp 46995 47019
imp 47020 89
imp 46994 206
imp 6151 1432
imp 47023 89
imp 47024 89
imp 47000 47025
imp 47026 89
imp 47027 89
all 47028
imp 47029 89
imp 47030 89
all 47031
imp 47032 89
imp 47033 89
all 47034
imp 47035 89
imp 47036 89
all 47037
imp 47038 89
imp 46999 47039
imp 47040 89
imp 47022 47041
imp 47042 89
imp 47043 119
imp 47021 47044
all 47045
all 47046
spec 1458 394 5350
spec 47047 127 47048
spec 46990 17 47049
spec 46965 5 47050
imp 17388 2800
= 8 549
imp 47053 89
all 47054
imp 47055 89
= 1912 829
imp 1248 11054
imp 47058 89
imp 47059 89
imp 47057 47060
imp 47061 89
imp 47062 89
all 47063
imp 47064 89
imp 47065 89
all 47066
imp 47067 89
imp 47068 89
all 47069
imp 47070 89
imp 47071 89
all 47072
imp 47073 89
imp 47056 47074
imp 47075 89
imp 47052 47076
imp 47077 89
= 24064 1
= 24064 33196
subst 47080 4196 0 46673 24068
subst 47079 1478 127 39287 47081
subst 24062 24063 127 47082 24074
subst 24106 46627 394 46677 5350
subst 47078 24061 127 47083 47084
mp 41921 47051 47085
mp 1791 47086 5350
subst 24197 5 59 46941 47087
subst 46540 17 59 47088 46904
mp 1897 5350 47089
intro 47090
mp 11124 46907 47091
intro 47092
dne 47093
intro 47094
intro 47095
intro 47096
intro 47097
intro 47098
gen 47099
gen 47100
gen 47101
gen 47102
gen 47103
gen 47104
gen 47105
mp 1909 46533 47106
intro 47107
imp 953 1476
= 1478 394
imp 1937 1546
imp 47111 89
imp 47112 89
imp 47110 47113
imp 47114 89
imp 47115 89
all 47116
imp 47117 89
imp 47118 89
all 47119
imp 47120 89
imp 47121 89
all 47122
imp 47123 89
imp 47124 89
all 47125
imp 47126 89
imp 33877 47127
imp 47128 89
imp 47109 47129
imp 47130 89
* 55 51
= 47132 1
= 39188 5
+ 0 17
= 47135 17
= 47132 5
imp 21740 1476
= 1478 542
imp 828 1546
imp 47140 89
imp 47141 89
imp 47139 47142
imp 47143 89
imp 47144 89
all 47145
imp 47146 89
imp 47147 89
all 47148
imp 47149 89
imp 47150 89
all 47151
imp 47152 89
imp 47153 89
all 47154
imp 47155 89
imp 37260 47156
imp 47157 89
imp 47138 47158
imp 47159 89
imp 47137 47160
imp 1153 47161
imp 968 47162
imp 1191 47163
imp 47136 47164
= 1478 127
imp 1539 24398
imp 899 47167
imp 1537 47168
imp 35339 47169
imp 47166 47170
all 47171
= 39183 142
imp 1539 24225
imp 34989 47174
imp 1537 47175
imp 1513 47176
imp 47173 47177
all 47178
all 47179
imp 24229 1476
imp 1743 1546
imp 47182 89
imp 47183 89
imp 24235 47184
imp 47185 89
imp 47186 89
all 47187
imp 47188 89
imp 47189 89
all 47190
imp 47191 89
imp 47192 89
all 47193
imp 47194 89
imp 47195 89
all 47196
imp 47197 89
imp 24234 47198
imp 47199 89
imp 47181 47200
imp 47201 89
imp 1539 47202
imp 899 47203
imp 1537 47204
imp 1937 47205
imp 47110 47206
all 47207
all 47208
all 47209
imp 12576 1203
imp 1537 1291
imp 47212 89
imp 47213 89
imp 1248 47214
imp 47215 89
imp 47216 89
imp 12582 47217
imp 47218 89
imp 47219 89
all 47220
imp 47221 89
imp 47222 89
all 47223
imp 47224 89
imp 47225 89
all 47226
imp 47227 89
imp 47228 89
all 47229
imp 47230 89
imp 12581 47231
imp 47232 89
imp 47211 47233
imp 47234 89
imp 901 47235
imp 899 47236
imp 1537 47237
imp 828 47238
imp 47139 47239
all 47240
all 47241
all 47242
all 47243
spec 43145 0 43146
spec 47244 51 47245
spec 47210 5 47246
spec 47180 1 47247
spec 47172 51 47248
spec 47165 1 47249
spec 3 5 5350
mp 47134 47250 47251
mp 1023 47252 5350
mp 968 47253 5350
mp 1023 47254 5350
* 756 51
= 47256 1
= 47256 52
refl 47132
law 47259
subst 47258 55 1 27851 47260
subst 47257 52 1 35816 47261
mp 47133 47255 47262
mp 47131 5350 47263
intro 47264
gen 47265
mp 1066 42935 47266
intro 47267
dne 47268
gen 47269
mp 1568 47108 47270
intro 47271
imp 12534 13517
imp 42330 47273
spec 34329 394 34330
spec 47274 542 47275
mp 1202 47276 5350
spec 1207 127 5350
mp 753 47278 5350
intro 47279
mp 1209 47277 47280
mp 27666 34308 47281
intro 47282
dne 47283
intro 47284
mp 1204 5350 47285
= 3001 800
imp 34671 5622
imp 47288 89
imp 47289 89
imp 1862 47290
imp 47291 89
imp 47292 89
imp 1743 47293
imp 47294 89
imp 47295 89
imp 47287 47296
imp 47297 89
imp 47298 89
all 47299
imp 47300 89
imp 47301 89
all 47302
imp 47303 89
imp 47304 89
all 47305
imp 47306 89
spec 1309 127 5350
= 35390 720
= 1198 1837
imp 47310 89
all 47311
imp 47312 89
+ 1842 549
= 17 47314
imp 47315 89
all 47316
imp 47317 89
imp 47318 89
imp 47313 47319
imp 47320 89
imp 47321 89
imp 1834 47322
imp 47323 89
imp 47324 89
imp 770 47325
imp 47326 89
imp 47327 89
all 47328
imp 47329 89
imp 47330 89
all 47331
imp 47332 89
imp 44372 89
imp 34258 47334
imp 47335 89
imp 47336 89
imp 1767 47337
imp 47338 89
imp 47339 89
imp 47333 47340
imp 47341 89
imp 47342 89
imp 47309 47343
imp 47344 89
imp 47345 89
all 47346
imp 47347 89
imp 47348 89
all 47349
imp 47350 89
spec 47305 17 5350
= 3009 549
= 1569 1349
imp 47354 89
all 47355
imp 47356 89
+ 1354 542
= 17 47358
imp 47359 89
all 47360
imp 47361 89
imp 47362 89
imp 47357 47363
imp 47364 89
imp 47365 89
imp 1346 47366
imp 47367 89
imp 47368 89
imp 770 47369
imp 47370 89
imp 47371 89
all 47372
imp 47373 89
imp 47374 89
all 47375
imp 47376 89
imp 44306 89
imp 34989 47378
imp 47379 89
imp 47380 89
imp 828 47381
imp 47382 89
imp 47383 89
imp 47377 47384
imp 47385 89
imp 47386 89
imp 47353 47387
imp 47388 89
imp 47389 89
all 47390
imp 47391 89
spec 47349 5 5350
spec 47390 1 5350
mp 753 5350 5350
mp 828 5350 5350
mp 864 5350 5350
mp 899 5350 5350
mp 901 47398 5350
intro 47399
mp 904 47397 47400
intro 47401
mp 907 47396 47402
intro 47403
mp 910 47395 47404
intro 47405
mp 913 47394 47406
intro 47407
mp 47392 47393 47408
intro 47409
mp 47351 47352 47410
intro 47411
mp 47307 47308 47412
intro 47413
intro 47414
mp 1312 47286 47415
intro 47416
intro 47417
intro 47418
intro 47419
intro 47420
intro 47421
gen 47422
gen 47423
gen 47424
gen 47425
gen 47426
gen 47427
gen 47428
mp 1471 47272 47429
intro 47430
= 142 127
= 394 142
= 69 208
imp 47434 89
all 47435
spec 213 59 5350
= 0 59
spec 13611 59 13612
= 246 163
imp 47440 89
all 47441
imp 47442 89
imp 259 47443
imp 523 47444
spec 266 5 5350
spec 47445 1 47446
imp 34357 259
spec 1166 542 5350
spec 47448 5 47449
mp 1398 47450 5350
mp 255 47447 47451
imp 34989 259
spec 1166 127 5350
spec 47453 1 47454
mp 899 47455 5350
mp 259 47452 47456
mp 263 47439 47457
= 1 69
refl 59
law 47460
subst 47459 59 0 5350 47461
mp 47438 47458 47462
intro 47463
mp 100 47437 47464
= 542 394
* 542 208
* 394 208
= 47467 47468
= 23536 47467
= 549 542
imp 47470 47471
= 12474 236
= 720 5
imp 47473 47474
all 47475
spec 244 542 5350
spec 47476 394 47477
spec 47472 1 47478
= 4170 2471
= 38930 1
* 69 394
* 378 542
= 47483 1
= 1 39893
subst 47485 37095 40030 40122 40120
spec 38926 394 38927
= 47483 38809
refl 47482
law 47489
subst 47488 69 33128 33150 47490
subst 47484 45793 40030 47487 47491
subst 47484 40030 37095 47486 47492
= 1 47483
= 42287 720
+ 720 394
= 47496 800
* 268 542
= 47498 142
imp 34258 47499
imp 44304 47500
imp 44371 47501
imp 47497 47502
imp 44345 47503
+ 800 542
= 47505 829
= 5719 1223
imp 47507 89
all 47508
imp 47509 89
+ 1228 720
= 17 47511
imp 47512 89
all 47513
imp 47514 89
imp 47515 89
imp 47510 47516
imp 47517 89
imp 47518 89
imp 1219 47519
imp 47520 89
imp 47521 89
imp 770 47522
imp 47523 89
imp 47524 89
all 47525
imp 47526 89
imp 47527 89
all 47528
imp 47529 89
= 5620 394
imp 34671 47531
imp 1285 47532
imp 47530 47533
imp 47506 47534
imp 44403 47535
all 47536
+ 829 549
= 47538 771
imp 34357 1287
imp 5945 47540
imp 5889 47541
imp 47539 47542
imp 44437 47543
all 47544
all 47545
imp 27966 14778
imp 17045 14868
imp 47548 89
imp 47549 89
imp 7854 47550
imp 47551 89
imp 47552 89
imp 27972 47553
imp 47554 89
imp 47555 89
all 47556
imp 47557 89
imp 47558 89
all 47559
imp 47560 89
imp 47561 89
all 47562
imp 47563 89
imp 47564 89
all 47565
imp 47566 89
imp 27971 47567
imp 47568 89
imp 47547 47569
imp 47570 89
imp 899 8719
imp 6211 47572
imp 6151 47573
imp 44254 47574
imp 47571 47575
all 47576
all 47577
all 47578
imp 28069 1203
imp 17180 1291
imp 47581 89
imp 47582 89
imp 8100 47583
imp 47584 89
imp 47585 89
imp 28075 47586
imp 47587 89
imp 47588 89
all 47589
imp 47590 89
imp 47591 89
all 47592
imp 47593 89
imp 47594 89
all 47595
imp 47596 89
imp 47597 89
all 47598
imp 47599 89
imp 28074 47600
imp 47601 89
imp 47580 47602
imp 47603 89
imp 6409 1316
imp 5039 47605
imp 44321 47606
imp 47604 47607
all 47608
all 47609
all 47610
all 47611
= 8529 542
imp 47613 89
all 47614
imp 47615 89
imp 47616 1203
= 1205 1212
imp 47618 89
all 47619
imp 47620 89
= 1210 3270
imp 8574 1294
imp 47623 89
imp 47624 89
imp 47622 47625
imp 47626 89
imp 47627 89
all 47628
imp 47629 89
imp 47630 89
all 47631
imp 47632 89
imp 47633 89
all 47634
imp 47635 89
imp 47636 89
all 47637
imp 47638 89
imp 47621 47639
imp 47640 89
imp 47617 47641
imp 47642 89
imp 3940 1317
imp 14092 47644
imp 47643 47645
all 47646
all 47647
all 47648
all 47649
all 47650
spec 1326 720 5350
spec 47651 549 47652
spec 47612 394 47653
spec 47579 142 47654
spec 47546 127 47655
spec 47537 17 47656
spec 47504 5 47657
mp 44278 47658 5350
mp 47495 47659 5350
mp 44304 47660 5350
mp 1374 47661 5350
mp 1961 47662 5350
subst 47494 47482 127 47663 47490
subst 27775 47482 37095 47493 47664
imp 44248 13605
imp 6211 16952
imp 47667 89
imp 47668 89
imp 6151 47669
imp 47670 89
imp 47671 89
imp 44254 47672
imp 47673 89
imp 47674 89
all 47675
imp 47676 89
imp 47677 89
all 47678
imp 47679 89
imp 47680 89
all 47681
imp 47682 89
imp 47683 89
all 47684
imp 47685 89
imp 44253 47686
imp 47687 89
imp 47666 47688
imp 47689 89
imp 44315 16553
imp 6409 16560
imp 47692 89
imp 47693 89
imp 5039 47694
imp 47695 89
imp 47696 89
imp 44321 47697
imp 47698 89
imp 47699 89
all 47700
imp 47701 89
imp 47702 89
all 47703
imp 47704 89
imp 47705 89
all 47706
imp 47707 89
imp 47708 89
all 47709
imp 47710 89
imp 44320 47711
imp 47712 89
imp 47691 47713
imp 47714 89
* 268 549
= 47716 142
imp 34258 47717
imp 44304 47718
imp 44371 47719
imp 47497 47720
imp 47715 47721
imp 25394 14698
imp 9802 14745
imp 47724 89
imp 47725 89
imp 3940 47726
imp 47727 89
imp 47728 89
imp 25400 47729
imp 47730 89
imp 47731 89
all 47732
imp 47733 89
imp 47734 89
all 47735
imp 47736 89
imp 47737 89
all 47738
imp 47739 89
imp 47740 89
all 47741
imp 47742 89
imp 25399 47743
imp 47744 89
imp 47723 47745
imp 47746 89
= 1286 394
imp 34671 47748
imp 1285 47749
imp 47530 47750
imp 47506 47751
imp 47747 47752
all 47753
imp 27867 14778
imp 16904 14868
imp 47756 89
imp 47757 89
imp 3409 47758
imp 47759 89
imp 47760 89
imp 27873 47761
imp 47762 89
imp 47763 89
all 47764
imp 47765 89
imp 47766 89
all 47767
imp 47768 89
imp 47769 89
all 47770
imp 47771 89
imp 47772 89
all 47773
imp 47774 89
imp 27872 47775
imp 47776 89
imp 47755 47777
imp 47778 89
imp 34357 8719
imp 5945 47780
imp 5889 47781
imp 47539 47782
imp 47779 47783
all 47784
all 47785
imp 27966 15007
imp 17045 15096
imp 47788 89
imp 47789 89
imp 7854 47790
imp 47791 89
imp 47792 89
imp 27972 47793
imp 47794 89
imp 47795 89
all 47796
imp 47797 89
imp 47798 89
all 47799
imp 47800 89
imp 47801 89
all 47802
imp 47803 89
imp 47804 89
all 47805
imp 47806 89
imp 27971 47807
imp 47808 89
imp 47787 47809
imp 47810 89
imp 899 16948
imp 6211 47812
imp 6151 47813
imp 44254 47814
imp 47811 47815
all 47816
all 47817
all 47818
spec 47612 542 47653
spec 47819 142 47820
spec 47786 127 47821
spec 47754 17 47822
spec 47722 5 47823
mp 47690 47824 5350
mp 47495 47825 5350
mp 44304 47826 5350
mp 1374 47827 5350
mp 1961 47828 5350
subst 47481 127 37095 47665 47829
subst 47481 38925 38911 38928 38934
subst 38935 38929 38911 47831 38933
subst 38962 38911 38929 47832 38998
subst 38962 38929 37095 47830 47833
subst 47480 69 208 5350 47834
mp 47469 47479 47835
mp 47466 5350 47836
intro 47837
gen 47838
mp 47436 47465 47839
intro 47840
dne 47841
mp 47433 5350 47842
intro 47843
gen 47844
mp 34952 34953 47845
intro 47846
dne 47847
mp 47432 5350 47848
intro 47849
gen 47850
mp 34260 34261 47851
intro 47852
dne 47853
mp 42169 5350 47854
intro 47855
gen 47856
mp 34260 34261 47857
intro 47858
dne 47859
mp 37 5350 47860
intro 47861
gen 47862
mp 1336 42184 47863
intro 47864
dne 47865
mp 119 5350 47866
intro 47867
spec 42860 1 42861
mp 1331 47869 5350
mp 1453 47870 5350
subst 2969 1 0 47871 24371
subst 2763 0 1 47872 42864
mp 119 5350 47873
intro 47874
mp 42168 47868 47875
intro 47876
dne 47877
intro 47878
intro 47879
gen 47880
gen 47881
gen 47882
gen 47883
mp 1459 47431 47884
intro 47885
mp 1312 5350 5350
intro 47887
intro 47888
mp 1314 5350 47889
intro 47890
dne 47891
mp 1209 47892 47280
= 47482 127
= 47483 142
* 2747 549
= 47896 394
* 3704 720
= 47898 542
* 4192 800
= 47900 1
= 5987 1223
imp 47902 89
all 47903
imp 47904 89
+ 1228 800
= 17 47906
imp 47907 89
all 47908
imp 47909 89
imp 47910 89
imp 47905 47911
imp 47912 89
imp 47913 89
imp 1219 47914
imp 47915 89
imp 47916 89
imp 770 47917
imp 47918 89
imp 47919 89
all 47920
imp 47921 89
imp 47922 89
all 47923
imp 47924 89
= 4920 5864
imp 47926 89
all 47927
imp 47928 89
+ 5869 829
= 17 47930
imp 47931 89
all 47932
imp 47933 89
imp 47934 89
imp 47929 47935
imp 47936 89
imp 47937 89
imp 5862 47938
imp 47939 89
imp 47940 89
imp 770 47941
imp 47942 89
imp 47943 89
all 47944
imp 47945 89
imp 47946 89
all 47947
imp 47948 89
= 695 5864
imp 47950 89
all 47951
imp 47952 89
+ 5869 127
= 17 47954
imp 47955 89
all 47956
imp 47957 89
imp 47958 89
imp 47953 47959
imp 47960 89
imp 47961 89
imp 5862 47962
imp 47963 89
imp 47964 89
imp 770 47965
imp 47966 89
imp 47967 89
all 47968
imp 47969 89
imp 47970 89
all 47971
imp 47972 89
imp 47973 16171
imp 47949 47974
= 695 6126
imp 47976 89
all 47977
imp 47978 89
+ 6131 127
= 17 47980
imp 47981 89
all 47982
imp 47983 89
imp 47984 89
imp 47979 47985
imp 47986 89
imp 47987 89
imp 6124 47988
imp 47989 89
imp 47990 89
imp 770 47991
imp 47992 89
imp 47993 89
all 47994
imp 47995 89
imp 47996 89
all 47997
imp 47998 89
imp 47999 119
imp 6409 48000
all 48001
spec 1195 829 5350
spec 48002 542 48003
spec 47975 17 48004
mp 47925 48005 5350
mp 1248 48006 5350
subst 3220 542 17 48007 13571
* 19892 800
= 48009 127
= 5719 1260
imp 48011 89
all 48012
imp 48013 89
+ 1265 720
= 17 48015
imp 48016 89
all 48017
imp 48018 89
imp 48019 89
imp 48014 48020
imp 48021 89
imp 48022 89
imp 1256 48023
imp 48024 89
imp 48025 89
imp 770 48026
imp 48027 89
imp 48028 89
all 48029
imp 48030 89
imp 48031 89
all 48032
imp 48033 89
= 695 1223
imp 48035 89
all 48036
imp 48037 89
+ 1228 127
= 17 48039
imp 48040 89
all 48041
imp 48042 89
imp 48043 89
imp 48038 48044
imp 48045 89
imp 48046 89
imp 1219 48047
imp 48048 89
imp 48049 89
imp 770 48050
imp 48051 89
imp 48052 89
all 48053
imp 48054 89
imp 48055 89
all 48056
imp 48057 89
= 542 1
imp 48058 48059
imp 47925 48060
imp 47973 119
imp 6211 48062
all 48063
spec 1195 800 5350
spec 48064 394 48065
spec 48061 5 48066
mp 48034 48067 5350
mp 1285 48068 5350
subst 3755 394 5 48069 24885
* 70 800
= 48071 127
= 1198 1349
imp 48073 89
all 48074
imp 48075 89
+ 1354 549
= 17 48077
imp 48078 89
all 48079
imp 48080 89
imp 48081 89
imp 48076 48082
imp 48083 89
imp 48084 89
imp 1346 48085
imp 48086 89
imp 48087 89
imp 770 48088
imp 48089 89
imp 48090 89
all 48091
imp 48092 89
imp 48093 89
all 48094
imp 48095 89
= 5719 1837
imp 48097 89
all 48098
imp 48099 89
+ 1842 720
= 17 48101
imp 48102 89
all 48103
imp 48104 89
imp 48105 89
imp 48100 48106
imp 48107 89
imp 48108 89
imp 1834 48109
imp 48110 89
imp 48111 89
imp 770 48112
imp 48113 89
imp 48114 89
all 48115
imp 48116 89
imp 48117 89
all 48118
imp 48119 89
imp 34490 38095
imp 48120 48121
= 695 1260
imp 48123 89
all 48124
imp 48125 89
+ 1265 127
= 17 48127
imp 48128 89
all 48129
imp 48130 89
imp 48131 89
imp 48126 48132
imp 48133 89
imp 48134 89
imp 1256 48135
imp 48136 89
imp 48137 89
imp 770 48138
imp 48139 89
imp 48140 89
all 48141
imp 48142 89
imp 48143 89
all 48144
imp 48145 89
imp 48146 119
imp 1285 48147
all 48148
spec 1195 549 5350
spec 48149 142 48150
spec 48122 1 48151
mp 48096 48152 5350
= 1210 35382
= 33196 19547
= 142 720
imp 48155 48156
spec 38204 549 38205
spec 48157 800 48158
= 25630 1
= 1 35499
refl 35382
law 48162
subst 48161 35382 829 5350 48163
subst 48160 829 35382 48164 5350
mp 48154 48159 48165
subst 35372 127 549 48166 5350
mp 34357 48153 48167
subst 3085 142 1 48168 38211
subst 48072 1 142 48169 5350
subst 48010 5 394 48070 48170
subst 47901 17 542 48008 48171
intro 48172
mp 1287 5350 5350
intro 48174
intro 48175
mp 1289 5350 48176
intro 48177
dne 48178
mp 1287 48173 48179
intro 48180
intro 47398
intro 48182
mp 1289 5350 48183
intro 48184
dne 48185
mp 899 48181 48186
intro 48187
mp 1290 5350 5350
intro 48189
intro 48190
mp 1292 5350 48191
intro 48192
dne 48193
mp 1290 48188 48194
intro 48195
mp 1285 5350 5350
intro 48197
intro 48198
mp 1292 5350 48199
intro 48200
dne 48201
mp 1285 48196 48202
intro 48203
mp 1293 5350 5350
intro 48205
intro 48206
mp 1295 5350 48207
intro 48208
dne 48209
mp 1293 48204 48210
intro 48211
mp 1248 5350 5350
intro 48213
intro 48214
mp 1295 5350 48215
intro 48216
dne 48217
mp 1248 48212 48218
intro 48219
mp 1296 5350 5350
intro 48221
intro 48222
mp 1298 5350 48223
intro 48224
dne 48225
mp 1296 48220 48226
intro 48227
mp 1211 5350 5350
intro 48229
intro 48230
mp 1298 5350 48231
intro 48232
dne 48233
mp 1211 48228 48234
intro 48235
mp 1299 48236 5350
mp 47899 5350 48237
intro 48238
gen 48239
mp 1301 5350 48240
intro 48241
dne 48242
mp 47897 5350 48243
intro 48244
gen 48245
mp 1304 5350 48246
intro 48247
dne 48248
mp 47895 5350 48249
intro 48250
gen 48251
mp 1307 5350 48252
intro 48253
dne 48254
mp 47894 5350 48255
intro 48256
gen 48257
mp 1310 47893 48258
intro 48259
dne 48260
intro 48261
intro 48262
intro 48263
intro 48264
intro 48265
gen 48266
gen 48267
gen 48268
gen 48269
gen 48270
gen 48271
gen 48272
mp 1327 47886 48273
intro 48274
= 592 36019
imp 48276 89
all 48277
imp 48278 89
+ 36024 142
= 17 48280
imp 48281 89
all 48282
imp 48283 89
imp 48284 89
imp 48279 48285
imp 48286 89
imp 48287 89
imp 36017 48288
imp 48289 89
imp 48290 89
imp 770 48291
imp 48292 89
imp 48293 89
all 48294
imp 48295 89
imp 48296 89
all 48297
imp 48298 89
imp 36044 119
imp 48299 48300
all 48301
all 48302
imp 1195 48303
all 48304
imp 1092 119
imp 1537 48306
all 48307
all 48308
ind 1195
subst 2969 1 51 36002 24371
spec 1094 5 5350
mp 1537 48312 5350
subst 2763 51 1 48311 48313
intro 48314
intro 48315
gen 48316
gen 48317
mp 48309 48310 48318
= 17 318
imp 48320 89
imp 899 48321
imp 48322 89
imp 48323 89
all 48324
imp 8273 795
all 48326
all 48327
* 3616 5
s 48329
= 695 48330
imp 48331 89
all 48332
imp 48333 89
* 1 48330
+ 48335 127
= 17 48336
imp 48337 89
all 48338
imp 48339 89
imp 48340 89
imp 48334 48341
imp 48342 89
imp 48343 89
imp 48328 48344
imp 48345 89
imp 48346 89
imp 770 48347
imp 48348 89
imp 48349 89
all 48350
imp 48351 89
imp 48352 89
all 48353
imp 48354 89
= 5 601
imp 48356 89
imp 34989 48357
imp 48358 89
imp 48359 89
all 48360
imp 48361 89
imp 48355 48362
spec 1163 17 5350
spec 48363 5 48364
mp 48299 48365 5350
= 17 601
imp 48367 89
imp 34989 48368
imp 48369 89
imp 48370 89
all 48371
= 592 48330
imp 48373 89
all 48374
imp 48375 89
+ 48335 142
= 17 48377
imp 48378 89
all 48379
imp 48380 89
imp 48381 89
imp 48376 48382
imp 48383 89
imp 48384 89
imp 48328 48385
imp 48386 89
imp 48387 89
imp 770 48388
imp 48389 89
imp 48390 89
all 48391
imp 48392 89
imp 48393 89
all 48394
imp 48395 89
= 695 7471
imp 48397 89
all 48398
imp 48399 89
+ 7476 127
= 17 48401
imp 48402 89
all 48403
imp 48404 89
imp 48405 89
imp 48400 48406
imp 48407 89
imp 48408 89
imp 7469 48409
imp 48410 89
imp 48411 89
imp 770 48412
imp 48413 89
imp 48414 89
all 48415
imp 48416 89
imp 48417 89
all 48418
imp 48419 89
= 5 43262
imp 48421 89
imp 34258 48422
imp 48423 89
imp 48424 89
all 48425
imp 48426 89
imp 48420 48427
spec 1163 127 5350
spec 48428 5 48429
mp 48396 48430 5350
= 36113 1
mp 48367 5350 5350
intro 48433
intro 48434
mp 48369 5350 48435
intro 48436
dne 48437
subst 2573 17 601 48438 16505
= 36113 43262
imp 34258 2763
imp 1937 48441
imp 34671 119
imp 1398 48443
all 48444
spec 48445 5 5350
spec 48442 1 48446
= 127 598
imp 48448 89
imp 1961 48449
mp 1961 5350 5350
intro 48451
intro 48452
mp 48450 5350 48453
intro 48454
dne 48455
mp 1961 48447 48456
mp 34989 5350 5350
intro 48458
intro 48459
mp 48369 5350 48460
intro 48461
dne 48462
mp 34989 48457 48463
refl 598
law 48465
subst 48440 5 1 48464 48466
subst 48432 601 17 48439 48467
mp 48448 5350 5350
intro 48469
intro 48470
mp 48450 5350 48471
intro 48472
dne 48473
subst 27775 598 17 48468 48474
mp 42169 5350 48475
intro 48476
gen 48477
mp 48372 48431 48478
intro 48479
dne 48480
mp 37 5350 48481
intro 48482
gen 48483
mp 48325 48366 48484
intro 48485
dne 48486
intro 48487
intro 48488
gen 48489
gen 48490
intro 48491
gen 48492
mp 48305 48319 48493
mp 1196 48275 48494
intro 48495
imp 1119 259
all 48497
imp 1166 48498
all 48499
imp 1092 259
all 48501
ind 1166
spec 250 0 5350
subst 259 51 1 48311 48504
intro 48505
gen 48506
mp 48502 48503 48507
subst 2592 5 1154 5350 16401
= 246 598
imp 48510 89
all 48511
imp 48512 89
imp 259 48513
imp 3585 48514
spec 266 183 5350
spec 48515 1 48516
spec 250 17 5350
mp 21735 48517 48518
imp 899 259
spec 48520 1 5350
mp 1153 48521 5350
mp 259 48519 48522
subst 259 1154 5 48509 48523
intro 48524
mp 1155 48525 36184
intro 48526
mp 1153 48527 36192
intro 48528
mp 1158 48529 5350
mp 255 5350 48530
intro 48531
gen 48532
mp 1160 36055 48533
intro 48534
dne 48535
intro 48536
gen 48537
intro 48538
gen 48539
mp 48500 48508 48540
mp 1167 48496 48541
intro 48542
imp 48325 89
= 127 601
imp 48545 89
imp 34989 48546
imp 48547 89
imp 48548 89
all 48549
imp 48550 89
s 36113
= 7 48552
imp 48553 89
all 48554
imp 48555 89
* 1 48552
+ 48557 5
= 127 48558
imp 48559 89
all 48560
imp 48561 89
imp 48562 89
imp 48556 48563
imp 48564 89
imp 48565 89
all 48566
= 394 348
imp 48568 89
all 48569
imp 48570 89
imp 48571 89
imp 337 48572
imp 48573 89
imp 48574 89
all 48575
imp 48576 89
all 48577
spec 365 5 5350
spec 48578 1 48579
spec 363 127 48580
= 142 43262
imp 48582 89
imp 34258 48583
imp 48584 89
imp 48585 89
all 48586
imp 48587 89
spec 48586 1 5350
= 142 763
imp 48590 89
all 48591
imp 48592 89
imp 48593 89
imp 761 48594
imp 48595 89
= 542 348
imp 48597 89
all 48598
imp 48599 89
imp 48600 89
imp 337 48601
imp 48602 89
= 542 787
imp 48604 89
all 48605
imp 48606 89
imp 48607 89
imp 785 48608
imp 48609 89
imp 48603 48610
imp 868 48611
all 48612
all 48613
= 184 874
imp 48615 89
all 48616
imp 48617 89
+ 879 17
= 142 48619
imp 48620 89
all 48621
imp 48622 89
imp 48623 89
imp 48618 48624
imp 48625 89
imp 48626 89
imp 48614 48627
imp 48628 89
imp 48629 89
imp 48596 48630
imp 48631 89
imp 48632 89
all 48633
imp 48634 89
spec 34987 17 5350
s 27492
= 755 48637
imp 48638 89
all 48639
imp 48640 89
* 1 48637
+ 48642 51
= 127 48643
imp 48644 89
all 48645
imp 48646 89
imp 48647 89
imp 48641 48648
imp 48649 89
* 779 142
s 48651
= 778 48652
imp 48653 89
all 48654
imp 48655 89
* 1 48652
+ 48657 776
= 394 48658
imp 48659 89
all 48660
imp 48661 89
imp 48662 89
imp 48656 48663
imp 48664 89
imp 998 48665
imp 1123 48666
all 48667
all 48668
imp 48669 48566
imp 48670 89
imp 48671 89
imp 48650 48672
imp 48673 89
spec 48633 5 5350
mp 48650 5350 5350
= 7 414
imp 48677 89
all 48678
imp 48679 89
* 1 414
+ 48681 5
= 542 48682
imp 48683 89
all 48684
imp 48685 89
imp 48686 89
imp 48680 48687
imp 48688 89
+ 35188 1
* 8622 394
s 48691
= 48690 48692
imp 48693 89
all 48694
imp 48695 89
* 1 48692
+ 48697 35187
= 542 48698
imp 48699 89
all 48700
imp 48701 89
imp 48702 89
imp 48696 48703
imp 48704 89
imp 48689 48705
imp 41050 48706
* 779 542
s 48708
= 778 48709
imp 48710 89
all 48711
imp 48712 89
* 1 48709
+ 48714 776
= 549 48715
imp 48716 89
all 48717
imp 48718 89
imp 48719 89
imp 48713 48720
imp 48721 89
imp 558 48722
imp 7466 48723
all 48724
spec 48725 5 5350
spec 48707 1 48726
= 5915 1197
imp 48728 89
all 48729
imp 48730 89
imp 46713 33782
imp 34085 48732
spec 46517 542 46518
spec 48733 872 48734
mp 1123 48735 5350
spec 117 542 5350
mp 48731 48736 48737
mp 36014 48727 48738
mp 998 48739 5350
intro 48740
intro 48741
gen 48742
gen 48743
mp 48669 5350 48744
mp 48565 48745 5350
intro 48746
mp 48671 48676 48747
intro 48748
mp 48674 48675 48749
intro 48750
mp 48635 48636 48751
intro 48752
mp 34989 5350 48753
+ 1128 1
* 2122 17
s 48756
= 48755 48757
imp 48758 89
all 48759
imp 48760 89
* 1 48757
+ 48762 1127
= 127 48763
imp 48764 89
all 48765
imp 48766 89
imp 48767 89
imp 48761 48768
imp 48769 89
= 592 48757
imp 48771 89
all 48772
imp 48773 89
+ 48762 142
= 127 48775
imp 48776 89
all 48777
imp 48778 89
imp 48779 89
imp 48774 48780
imp 48781 89
* 3616 127
s 48783
= 799 48784
imp 48785 89
all 48786
imp 48787 89
* 1 48784
+ 48789 394
= 142 48790
imp 48791 89
all 48792
imp 48793 89
imp 48794 89
imp 48788 48795
imp 48796 89
= 7 48784
imp 48798 89
all 48799
imp 48800 89
+ 48789 5
= 142 48802
imp 48803 89
all 48804
imp 48805 89
imp 48806 89
imp 48801 48807
imp 48808 89
imp 48809 27775
imp 48797 48810
* 5431 142
s 48812
= 184 48813
imp 48814 89
all 48815
imp 48816 89
* 1 48813
+ 48818 17
= 394 48819
imp 48820 89
all 48821
imp 48822 89
imp 48823 89
imp 48817 48824
imp 48825 89
= 7 48813
imp 48827 89
all 48828
imp 48829 89
+ 48818 5
= 394 48831
imp 48832 89
all 48833
imp 48834 89
imp 48835 89
imp 48830 48836
imp 48837 89
imp 48838 119
imp 48826 48839
all 48840
= 184 414
imp 48842 89
all 48843
imp 48844 89
+ 48681 17
= 542 48846
imp 48847 89
all 48848
imp 48849 89
imp 48850 89
imp 48845 48851
imp 48852 89
imp 48689 119
imp 48853 48854
all 48855
all 48856
= 549 492
imp 48858 89
all 48859
imp 48860 89
imp 48861 89
imp 490 48862
imp 48863 89
= 549 647
imp 48865 89
all 48866
imp 48867 89
imp 48868 89
imp 646 48869
imp 48870 89
imp 48871 119
imp 48864 48872
all 48873
all 48874
all 48875
spec 660 17 5350
spec 48876 5 48877
spec 48857 591 48878
spec 48841 127 48879
spec 48811 601 48880
mp 48782 48881 5350
= 799 593
imp 48883 89
all 48884
imp 48885 89
= 1569 872
imp 48887 89
all 48888
imp 48889 89
s 43996
= 7 48891
imp 48892 89
all 48893
imp 48894 89
* 1 48891
+ 48896 5
= 142 48897
imp 48898 89
all 48899
imp 48900 89
imp 48901 89
imp 48895 48902
imp 48903 89
+ 874 1
= 48905 48784
imp 48906 89
all 48907
imp 48908 89
+ 48789 873
= 142 48910
imp 48911 89
all 48912
imp 48913 89
imp 48914 89
imp 48909 48915
imp 48916 89
imp 48904 48917
imp 48890 48918
imp 36014 48666
all 48920
spec 48921 142 5350
spec 48919 1 48922
spec 107 591 5350
mp 48886 48923 48924
mp 48565 48925 5350
mp 48770 48882 48926
mp 48545 48754 48927
intro 48928
mp 48548 48589 48929
intro 48930
mp 48588 5350 48931
intro 48932
gen 48933
mp 48567 48581 48934
intro 48935
dne 48936
intro 48937
mp 1107 5350 5350
intro 48939
intro 48940
mp 1109 5350 48941
intro 48942
dne 48943
mp 1107 48938 48944
intro 48945
mp 1030 5350 5350
intro 48947
intro 48948
mp 1109 5350 48949
intro 48950
dne 48951
mp 1030 48946 48952
intro 48953
mp 1110 5350 5350
intro 48955
intro 48956
mp 1112 5350 48957
intro 48958
dne 48959
mp 1110 48954 48960
intro 48961
mp 770 5350 5350
intro 48963
intro 48964
mp 1112 5350 48965
intro 48966
dne 48967
mp 770 48962 48968
intro 48969
mp 1113 48970 5350
mp 48551 5350 48971
intro 48972
gen 48973
mp 1115 5350 48974
intro 48975
dne 48976
mp 48544 5350 48977
intro 48978
gen 48979
mp 1118 5350 48980
intro 48981
dne 48982
intro 48983
gen 48984
gen 48985
mp 1164 48543 48986
intro 48987
= 5 51
= 17 51
= 592 48637
imp 48991 89
all 48992
imp 48993 89
+ 48642 142
= 127 48995
imp 48996 89
all 48997
imp 48998 89
imp 48999 89
imp 48994 49000
imp 49001 89
= 7 48637
imp 49003 89
all 49004
imp 49005 89
+ 48642 5
= 127 49007
imp 49008 89
all 49009
imp 49010 89
imp 49011 89
imp 49006 49012
imp 49013 89
imp 49014 24197
imp 49002 49015
s 44017
= 184 49017
imp 49018 89
all 49019
imp 49020 89
* 1 49017
+ 49022 17
= 142 49023
imp 49024 89
all 49025
imp 49026 89
imp 49027 89
imp 49021 49028
imp 49029 89
= 7 49017
imp 49031 89
all 49032
imp 49033 89
+ 49022 5
= 142 49035
imp 49036 89
all 49037
imp 49038 89
imp 49039 89
imp 49034 49040
imp 49041 89
imp 49042 119
imp 49030 49043
all 49044
= 542 492
imp 49046 89
all 49047
imp 49048 89
imp 49049 89
imp 490 49050
imp 49051 89
= 542 647
imp 49053 89
all 49054
imp 49055 89
imp 49056 89
imp 646 49057
imp 49058 89
imp 49059 119
imp 49052 49060
all 49061
all 49062
all 49063
spec 660 5 5350
spec 49064 1 49065
spec 658 0 49066
spec 49045 17 49067
spec 49016 51 49068
mp 1080 49069 5350
mp 770 49070 5350
intro 49071
mp 1080 5350 5350
intro 49073
intro 49074
mp 1082 5350 49075
intro 49076
dne 49077
mp 1080 49072 49078
intro 49079
mp 956 5350 5350
intro 49081
intro 49082
mp 1082 5350 49083
intro 49084
dne 49085
mp 956 49080 49086
intro 49087
mp 1083 5350 5350
intro 49089
intro 49090
mp 1085 5350 49091
intro 49092
dne 49093
mp 1083 49088 49094
intro 49095
mp 1085 5350 48965
intro 49097
dne 49098
mp 770 49096 49099
intro 49100
mp 1086 49101 5350
mp 48990 5350 49102
intro 49103
gen 49104
mp 1088 5350 49105
intro 49106
dne 49107
mp 48989 5350 49108
intro 49109
gen 49110
mp 1091 5350 49111
intro 49112
dne 49113
intro 49114
gen 49115
mp 1095 48988 49116
intro 49117
imp 1119 89
all 49119
imp 49120 89
imp 1067 49121
all 49122
imp 1092 89
all 49124
imp 49125 89
ind 1067
spec 49124 51 5350
mp 968 49128 5350
intro 49129
mp 49126 49127 49130
imp 36044 89
all 49132
imp 49133 89
spec 49132 58 5350
* 593 127
s 49136
+ 49137 1
= 49138 36019
imp 49139 89
all 49140
imp 49141 89
+ 36024 49136
= 17 49143
imp 49144 89
all 49145
imp 49146 89
imp 49147 89
imp 49142 49148
imp 49149 89
imp 49150 89
imp 36017 49151
imp 49152 89
imp 49153 89
imp 770 49154
imp 49155 89
imp 49156 89
all 49157
imp 49158 89
imp 49159 89
all 49160
imp 49161 89
imp 1153 49162
spec 1063 5 5350
spec 49163 1 49164
mp 1023 49165 5350
mp 1061 49135 49166
intro 49167
mp 49134 5350 49168
intro 49169
gen 49170
mp 1066 5350 49171
intro 49172
dne 49173
intro 49174
gen 49175
mp 49123 49131 49176
mp 1068 49118 49177
intro 49178
* 593 142
s 49180
+ 49181 1
= 49182 36019
imp 49183 89
all 49184
imp 49185 89
+ 36024 49180
= 17 49187
imp 49188 89
all 49189
imp 49190 89
imp 49191 89
imp 49186 49192
imp 49193 89
imp 49194 89
imp 36017 49195
imp 49196 89
imp 49197 89
imp 770 49198
imp 49199 89
imp 49200 89
all 49201
imp 49202 89
imp 49203 89
all 49204
imp 49205 89
* 872 394
s 49207
+ 49208 1
= 49209 48330
imp 49210 89
all 49211
imp 49212 89
+ 48335 49207
= 17 49214
imp 49215 89
all 49216
imp 49217 89
imp 49218 89
imp 49213 49219
imp 49220 89
imp 49221 89
imp 48328 49222
imp 49223 89
imp 49224 89
imp 770 49225
imp 49226 89
imp 49227 89
all 49228
imp 49229 89
imp 49230 89
all 49231
imp 49232 89
= 7 411
imp 49234 89
all 49235
imp 49236 89
* 1 411
+ 49238 5
= 542 49239
imp 49240 89
all 49241
imp 49242 89
imp 49243 89
imp 49237 49244
imp 49245 89
imp 49246 355
imp 8273 49247
all 49248
all 49249
imp 49250 89
imp 49221 49251
imp 49252 89
imp 49253 89
all 49254
imp 49255 89
imp 49256 89
all 49257
imp 558 355
imp 7466 49259
all 49260
all 49261
imp 49262 89
imp 48408 49263
imp 49264 89
imp 49265 89
all 49266
imp 49267 89
imp 49268 89
all 49269
imp 49270 89
* 313 17
= 800 722
imp 49273 89
all 49274
imp 49275 89
imp 49276 89
imp 719 49277
imp 49278 89
imp 49279 355
imp 713 49280
all 49281
all 49282
imp 49283 89
imp 709 49284
imp 49285 89
imp 49286 89
all 49287
imp 49288 89
imp 49289 89
all 49290
imp 49291 89
all 49292
all 49293
spec 745 5 5350
spec 49294 1 49295
spec 743 313 49296
spec 49271 49272 49297
* 1197 542
s 49299
+ 49300 1
= 49301 7471
imp 49302 89
all 49303
imp 49304 89
+ 7476 49299
= 17 49306
imp 49307 89
all 49308
imp 49309 89
imp 49310 89
imp 49305 49311
imp 49312 89
imp 49313 89
imp 7469 49314
imp 49315 89
imp 49316 89
imp 770 49317
imp 49318 89
imp 49319 89
all 49320
imp 49321 89
imp 49322 89
all 49323
imp 49324 89
* 837 549
s 49326
+ 49327 1
= 49328 8284
imp 49329 89
all 49330
imp 49331 89
+ 8289 49326
= 17 49333
imp 49334 89
all 49335
imp 49336 89
imp 49337 89
imp 49332 49338
imp 49339 89
imp 49340 89
imp 8282 49341
imp 49342 89
imp 49343 89
imp 770 49344
imp 49345 89
imp 49346 89
all 49347
imp 49348 89
imp 49349 89
all 49350
imp 49351 89
= 127 763
imp 49353 89
all 49354
imp 49355 89
imp 49356 89
imp 761 49357
imp 49358 89
= 394 787
imp 49360 89
all 49361
imp 49362 89
imp 49363 89
imp 785 49364
imp 49365 89
imp 48574 49366
imp 7466 49367
all 49368
all 49369
= 127 49306
imp 49371 89
all 49372
imp 49373 89
imp 49374 89
imp 49305 49375
imp 49376 89
imp 49377 89
imp 49370 49378
imp 49379 89
imp 49380 89
imp 49359 49381
imp 49382 89
imp 49383 89
all 49384
imp 49385 89
spec 49350 5 5350
spec 49384 1 5350
= 755 49017
imp 49389 89
all 49390
imp 49391 89
+ 49022 51
= 142 49393
imp 49394 89
all 49395
imp 49396 89
imp 49397 89
imp 49392 49398
imp 49399 89
= 246 872
imp 49401 89
all 49402
imp 49403 89
= 246 1197
imp 49405 89
all 49406
imp 49407 89
* 51 142
s 49409
= 7 49410
imp 49411 89
all 49412
imp 49413 89
* 1 49410
+ 49415 5
= 394 49416
imp 49417 89
all 49418
imp 49419 89
imp 49420 89
imp 49414 49421
imp 49422 89
imp 49423 49014
imp 49408 49424
spec 49249 0 5350
spec 49425 51 49426
spec 250 394 5350
mp 49404 49427 49428
mp 49400 49429 5350
mp 770 5350 49430
= 5 549
imp 49432 89
* 779 394
s 49434
= 778 49435
imp 49436 89
all 49437
imp 49438 89
* 1 49435
+ 49440 776
= 542 49441
imp 49442 89
all 49443
imp 49444 89
imp 49445 89
imp 49439 49446
imp 49447 89
= 8147 837
imp 49449 89
all 49450
imp 49451 89
= 8623 801
imp 49453 89
all 49454
imp 49455 89
* 8622 542
s 49457
= 7 49458
imp 49459 89
all 49460
imp 49461 89
* 1 49458
+ 49463 5
= 549 49464
imp 49465 89
all 49466
imp 49467 89
imp 49468 89
imp 49462 49469
imp 49470 89
* 8622 142
s 49472
= 7 49473
imp 49474 89
all 49475
imp 49476 89
* 1 49473
+ 49478 5
= 394 49479
imp 49480 89
all 49481
imp 49482 89
imp 49483 89
imp 49477 49484
imp 49485 89
imp 49471 49486
imp 49456 49487
imp 729 49246
imp 8279 49489
all 49490
spec 49491 6 5350
spec 49488 58 49492
= 8623 6
imp 49494 89
all 49495
imp 49496 89
imp 33782 49497
spec 190 6 5350
spec 49498 549 49499
mp 868 49500 5350
mp 49452 49493 49501
* 313 542
s 49503
= 7 49504
imp 49505 89
all 49506
imp 49507 89
* 1 49504
+ 49509 5
= 549 49510
imp 49511 89
all 49512
imp 49513 89
imp 49514 89
imp 49508 49515
imp 49516 89
= 48690 49458
imp 49518 89
all 49519
imp 49520 89
+ 49463 35187
= 549 49522
imp 49523 89
all 49524
imp 49525 89
imp 49526 89
imp 49521 49527
imp 49528 89
imp 49517 49529
imp 34130 49530
* 779 549
s 49532
= 778 49533
imp 49534 89
all 49535
imp 49536 89
* 1 49533
+ 49538 776
= 720 49539
imp 49540 89
all 49541
imp 49542 89
imp 49543 89
imp 49537 49544
imp 49545 89
imp 729 49546
imp 833 49547
all 49548
spec 49549 5 5350
spec 49531 1 49550
mp 868 49551 5350
all 49491
imp 2245 984
all 49554
all 49555
imp 654 49517
imp 8756 49557
imp 49556 49558
* 183 800
s 49560
= 7 49561
imp 49562 89
all 49563
imp 49564 89
* 1 49561
+ 49566 5
= 829 49567
imp 49568 89
all 49569
imp 49570 89
imp 49571 89
imp 49565 49572
imp 49573 89
imp 49574 729
imp 2066 49575
all 49576
all 49577
imp 49246 729
imp 8279 49579
imp 49578 49580
all 49581
* 183 829
s 49583
= 7 49584
imp 49585 89
all 49586
imp 49587 89
* 1 49584
+ 49589 5
= 771 49590
imp 49591 89
all 49592
imp 49593 89
imp 49594 89
imp 49588 49595
imp 49596 89
imp 49597 983
imp 541 49598
all 49599
all 49600
imp 558 983
imp 991 49602
imp 49601 49603
all 49604
all 49605
* 183 771
s 49607
= 7 49608
imp 49609 89
all 49610
imp 49611 89
* 1 49608
+ 49613 5
= 1257 49614
imp 49615 89
all 49616
imp 49617 89
imp 49618 89
imp 49612 49619
imp 49620 89
= 829 551
imp 49622 89
all 49623
imp 49624 89
imp 49625 89
imp 548 49626
imp 49627 89
imp 49621 49628
imp 541 49629
all 49630
all 49631
= 720 673
imp 49633 89
all 49634
imp 49635 89
imp 49636 89
imp 671 49637
imp 49638 89
imp 49639 49574
imp 991 49640
imp 49632 49641
all 49642
all 49643
all 49644
* 183 1257
s 49646
= 7 49647
imp 49648 89
all 49649
imp 49650 89
* 1 49647
+ 49652 5
= 1220 49653
imp 49654 89
all 49655
imp 49656 89
imp 49657 89
imp 49651 49658
imp 49659 89
imp 49660 558
imp 541 49661
all 49662
all 49663
imp 998 49597
imp 991 49665
imp 49664 49666
all 49667
all 49668
all 49669
all 49670
= 1249 976
imp 49672 89
all 49673
imp 49674 89
imp 49675 89
imp 974 49676
imp 49677 89
imp 49678 558
imp 541 49679
all 49680
all 49681
= 1257 551
imp 49683 89
all 49684
imp 49685 89
imp 49686 89
imp 548 49687
imp 49688 89
imp 998 49689
imp 991 49690
imp 49682 49691
all 49692
all 49693
all 49694
all 49695
all 49696
spec 1007 394 5350
spec 49697 142 49698
spec 49671 127 49699
spec 49645 17 49700
spec 49606 1197 49701
spec 49582 5 49702
spec 49559 1 49703
mp 49553 49704 5350
mp 8273 49705 5350
mp 355 49706 5350
mp 49246 49552 49707
mp 49448 49502 49708
intro 49709
= 25 720
imp 49711 89
all 49712
imp 49713 89
imp 2764 33782
imp 136 49715
spec 225 5 5350
spec 49716 549 49717
= 695 6
imp 49719 89
all 49720
imp 49721 89
imp 49722 136
spec 282 5 5350
spec 49723 549 49724
mp 8273 49725 5350
mp 49714 49718 49726
mp 49433 49727 5350
mp 868 49710 49728
mp 794 5350 49729
intro 49730
* 6 17
s 49732
+ 49733 1
* 7641 142
s 49735
= 49734 49736
imp 49737 89
all 49738
imp 49739 89
* 1 49736
+ 49741 49732
= 394 49742
imp 49743 89
all 49744
imp 49745 89
imp 49746 89
imp 49740 49747
imp 49748 89
subst 2592 5 549 5350 16401
+ 803 1
* 2249 142
s 49752
= 49751 49753
imp 49754 89
all 49755
imp 49756 89
* 1 49753
+ 49758 802
= 394 49759
imp 49760 89
all 49761
imp 49762 89
imp 49763 89
imp 49757 49764
imp 49765 89
= 7 43268
imp 49767 89
all 49768
imp 49769 89
* 1 43268
+ 49771 5
= 142 49772
imp 49773 89
all 49774
imp 49775 89
imp 49776 89
imp 49770 49777
imp 49778 89
= 1198 43268
imp 49780 89
all 49781
imp 49782 89
+ 49771 549
= 142 49784
imp 49785 89
all 49786
imp 49787 89
imp 49788 89
imp 49783 49789
imp 49790 89
= 5719 43295
imp 49792 89
all 49793
imp 49794 89
* 1 43295
+ 49796 720
= 394 49797
imp 49798 89
all 49799
imp 49800 89
imp 49801 89
imp 49795 49802
imp 49803 89
= 7 43295
imp 49805 89
all 49806
imp 49807 89
+ 49796 5
= 394 49809
imp 49810 89
all 49811
imp 49812 89
imp 49813 89
imp 49808 49814
imp 49815 89
imp 49816 16171
imp 49804 49817
= 184 43322
imp 49819 89
all 49820
imp 49821 89
* 1 43322
+ 49823 17
= 542 49824
imp 49825 89
all 49826
imp 49827 89
imp 49828 89
imp 49822 49829
imp 49830 89
= 7 43322
imp 49832 89
all 49833
imp 49834 89
+ 49823 5
= 542 49836
imp 49837 89
all 49838
imp 49839 89
imp 49840 89
imp 49835 49841
imp 49842 89
imp 49843 119
imp 49831 49844
all 49845
= 184 49504
imp 49847 89
all 49848
imp 49849 89
+ 49509 17
= 549 49851
imp 49852 89
all 49853
imp 49854 89
imp 49855 89
imp 49850 49856
imp 49857 89
imp 49517 119
imp 49858 49859
all 49860
all 49861
= 720 492
imp 49863 89
all 49864
imp 49865 89
imp 49866 89
imp 490 49867
imp 49868 89
= 720 647
imp 49870 89
all 49871
imp 49872 89
imp 49873 89
imp 646 49874
imp 49875 89
imp 49876 119
imp 49869 49877
all 49878
all 49879
all 49880
spec 660 127 5350
spec 49881 17 49882
spec 49862 549 49883
spec 49846 542 49884
spec 49818 1 49885
* 837 394
s 49887
= 1198 49888
imp 49889 89
all 49890
imp 49891 89
* 1 49888
+ 49893 549
= 542 49894
imp 49895 89
all 49896
imp 49897 89
imp 49898 89
imp 49892 49899
imp 49900 89
= 5719 837
imp 49902 89
all 49903
imp 49904 89
= 5987 801
imp 49906 89
all 49907
imp 49908 89
* 801 542
s 49910
= 7 49911
imp 49912 89
all 49913
imp 49914 89
* 1 49911
+ 49916 5
= 549 49917
imp 49918 89
all 49919
imp 49920 89
imp 49921 89
imp 49915 49922
imp 49923 89
imp 49924 49816
imp 49909 49925
spec 49491 549 5350
spec 49926 542 49927
spec 107 1197 5350
mp 49905 49928 49929
mp 49901 49930 5350
mp 49791 49886 49931
= 184 455
imp 49933 89
all 49934
imp 49935 89
* 1 455
+ 49937 17
= 394 49938
imp 49939 89
all 49940
imp 49941 89
imp 49942 89
imp 49936 49943
imp 49944 89
subst 49945 5 549 5350 5350
mp 49779 49932 49946
subst 49766 542 1 49947 5350
subst 49749 549 5 49750 49948
mp 794 5350 49949
intro 49950
mp 49433 49731 49951
intro 49952
dne 49953
intro 49954
intro 49955
gen 49956
gen 49957
mp 48328 5350 49958
mp 49221 49959 5350
intro 49960
mp 49224 49431 49961
intro 49962
mp 49227 49388 49963
intro 49964
mp 49386 49387 49965
intro 49966
intro 49967
mp 49250 5350 5350
intro 49969
intro 49970
mp 49252 5350 49971
intro 49972
dne 49973
mp 49250 49968 49974
intro 49975
mp 49221 5350 5350
intro 49977
intro 49978
mp 49252 5350 49979
intro 49980
dne 49981
mp 49221 49976 49982
intro 49983
mp 49253 49984 5350
mp 49352 5350 49985
intro 49986
gen 49987
mp 49255 5350 49988
intro 49989
dne 49990
mp 49325 5350 49991
intro 49992
gen 49993
mp 49258 49298 49994
intro 49995
dne 49996
intro 49997
mp 709 5350 5350
intro 49999
intro 50000
mp 1013 5350 50001
intro 50002
dne 50003
mp 709 49998 50004
intro 50005
mp 1011 5350 5350
intro 50007
intro 50008
mp 1013 5350 50009
intro 50010
dne 50011
mp 1011 50006 50012
intro 50013
mp 1014 5350 5350
intro 50015
intro 50016
mp 1016 5350 50017
intro 50018
dne 50019
mp 1014 50014 50020
intro 50021
mp 1016 5350 48965
intro 50023
dne 50024
mp 770 50022 50025
intro 50026
mp 1017 50027 5350
mp 49233 5350 50028
intro 50029
gen 50030
mp 1019 5350 50031
intro 50032
dne 50033
mp 49206 5350 50034
intro 50035
gen 50036
mp 1022 5350 50037
intro 50038
dne 50039
intro 50040
gen 50041
gen 50042
mp 1064 49179 50043
intro 50044
* 313 549
s 50046
= 7 50047
imp 50048 89
all 50049
imp 50050 89
* 1 50047
+ 50052 5
= 720 50053
imp 50054 89
all 50055
imp 50056 89
imp 50057 89
imp 50051 50058
imp 50059 89
imp 50060 89
all 50061
imp 983 89
all 50063
imp 50064 89
= 829 348
imp 50066 89
all 50067
imp 50068 89
imp 50069 89
imp 337 50070
imp 50071 89
imp 50072 89
all 50073
imp 50074 89
all 50075
spec 365 542 5350
spec 50076 394 50077
spec 50065 5 50078
= 184 50047
imp 50080 89
all 50081
imp 50082 89
+ 50052 17
= 720 50084
imp 50085 89
all 50086
imp 50087 89
imp 50088 89
imp 50083 50089
imp 50090 89
* 591 720
s 50092
= 7 50093
imp 50094 89
all 50095
imp 50096 89
* 1 50093
+ 50098 5
= 800 50099
imp 50100 89
all 50101
imp 50102 89
imp 50103 89
imp 50097 50104
imp 50105 89
* 591 542
s 50107
= 184 50108
imp 50109 89
all 50110
imp 50111 89
* 1 50108
+ 50113 17
= 549 50114
imp 50115 89
all 50116
imp 50117 89
imp 50118 89
imp 50112 50119
imp 50120 89
= 7 50108
imp 50122 89
all 50123
imp 50124 89
+ 50113 5
= 549 50126
imp 50127 89
all 50128
imp 50129 89
imp 50130 89
imp 50125 50131
imp 50132 89
imp 50133 119
imp 50121 50134
* 593 549
s 50136
= 184 50137
imp 50138 89
all 50139
imp 50140 89
* 1 50137
+ 50142 17
= 720 50143
imp 50144 89
all 50145
imp 50146 89
imp 50147 89
imp 50141 50148
imp 50149 89
= 7 50137
imp 50151 89
all 50152
imp 50153 89
+ 50142 5
= 720 50155
imp 50156 89
all 50157
imp 50158 89
imp 50159 89
imp 50154 50160
imp 50161 89
imp 50162 119
imp 50150 50163
all 50164
* 313 720
s 50166
= 184 50167
imp 50168 89
all 50169
imp 50170 89
* 1 50167
+ 50172 17
= 800 50173
imp 50174 89
all 50175
imp 50176 89
imp 50177 89
imp 50171 50178
imp 50179 89
= 7 50167
imp 50181 89
all 50182
imp 50183 89
+ 50172 5
= 800 50185
imp 50186 89
all 50187
imp 50188 89
imp 50189 89
imp 50184 50190
imp 50191 89
imp 50192 119
imp 50180 50193
all 50194
all 50195
= 829 492
imp 50197 89
all 50198
imp 50199 89
imp 50200 89
imp 490 50201
imp 50202 89
= 829 647
imp 50204 89
all 50205
imp 50206 89
imp 50207 89
imp 646 50208
imp 50209 89
imp 50210 119
imp 50203 50211
all 50212
all 50213
all 50214
spec 660 394 5350
spec 50215 142 50216
spec 50196 17 50217
spec 50165 1 50218
spec 50135 5 50219
imp 50106 50133
imp 2060 50221
imp 713 49575
all 50223
spec 50224 17 5350
spec 50222 1 50225
mp 2239 50226 5350
mp 50060 50227 5350
mp 48689 50220 50228
mp 48853 50229 5350
subst 50106 1 5 50230 5350
mp 50091 5350 50231
intro 50232
gen 50233
mp 50062 50079 50234
intro 50235
dne 50236
intro 50237
intro 50238
intro 50239
gen 50240
gen 50241
gen 50242
gen 50243
gen 50244
gen 50245
gen 50246
mp 1008 50045 50247
intro 50248
= 51 763
imp 50250 89
all 50251
imp 50252 89
imp 50253 89
imp 761 50254
imp 50255 89
= 51 348
imp 50257 89
all 50258
imp 50259 89
imp 50260 89
imp 337 50261
imp 50262 89
= 51 787
imp 50264 89
all 50265
imp 50266 89
imp 50267 89
imp 785 50268
imp 50269 89
imp 50263 50270
imp 953 50271
all 50272
all 50273
imp 50256 89
imp 50274 50275
imp 50276 89
imp 50277 89
imp 50256 50278
imp 50279 89
imp 50280 89
all 50281
imp 50282 89
spec 966 51 5350
s 24199
= 755 50285
imp 50286 89
all 50287
imp 50288 89
* 1 50285
+ 50290 51
= 51 50291
imp 50292 89
all 50293
imp 50294 89
imp 50295 89
imp 50289 50296
imp 50297 89
* 183 51
s 50299
= 7 50300
imp 50301 89
all 50302
imp 50303 89
* 1 50300
+ 50305 5
= 51 50306
imp 50307 89
all 50308
imp 50309 89
imp 50310 89
imp 50304 50311
imp 50312 89
* 779 51
s 50314
= 778 50315
imp 50316 89
all 50317
imp 50318 89
* 1 50315
+ 50320 776
= 51 50321
imp 50322 89
all 50323
imp 50324 89
imp 50325 89
imp 50319 50326
imp 50327 89
imp 50313 50328
imp 953 50329
all 50330
all 50331
imp 50298 89
imp 50332 50333
imp 50334 89
imp 50335 89
imp 50298 50336
imp 50337 89
spec 50281 51 5350
+ 754 0
= 50340 50285
spec 50287 0 5350
= 50340 1
+ 51 51
= 1 50285
= 50285 1
= 1 50344
= 50344 1
+ 51 0
s 50349
= 50350 208
refl 50350
law 50352
subst 50351 50349 51 42790 50353
addS 51 0
law 50355
subst 50348 50350 754 50354 50356
refl 50344
law 50358
subst 50347 50344 754 50357 50359
= 50285 208
refl 50285
law 50362
subst 50361 24199 51 24494 50363
subst 50346 754 50344 50360 50364
subst 50345 50285 50344 50365 50363
+ 50344 0
add0 50344
law 50368
= 50340 15799
refl 50340
law 50371
subst 50370 754 50344 50360 50372
subst 50343 50367 50344 50369 50373
subst 50343 50344 50285 50366 50374
mp 50341 50342 50375
intro 50376
mp 50289 5350 50377
* 0 50285
+ 50379 51
= 51 50380
spec 50293 0 5350
= 1 50380
= 50380 1
+ 0 51
spec 3 51 5350
= 50380 33794
= 50379 1
* 0 50344
spec 49 50344 5350
= 50379 48
refl 50379
law 50392
subst 50391 50285 50344 50365 50393
subst 50388 50389 0 50390 50394
refl 50380
law 50396
subst 50387 50379 0 50395 50397
subst 50384 50385 51 50386 50398
subst 50383 50380 51 50399 50397
mp 50381 50382 50400
intro 50401
mp 50295 50378 50402
intro 50403
mp 50298 5350 50404
imp 112 33782
imp 21740 50406
spec 46517 0 46518
spec 50407 5 50408
mp 953 50409 5350
mp 33877 50410 33882
mp 42939 46514 50411
intro 50412
dne 50413
intro 50414
intro 50415
gen 50416
gen 50417
mp 50332 5350 50418
mp 50298 50419 50404
intro 50420
mp 50335 50405 50421
intro 50422
mp 50338 50339 50423
intro 50424
mp 50283 50284 50425
intro 50426
mp 968 50249 50427
intro 50428
imp 219 89
spec 589 1 5350
spec 588 5 50431
mp 50430 50432 5350
mp 201 5350 50433
intro 50434
dne 50435
intro 50436
gen 50437
gen 50438
mp 949 50429 50439
intro 50440
= 39837 37613
imp 50442 89
all 50443
imp 50444 89
spec 941 0 5350
+ 1 38342
= 50447 50447
spec 50443 0 5350
refl 50447
law 50450
mp 50448 50449 50451
intro 50452
mp 50445 50446 50453
intro 50454
gen 50455
gen 50456
mp 945 50441 50457
intro 50458
mp 751 5350 5350
intro 50460
intro 50461
mp 928 5350 50462
intro 50463
dne 50464
mp 750 50465 5350
intro 50466
intro 50467
gen 50468
gen 50469
gen 50470
mp 934 50459 50471
intro 50472
imp 393 298
imp 259 50474
all 50475
+ 34042 1
= 50477 5
imp 50478 89
all 50479
imp 50480 89
imp 50481 89
imp 50476 50482
imp 50483 89
imp 50484 89
imp 259 50485
imp 50486 89
imp 50487 89
all 50488
+ 1338 1
= 50490 5
imp 50491 89
all 50492
imp 50493 89
imp 50494 89
imp 301 50495
imp 50496 89
imp 50497 89
imp 259 50498
imp 50499 89
imp 50500 89
all 50501
imp 50502 89
spec 311 128 5350
spec 50503 5 50504
imp 983 355
imp 1123 50506
all 50507
all 50508
imp 50509 89
imp 1179 50510
imp 50511 89
imp 50512 89
all 50513
imp 50514 89
imp 50515 89
all 50516
imp 50517 89
imp 729 680
imp 713 50519
all 50520
all 50521
imp 50522 89
all 50523
imp 42180 298
imp 259 50525
all 50526
imp 983 680
imp 1123 50528
all 50529
all 50530
imp 50531 89
all 50532
imp 50533 89
imp 11084 50534
imp 50527 50535
imp 259 50536
imp 49574 680
imp 541 50538
all 50539
all 50540
imp 50541 89
all 50542
imp 50543 89
imp 12534 50544
imp 301 50545
imp 259 50546
all 50547
= 771 551
imp 50549 89
all 50550
imp 50551 89
imp 50552 89
imp 548 50553
imp 50554 89
imp 50555 680
imp 541 50556
all 50557
all 50558
imp 50559 89
all 50560
imp 50561 89
imp 46713 50562
imp 301 50563
imp 259 50564
all 50565
all 50566
spec 693 142 5350
spec 50567 127 50568
spec 50548 17 50569
spec 50537 1 50570
mp 259 50571 5350
mp 50476 50572 5350
= 1797 34042
imp 50574 89
all 50575
imp 50576 89
= 1205 1338
imp 50578 89
all 50579
imp 50580 89
imp 50494 11084
imp 50581 50582
imp 123 12534
imp 34041 50584
all 50585
spec 140 142 5350
spec 50586 33186 50587
spec 50583 1 50588
= 33186 33186
spec 50575 5 5350
refl 33186
law 50592
mp 50590 50591 50593
intro 50594
mp 50577 50589 50595
mp 50481 50596 5350
mp 13486 50573 50597
imp 49574 355
imp 868 50599
all 50600
all 50601
imp 50602 89
imp 35327 50603
imp 50604 89
imp 50605 89
all 50606
imp 50607 89
imp 50608 89
all 50609
imp 50610 89
= 592 49137
imp 50612 89
all 50613
imp 50614 89
* 1 49137
+ 50616 142
= 5 50617
imp 50618 89
all 50619
imp 50620 89
imp 50621 89
imp 50615 50622
imp 50623 89
= 142 49239
imp 50625 89
all 50626
imp 50627 89
imp 50628 89
imp 49237 50629
imp 50630 89
= 127 49239
imp 50632 89
all 50633
imp 50634 89
imp 50635 89
imp 49237 50636
imp 50637 89
imp 50631 50638
imp 1123 50639
all 50640
all 50641
imp 50642 89
imp 50624 50643
imp 50644 89
imp 50645 89
all 50646
imp 42180 446
imp 259 50648
all 50649
imp 38094 527
imp 259 50651
all 50652
* 872 142
s 50654
= 184 50655
imp 50656 89
all 50657
imp 50658 89
* 1 50655
+ 50660 17
= 5 50661
imp 50662 89
all 50663
imp 50664 89
imp 50665 89
imp 50659 50666
imp 50667 89
= 394 551
imp 50669 89
all 50670
imp 50671 89
imp 50672 89
imp 548 50673
imp 50674 89
imp 50675 565
imp 868 50676
all 50677
all 50678
imp 50679 89
imp 50668 50680
imp 50681 89
imp 50682 89
all 50683
imp 50684 89
imp 294 50685
imp 50653 50686
imp 523 50687
imp 294 398
imp 259 50689
all 50690
= 5 48846
imp 50692 89
all 50693
imp 50694 89
imp 50695 89
imp 48845 50696
imp 50697 89
= 542 722
imp 50699 89
all 50700
imp 50701 89
imp 50702 89
imp 719 50703
imp 50704 89
= 127 722
imp 50706 89
all 50707
imp 50708 89
imp 50709 89
imp 719 50710
imp 50711 89
imp 50705 50712
imp 541 50713
all 50714
all 50715
imp 50716 89
imp 50698 50717
imp 50718 89
imp 50719 89
all 50720
imp 50721 89
imp 393 50722
imp 50691 50723
imp 389 50724
all 50725
spec 581 1 5350
spec 580 5 50727
spec 50726 127 50728
spec 50688 17 50729
mp 255 50730 5350
mp 50650 50731 5350
= 50490 17
imp 50733 89
all 50734
imp 50735 89
= 128 1338
imp 50737 89
all 50738
imp 50739 89
= 143 42287
imp 50741 89
all 50742
imp 50743 89
+ 42287 1
= 50745 5
imp 50746 89
all 50747
imp 50748 89
imp 50749 665
imp 50744 50750
spec 36405 34042 36406
spec 50751 5 50752
= 40330 34042
spec 50738 394 5350
spec 41224 394 41225
mp 50754 50755 50756
intro 50757
mp 50740 50753 50758
mp 50736 50759 5350
mp 132 50732 50760
= 1569 1488
imp 50762 89
all 50763
imp 50764 89
+ 1493 542
= 17 50766
imp 50767 89
all 50768
imp 50769 89
imp 50770 89
imp 50765 50771
imp 50772 89
imp 49597 355
imp 1483 50774
all 50775
all 50776
imp 50777 89
imp 50773 50778
imp 50779 89
imp 50780 89
all 50781
imp 50782 89
imp 50783 89
all 50784
imp 50785 89
spec 50784 1 5350
imp 983 50638
imp 1123 50788
all 50789
all 50790
imp 50791 89
imp 50624 50792
imp 50793 89
spec 50606 17 5350
mp 50624 5350 5350
= 394 49510
imp 50797 89
all 50798
imp 50799 89
imp 50800 89
imp 49508 50801
imp 50802 89
= 142 49510
imp 50804 89
all 50805
imp 50806 89
imp 50807 89
imp 49508 50808
imp 50809 89
imp 50803 50810
imp 34085 50811
= 394 722
imp 50813 89
all 50814
imp 50815 89
imp 50816 89
imp 719 50817
imp 50818 89
imp 50705 50819
imp 1483 50820
all 50821
spec 50822 5 5350
spec 50812 1 50823
mp 1123 50824 5350
* 313 800
s 50826
= 7 50827
imp 50828 89
all 50829
imp 50830 89
* 1 50827
+ 50832 5
= 829 50833
imp 50834 89
all 50835
imp 50836 89
imp 50837 89
imp 50831 50838
imp 50839 89
imp 50840 50803
imp 34085 50841
imp 49597 50705
imp 1483 50843
all 50844
spec 50845 5 5350
spec 50842 1 50846
mp 1123 50847 5350
mp 983 50848 5350
mp 50631 50825 50849
intro 50850
intro 50851
gen 50852
gen 50853
mp 50791 50796 50854
intro 50855
mp 50794 50795 50856
intro 50857
mp 50608 50787 50858
intro 50859
intro 50860
mp 50642 5350 5350
intro 50862
intro 50863
mp 50644 5350 50864
intro 50865
dne 50866
mp 50642 50861 50867
intro 50868
intro 50796
intro 50870
mp 50644 5350 50871
intro 50872
dne 50873
mp 50624 50869 50874
intro 50875
mp 50645 50876 5350
mp 50786 5350 50877
intro 50878
gen 50879
mp 50647 50761 50880
intro 50881
dne 50882
mp 50611 5350 50883
intro 50884
gen 50885
mp 50524 50598 50886
intro 50887
dne 50888
intro 50889
mp 50481 5350 5350
intro 50891
intro 50892
mp 50483 5350 50893
intro 50894
dne 50895
mp 50481 50890 50896
intro 50897
mp 50476 5350 5350
intro 50899
intro 50900
mp 50483 5350 50901
intro 50902
dne 50903
mp 50476 50898 50904
intro 50905
mp 50484 5350 5350
intro 50907
intro 50908
mp 50486 5350 50909
intro 50910
dne 50911
mp 50484 50906 50912
intro 50913
mp 259 5350 5350
intro 50915
intro 50916
mp 50486 5350 50917
intro 50918
dne 50919
mp 259 50914 50920
intro 50921
mp 50487 50922 5350
mp 50518 5350 50923
intro 50924
gen 50925
mp 50489 50505 50926
intro 50927
dne 50928
gen 50929
gen 50930
gen 50931
gen 50932
mp 746 50473 50933
intro 50934
imp 729 50638
imp 2806 50936
all 50937
all 50938
imp 50939 89
all 50940
imp 50941 89
imp 294 50942
all 50943
spec 50943 5 5350
mp 33740 50945 33927
intro 50946
= 184 591
imp 50948 89
all 50949
imp 50950 89
imp 50951 50936
all 50952
all 50953
imp 50954 89
all 50955
imp 50956 89
imp 453 50957
imp 50943 50958
all 50959
imp 953 681
all 50961
all 50962
imp 50963 89
all 50964
imp 50965 89
imp 33877 50966
ind 50943
= 0 348
imp 50969 89
all 50970
imp 50971 89
imp 50972 89
imp 337 50973
imp 50974 89
imp 49246 50975
imp 953 50976
all 50977
all 50978
spec 50964 0 5350
mp 50979 50980 50418
intro 50981
intro 50982
mp 50967 50968 50983
mp 294 5350 5350
imp 983 565
imp 35901 50986
all 50987
all 50988
imp 50989 89
all 50990
imp 50991 89
imp 49517 89
all 50993
imp 729 89
all 50995
imp 50996 89
= 800 348
imp 50998 89
all 50999
imp 51000 89
imp 51001 89
imp 337 51002
imp 51003 89
imp 51004 89
all 51005
imp 51006 89
all 51007
spec 365 394 5350
spec 51008 142 51009
spec 50997 5 51010
imp 49574 50712
imp 1027 51012
all 51013
all 51014
imp 51015 89
all 51016
imp 51017 89
* 591 394
s 51019
= 184 51020
imp 51021 89
all 51022
imp 51023 89
* 1 51020
+ 51025 17
= 5 51026
imp 51027 89
all 51028
imp 51029 89
imp 51030 89
imp 51024 51031
imp 51032 89
imp 50819 50712
imp 713 51034
all 51035
all 51036
imp 51037 89
imp 51033 51038
imp 51039 89
imp 51040 89
all 51041
imp 42180 2873
imp 259 51043
all 51044
* 593 542
s 51046
= 184 51047
imp 51048 89
all 51049
imp 51050 89
* 1 51047
+ 51052 17
= 5 51053
imp 51054 89
all 51055
imp 51056 89
imp 51057 89
imp 51051 51058
imp 51059 89
= 542 976
imp 51061 89
all 51062
imp 51063 89
imp 51064 89
imp 974 51065
imp 51066 89
= 127 976
imp 51068 89
all 51069
imp 51070 89
imp 51071 89
imp 974 51072
imp 51073 89
imp 51067 51074
imp 1123 51075
all 51076
all 51077
imp 51078 89
imp 51060 51079
imp 51080 89
imp 51081 89
all 51082
imp 51083 89
imp 42180 51084
imp 51045 51085
imp 1795 51086
imp 294 3754
imp 259 51088
all 51089
= 5 50084
imp 51091 89
all 51092
imp 51093 89
imp 51094 89
imp 50083 51095
imp 51096 89
= 549 49567
imp 51098 89
all 51099
imp 51100 89
imp 51101 89
imp 49565 51102
imp 51103 89
= 127 49567
imp 51105 89
all 51106
imp 51107 89
imp 51108 89
imp 49565 51109
imp 51110 89
imp 51104 51111
imp 541 51112
all 51113
all 51114
imp 51115 89
imp 51097 51116
imp 51117 89
imp 51118 89
all 51119
imp 51120 89
imp 38094 51121
imp 51090 51122
imp 3987 51123
all 51124
= 720 551
imp 51126 89
all 51127
imp 51128 89
imp 51129 89
imp 548 51130
imp 51131 89
imp 51132 565
imp 541 51133
all 51134
all 51135
imp 51136 89
imp 537 51137
imp 51138 89
imp 51139 89
all 51140
imp 51141 89
imp 294 51142
imp 530 51143
imp 523 51144
all 51145
all 51146
spec 581 5 5350
spec 51147 127 51148
spec 51125 17 51149
spec 51087 1 51150
mp 389 51151 5350
imp 47056 2873
imp 259 51153
spec 51154 1 5350
mp 259 51155 5350
imp 13486 123
imp 25307 51157
spec 140 1 5350
spec 139 127 51159
spec 51158 394 51160
mp 393 51161 5350
mp 1717 51162 5350
mp 38094 51156 51163
intro 51164
intro 51165
gen 51166
mp 401 51152 51167
= 5915 142
imp 51169 89
all 51170
imp 51171 89
imp 46713 123
imp 49714 51173
spec 139 542 51159
spec 51174 127 51175
* 591 549
s 51177
= 7 51178
imp 51179 89
all 51180
imp 51181 89
* 1 51178
+ 51183 5
= 720 51184
imp 51185 89
all 51186
imp 51187 89
imp 51188 89
imp 51182 51189
imp 51190 89
imp 51191 13522
imp 983 12500
all 51193
= 8 829
imp 51195 89
all 51196
imp 51197 89
imp 50072 51198
all 51199
all 51200
spec 586 542 5350
spec 51201 394 51202
spec 51194 17 51203
spec 51192 1 51204
mp 49517 51205 5350
mp 47056 51176 51206
mp 51172 51207 5350
mp 393 51168 51208
imp 49597 51074
imp 36014 51210
all 51211
all 51212
imp 51213 89
all 51214
imp 51215 89
spec 51214 1 5350
= 5 394
imp 51218 89
= 542 50185
imp 51220 89
all 51221
imp 51222 89
imp 51223 89
imp 50184 51224
imp 51225 89
= 142 50185
imp 51227 89
all 51228
imp 51229 89
imp 51230 89
imp 50184 51231
imp 51232 89
imp 51226 51233
imp 34037 51234
= 394 49567
imp 51236 89
all 51237
imp 51238 89
imp 51239 89
imp 49565 51240
imp 51241 89
imp 51104 51242
imp 868 51243
all 51244
spec 51245 5 5350
spec 51235 1 51246
mp 713 51247 5350
* 313 829
s 51249
= 7 51250
imp 51251 89
all 51252
imp 51253 89
* 1 51250
+ 51255 5
= 771 51256
imp 51257 89
all 51258
imp 51259 89
imp 51260 89
imp 51254 51261
imp 51262 89
imp 51263 51226
imp 34037 51264
imp 49621 51104
imp 868 51266
all 51267
spec 51268 5 5350
spec 51265 1 51269
mp 713 51270 5350
mp 49574 51271 5350
mp 50819 51248 51272
intro 51273
spec 49716 394 49717
spec 49723 394 49724
mp 1027 51276 5350
mp 25354 51275 51277
mp 51219 51278 5350
mp 713 51274 51279
mp 50712 5350 51280
intro 51281
* 6 720
s 51283
= 184 51284
imp 51285 89
all 51286
imp 51287 89
* 1 51284
+ 51289 17
= 142 51290
imp 51291 89
all 51292
imp 51293 89
imp 51294 89
imp 51288 51295
imp 51296 89
subst 2592 5 394 5350 16401
* 872 800
s 51299
= 7 51300
imp 51301 89
all 51302
imp 51303 89
* 1 51300
+ 51305 5
= 829 51306
imp 51307 89
all 51308
imp 51309 89
imp 51310 89
imp 51304 51311
imp 51312 89
* 1197 720
s 51314
= 7 51315
imp 51316 89
all 51317
imp 51318 89
* 1 51315
+ 51320 5
= 142 51321
imp 51322 89
all 51323
imp 51324 89
imp 51325 89
imp 51319 51326
imp 51327 89
= 592 51300
imp 51329 89
all 51330
imp 51331 89
+ 51305 142
= 829 51333
imp 51334 89
all 51335
imp 51336 89
imp 51337 89
imp 51332 51338
imp 51339 89
* 1197 829
s 51341
= 799 51342
imp 51343 89
all 51344
imp 51345 89
* 1 51342
+ 51347 394
= 771 51348
imp 51349 89
all 51350
imp 51351 89
imp 51352 89
imp 51346 51353
imp 51354 89
= 7 51342
imp 51356 89
all 51357
imp 51358 89
+ 51347 5
= 771 51360
imp 51361 89
all 51362
imp 51363 89
imp 51364 89
imp 51359 51365
imp 51366 89
imp 51367 27775
imp 51355 51368
* 837 771
s 51370
= 184 51371
imp 51372 89
all 51373
imp 51374 89
* 1 51371
+ 51376 17
= 1257 51377
imp 51378 89
all 51379
imp 51380 89
imp 51381 89
imp 51375 51382
imp 51383 89
= 7 51371
imp 51385 89
all 51386
imp 51387 89
+ 51376 5
= 1257 51389
imp 51390 89
all 51391
imp 51392 89
imp 51393 89
imp 51388 51394
imp 51395 89
imp 51396 119
imp 51384 51397
all 51398
* 313 1257
s 51400
= 184 51401
imp 51402 89
all 51403
imp 51404 89
* 1 51401
+ 51406 17
= 1220 51407
imp 51408 89
all 51409
imp 51410 89
imp 51411 89
imp 51405 51412
imp 51413 89
= 7 51401
imp 51415 89
all 51416
imp 51417 89
+ 51406 5
= 1220 51419
imp 51420 89
all 51421
imp 51422 89
imp 51423 89
imp 51418 51424
imp 51425 89
imp 51426 119
imp 51414 51427
all 51428
all 51429
= 1249 492
imp 51431 89
all 51432
imp 51433 89
imp 51434 89
imp 490 51435
imp 51436 89
= 1249 647
imp 51438 89
all 51439
imp 51440 89
imp 51441 89
imp 646 51442
imp 51443 89
imp 51444 119
imp 51437 51445
all 51446
all 51447
all 51448
spec 660 800 5350
spec 51449 720 51450
spec 51430 394 51451
spec 51399 127 51452
spec 51369 1 51453
mp 51340 51454 5350
mp 51313 51455 5350
subst 51328 127 1 51456 5350
intro 51457
* 6 829
s 51459
= 184 51460
imp 51461 89
all 51462
imp 51463 89
* 1 51460
+ 51465 17
= 771 51466
imp 51467 89
all 51468
imp 51469 89
imp 51470 89
imp 51464 51471
imp 51472 89
subst 3755 394 5 51298 24885
subst 51473 5 394 51474 5350
mp 51313 51458 51475
subst 51297 394 5 51298 51476
mp 50712 5350 51477
intro 51478
mp 51219 51282 51479
intro 51480
dne 51481
intro 51482
intro 51483
gen 51484
gen 51485
mp 51015 51217 51486
intro 51487
intro 51488
mp 51037 5350 5350
intro 51490
intro 51491
mp 51039 5350 51492
intro 51493
dne 51494
mp 51037 51489 51495
intro 51496
mp 51033 5350 5350
intro 51498
intro 51499
mp 51039 5350 51500
intro 51501
dne 51502
mp 51033 51497 51503
intro 51504
mp 51040 51505 5350
mp 51216 5350 51506
intro 51507
gen 51508
mp 51042 51209 51509
intro 51510
dne 51511
mp 51018 5350 51512
intro 51513
gen 51514
mp 50994 51011 51515
intro 51516
dne 51517
mp 50992 5350 51518
intro 51519
gen 51520
mp 50941 50985 51521
intro 51522
dne 51523
intro 51524
imp 201 123
imp 33904 51526
spec 139 208 51159
spec 51527 17 51528
spec 117 1 5350
mp 117 51529 51530
mp 453 51531 5350
mp 294 51525 51532
intro 51533
intro 51534
gen 51535
mp 50960 50984 51536
mp 50944 50947 51537
intro 51538
intro 51539
intro 51540
gen 51541
gen 51542
gen 51543
gen 51544
mp 694 50935 51545
intro 51546
+ 500 5
= 51548 394
imp 51549 89
all 51550
imp 51551 89
imp 51552 89
imp 646 51553
imp 51554 89
+ 500 17
= 51556 394
imp 51557 89
all 51558
imp 51559 89
imp 51560 89
imp 490 51561
imp 51562 89
= 695 51020
imp 51564 89
all 51565
imp 51566 89
* 51020 1
+ 51568 127
= 51569 542
imp 51570 89
all 51571
imp 51572 89
imp 51573 89
imp 51567 51574
imp 51575 89
= 7 51020
imp 51577 89
all 51578
imp 51579 89
+ 51568 5
= 51581 542
imp 51582 89
all 51583
imp 51584 89
imp 51585 89
imp 51580 51586
imp 51587 89
imp 51588 2763
imp 51576 51589
* 51047 1
+ 51591 17
= 51592 549
imp 51593 89
all 51594
imp 51595 89
imp 51596 89
imp 51051 51597
imp 51598 89
= 7 51047
imp 51600 89
all 51601
imp 51602 89
+ 51591 5
= 51604 549
imp 51605 89
all 51606
imp 51607 89
imp 51608 89
imp 51603 51609
imp 51610 89
imp 51611 119
imp 51599 51612
all 51613
= 617 720
imp 51615 89
all 51616
imp 51617 89
imp 51618 89
imp 616 51619
imp 51620 89
= 319 720
imp 51622 89
all 51623
imp 51624 89
imp 51625 89
imp 317 51626
imp 51627 89
imp 51628 119
imp 51621 51629
all 51630
all 51631
spec 636 142 5350
spec 51632 332 51633
spec 51614 5 51634
spec 51590 1 51635
+ 51025 5
= 542 51637
imp 51638 89
all 51639
imp 51640 89
imp 51641 89
imp 51580 51642
imp 51643 89
imp 51644 51588
* 544 1
+ 51646 5
= 51647 549
imp 51648 89
all 51649
imp 51650 89
imp 51651 89
imp 548 51652
imp 51653 89
imp 558 51654
all 51655
= 720 348
imp 51657 89
all 51658
imp 51659 89
imp 51660 89
imp 337 51661
imp 51662 89
= 339 720
imp 51664 89
all 51665
imp 51666 89
imp 51667 89
imp 337 51668
imp 51669 89
imp 51663 51670
all 51671
all 51672
spec 641 142 5350
spec 51673 127 51674
spec 51656 17 51675
spec 51645 5 51676
mp 499 51677 5350
mp 51563 51636 51678
spec 51645 1 51676
mp 654 51680 5350
mp 51555 51679 51681
intro 51682
intro 51683
gen 51684
gen 51685
gen 51686
gen 51687
gen 51688
mp 661 51547 51689
intro 51690
mp 337 5350 5350
intro 51692
intro 51693
mp 354 5350 51694
intro 51695
dne 51696
mp 337 5350 51697
mp 352 5350 5350
intro 51699
intro 51700
mp 354 5350 51701
intro 51702
dne 51703
spec 51558 1 5350
* 458 5
+ 51706 17
= 51707 1
subst 3085 142 348 5350 38211
= 51707 42
= 500 491
spec 66 333 5350
spec 51711 1 51712
refl 339
law 51714
subst 51710 338 347 51713 51715
subst 51708 348 142 51709 51716
mp 340 51705 51717
intro 51718
mp 51560 5350 51719
intro 51720
gen 51721
mp 351 51704 51722
intro 51723
dne 51724
mp 343 51698 51725
intro 51726
intro 51727
gen 51728
gen 51729
gen 51730
gen 51731
mp 642 51691 51732
intro 51733
imp 603 89
all 51735
+ 598 17
= 599 51737
= 33196 40544
imp 51739 47432
spec 38204 17 38205
spec 51740 598 51741
+ 36113 142
= 51743 1
+ 43262 127
+ 36113 127
= 51745 51746
= 695 593
imp 51748 89
all 51749
imp 51750 89
+ 1127 127
= 51752 542
+ 43262 142
= 51754 542
imp 51755 219
imp 51753 51756
imp 4884 51757
+ 873 142
= 51759 549
+ 44538 394
= 51761 549
imp 51762 219
imp 51760 51763
imp 42009 51764
all 51765
= 1569 837
imp 51767 89
all 51768
imp 51769 89
+ 1487 394
= 51771 720
+ 44217 17
= 51773 720
imp 51774 219
imp 51772 51775
imp 51770 51776
all 51777
all 51778
+ 838 127
= 51780 800
* 837 1
+ 51782 17
= 51783 800
imp 51784 219
imp 51781 51785
imp 42510 51786
all 51787
all 51788
all 51789
all 38135
spec 611 394 5350
spec 51791 142 51792
spec 51790 17 51793
spec 51779 127 51794
spec 51766 1 51795
spec 51758 5 51796
mp 51751 51797 5350
mp 603 51798 5350
mp 600 51799 5350
mp 123 36317 51800
= 51743 542
= 51745 542
imp 51803 294
imp 51802 51804
imp 40620 51805
+ 873 394
= 51807 549
+ 44538 142
= 51809 549
imp 51810 219
imp 51808 51811
imp 40706 51812
all 51813
+ 1487 542
= 51815 720
imp 51816 51775
imp 42421 51817
all 51818
all 51819
spec 51790 127 51793
spec 51820 17 51821
spec 51814 5 51822
spec 51806 1 51823
mp 597 51824 5350
mp 600 51825 5350
mp 603 51826 5350
mp 219 51801 51827
subst 2592 5 1 51828 16401
subst 2969 1 5 51829 24371
refl 51737
law 51831
subst 51747 5 1 51830 51832
= 1 51752
refl 602
law 51835
subst 51834 602 394 5350 51836
subst 48059 602 51737 51833 51837
subst 51744 394 51737 51838 5350
mp 51738 51742 51839
mp 42169 5350 51840
intro 51841
gen 51842
mp 51736 5350 51843
intro 51844
dne 51845
mp 37 5350 51846
intro 51847
gen 51848
mp 620 5350 51849
intro 51850
dne 51851
intro 51852
mp 628 5350 5350
intro 51854
intro 51855
mp 630 5350 51856
intro 51857
dne 51858
mp 628 51853 51859
intro 51860
mp 317 5350 5350
intro 51862
intro 51863
mp 630 5350 51864
intro 51865
dne 51866
mp 317 51861 51867
intro 51868
mp 631 51869 5350
intro 51870
mp 621 5350 5350
intro 51872
intro 51873
mp 623 5350 51874
intro 51875
dne 51876
mp 621 51871 51877
intro 51878
intro 39700
intro 51880
mp 623 5350 51881
intro 51882
dne 51883
mp 616 51879 51884
intro 51885
mp 624 51886 5350
intro 51887
intro 51888
gen 51889
gen 51890
gen 51891
gen 51892
mp 637 51734 51893
intro 51894
s 51743
+ 51896 1
= 51897 51743
imp 51898 89
all 51899
imp 51900 89
spec 196 599 5350
+ 51752 1
= 51903 51743
imp 51904 89
all 51905
imp 51906 89
= 51897 51752
imp 51908 89
all 51909
imp 51910 89
+ 43996 394
s 51912
+ 51913 1
+ 43993 142
= 51914 51915
imp 51916 89
all 51917
imp 51918 89
+ 51915 1
= 51920 5
imp 51921 89
all 51922
imp 51923 89
= 51914 5
imp 51925 89
all 51926
imp 51927 89
imp 51924 51928
imp 51919 51929
* 1197 142
+ 51931 542
s 51932
+ 51933 1
= 51934 17
imp 51935 89
all 51936
imp 51937 89
= 51934 5
imp 51939 89
all 51940
imp 51941 89
imp 123 51942
imp 51938 51943
all 51944
s 599
spec 140 51946 5350
spec 51945 602 51947
spec 51930 599 51948
+ 36113 593
+ 51950 1
= 51951 51752
imp 51952 89
all 51953
imp 51954 89
= 51897 51950
imp 51956 89
all 51957
imp 51958 89
+ 43996 872
= 51914 51960
imp 51961 89
all 51962
imp 51963 89
+ 51960 1
= 51965 5
imp 51966 89
all 51967
imp 51968 89
imp 51969 51928
imp 51964 51970
+ 598 591
spec 51945 51972 51947
spec 51971 602 51973
+ 36113 591
+ 51975 1
= 51976 51950
imp 51977 89
all 51978
imp 51979 89
= 51897 51975
imp 51981 89
all 51982
imp 51983 89
+ 43996 593
= 51914 51985
imp 51986 89
all 51987
imp 51988 89
+ 51985 1
= 51990 5
imp 51991 89
all 51992
imp 51993 89
imp 51994 51928
imp 51989 51995
+ 598 313
spec 51945 51997 51947
spec 51996 51972 51998
= 51946 51997
= 51896 1
imp 52001 51928
spec 125 51946 5350
spec 52002 51997 52003
= 1 51975
addS 598 127
law 52006
refl 51997
law 52008
subst 52005 51997 51946 52007 52009
mp 52000 52004 52010
mp 51984 51999 52011
+ 36113 1
= 52013 36113
imp 52014 89
all 52015
imp 52016 89
+ 43996 1
= 52018 43996
imp 52019 89
all 52020
imp 52021 89
+ 43996 5
= 51990 52023
imp 52024 89
all 52025
imp 52026 89
imp 34182 52027
imp 52022 52028
+ 51931 1
= 52030 51931
imp 52031 89
all 52032
imp 52033 89
+ 51931 17
+ 52035 1
+ 51931 5
= 52036 52037
imp 52038 89
all 52039
imp 52040 89
imp 123 52041
imp 52034 52042
all 52043
+ 49887 1
= 52045 127
imp 52046 89
all 52047
imp 52048 89
+ 49887 17
+ 52050 1
= 52051 150
imp 52052 89
all 52053
imp 52054 89
imp 123 52055
imp 52049 52056
all 52057
all 52058
spec 159 598 5350
spec 52059 598 52060
spec 52044 313 52061
spec 52029 591 52062
spec 107 598 5350
mp 52017 52063 52064
mp 597 52065 5350
mp 51980 52012 52066
mp 51959 51974 52067
+ 1127 1
= 52069 51752
imp 52070 89
all 52071
imp 52072 89
= 51951 1127
imp 52074 89
all 52075
imp 52076 89
= 51965 43993
imp 52078 89
all 52079
imp 52080 89
+ 43993 1
= 52082 5
imp 52083 89
all 52084
imp 52085 89
imp 52086 51969
imp 52081 52087
+ 51931 1197
+ 52089 1
= 52090 17
imp 52091 89
all 52092
imp 52093 89
= 52090 5
imp 52095 89
all 52096
imp 52097 89
imp 123 52098
imp 52094 52099
all 52100
spec 140 51972 5350
spec 52101 601 52102
spec 52088 602 52103
* 593 183
+ 52105 1
= 52106 1127
imp 52107 89
all 52108
imp 52109 89
= 51951 52105
imp 52111 89
all 52112
imp 52113 89
* 872 313
= 51965 52115
imp 52116 89
all 52117
imp 52118 89
+ 52115 1
= 52120 5
imp 52121 89
all 52122
imp 52123 89
imp 52124 51969
imp 52119 52125
* 591 6
spec 52101 52127 52102
spec 52126 601 52128
= 51972 52127
= 51950 1
imp 52131 51969
spec 125 51972 5350
spec 52132 52127 52133
= 1 52105
mulS 591 5
law 52136
refl 52127
law 52138
subst 52135 52127 51972 52137 52139
mp 52130 52134 52140
mp 52114 52129 52141
= 52120 873
imp 52143 89
all 52144
imp 52145 89
imp 33782 52146
imp 48890 52147
= 1198 1197
imp 52149 89
all 52150
imp 52151 89
+ 43265 1
= 52153 1487
imp 52154 89
all 52155
imp 52156 89
imp 123 52157
imp 52152 52158
all 52159
* 837 17
+ 52161 1
= 52162 163
imp 52163 89
all 52164
imp 52165 89
imp 123 52166
imp 24309 52167
all 52168
all 52169
spec 172 591 5350
spec 52170 591 52171
spec 52160 6 52172
spec 52148 1 52173
mp 48886 52174 48924
mp 201 52175 5350
mp 52110 52142 52176
mp 52077 52104 52177
= 602 602
spec 52071 17 5350
mp 52179 52180 51836
intro 52181
mp 52073 52178 52182
mp 51955 52068 52183
mp 51911 51949 52184
= 602 599
= 51752 1
imp 52187 51924
spec 125 602 5350
spec 52188 599 52189
= 1 51743
refl 599
law 52192
subst 52191 599 394 5350 52193
subst 52187 394 599 52194 5350
mp 52186 52190 52195
mp 51907 52185 52196
mp 51901 51902 52197
intro 52198
mp 201 52199 50433
intro 52200
dne 52201
intro 52202
intro 52203
intro 52204
gen 52205
gen 52206
gen 52207
gen 52208
gen 52209
gen 52210
mp 612 51895 52211
intro 52212
imp 2969 89
spec 225 1 5350
spec 224 5 52215
mp 219 52216 39409
imp 2763 136
spec 125 5 5350
spec 52218 1 52219
subst 2969 1 5 5350 24371
mp 119 52220 52221
mp 123 5350 52222
intro 52223
mp 52214 52217 52224
intro 52225
gen 52226
gen 52227
mp 590 52213 52228
intro 52229
+ 5 347
= 52231 142
spec 25305 347 5350
* 5 458
+ 17 52234
= 52235 1
spec 19894 347 19895
subst 52236 348 142 51709 52237
mp 52232 52233 52238
intro 52239
mp 25307 5350 52240
intro 52241
gen 52242
mp 351 51704 52243
intro 52244
dne 52245
intro 52246
gen 52247
gen 52248
gen 52249
gen 52250
mp 587 52230 52251
intro 52252
s 38159
* 52254 1
* 51020 17
s 52256
= 52255 52257
imp 52258 89
all 52259
imp 52260 89
imp 2715 52261
all 52262
imp 52263 89
all 52264
imp 219 398
imp 259 52266
all 52267
* 6 542
s 52269
* 52270 1
* 49504 17
s 52272
= 52271 52273
imp 52274 89
all 52275
imp 52276 89
imp 453 52277
all 52278
imp 52279 89
all 52280
imp 52281 89
imp 52268 52282
imp 389 52283
spec 472 17 5350
spec 52284 5 52285
mp 523 52286 5350
mp 530 52287 5350
+ 51025 127
= 5 52289
imp 52290 89
all 52291
imp 52292 89
imp 52293 89
imp 51567 52294
imp 52295 89
imp 729 50712
imp 713 52297
all 52298
all 52299
imp 52300 89
imp 52296 52301
imp 52302 89
imp 52303 89
all 52304
imp 52305 89
s 51706
* 457 394
+ 52308 17
* 52307 52309
+ 394 52310
= 52311 492
imp 52312 89
all 52313
imp 52314 89
imp 52315 89
imp 490 52316
imp 52317 89
* 51047 127
s 52319
* 51046 549
+ 52321 142
* 52320 52322
+ 549 52323
= 52324 551
imp 52325 89
all 52326
imp 52327 89
imp 52328 89
imp 548 52329
imp 52330 89
imp 558 52331
imp 541 52332
all 52333
all 52334
imp 52335 89
imp 52318 52336
imp 52337 89
s 338
* 332 142
+ 52340 5
* 52339 52341
+ 142 52342
spec 52304 52343 5350
= 25 457
imp 52345 89
all 52346
imp 52347 89
imp 136 49722
spec 190 5 5350
spec 52349 332 52350
= 143 457
imp 52352 89
all 52353
imp 52354 89
imp 13486 136
imp 38090 52356
spec 33913 127 33914
spec 52357 332 52358
mp 33946 52359 5350
+ 49409 1
= 52361 457
imp 52362 89
all 52363
imp 52364 89
= 143 49409
imp 52366 89
all 52367
imp 52368 89
* 51 394
= 1797 52370
imp 52371 89
all 52372
imp 52373 89
+ 52370 1
= 52375 5
imp 52376 89
all 52377
imp 52378 89
imp 52379 13486
imp 52374 52380
spec 34187 44017 34188
spec 52381 332 52382
= 127 44017
spec 39283 44017 39284
= 1 49409
spec 56 127 5350
refl 44017
law 52388
subst 52386 44017 127 52387 52389
mp 52384 52385 52390
mp 52369 52383 52391
= 52375 598
imp 52393 89
all 52394
imp 52395 89
imp 13486 52396
imp 3585 52397
= 246 593
imp 52399 89
all 52400
imp 52401 89
+ 27492 1
= 52403 1127
imp 52404 89
all 52405
imp 52406 89
imp 123 52407
imp 52402 52408
all 52409
= 52403 163
imp 52411 89
all 52412
imp 52413 89
imp 123 52414
imp 523 52415
all 52416
all 52417
spec 172 51 5350
spec 52418 183 52419
spec 52410 127 52420
spec 52398 127 52421
mp 21735 52422 48518
spec 107 127 5350
mp 25274 52423 52424
mp 52365 52392 52425
mp 52355 52360 52426
mp 52348 52351 52427
mp 490 5350 52428
* 1 52341
+ 52430 142
* 52431 333
+ 52432 5
= 52343 52433
spec 52313 52431 5350
s 500
* 52436 52309
+ 394 52437
* 1 52309
+ 52439 394
* 52440 458
+ 52441 17
= 52438 52442
s 51568
* 51019 542
+ 52445 5
* 52444 52446
+ 542 52447
* 1 52446
+ 52449 542
* 52450 51020
+ 52451 5
= 52448 52452
all 52453
s 51591
* 51046 17
+ 52456 5
* 52455 52457
+ 17 52458
* 1 52457
+ 52460 17
* 52461 51047
+ 52462 5
= 52459 52463
all 52464
all 52465
spec 485 332 5350
spec 52466 142 52467
spec 52454 5 52468
spec 52443 1 52469
mp 52434 52435 52470
intro 52471
mp 52315 52429 52472
intro 52473
mp 52318 5350 52474
= 51646 52323
imp 52476 89
all 52477
imp 52478 89
* 50047 1
= 52480 5
imp 52481 89
all 52482
imp 52483 89
= 27033 50084
imp 52485 89
all 52486
imp 52487 89
imp 52488 89
imp 50083 52489
imp 52490 89
imp 52484 52491
imp 50091 52492
+ 52445 127
* 52257 52494
= 184 50093
imp 52496 89
all 52497
imp 52498 89
+ 50098 17
= 800 52500
imp 52501 89
all 52502
imp 52503 89
imp 52504 89
imp 52499 52505
imp 52506 89
* 50093 1
= 52508 5
imp 52509 89
all 52510
imp 52511 89
= 19516 52500
imp 52513 89
all 52514
imp 52515 89
imp 52516 89
imp 52499 52517
imp 52518 89
imp 52512 52519
imp 52507 52520
all 52521
= 184 50827
imp 52523 89
all 52524
imp 52525 89
+ 50832 17
= 829 52527
imp 52528 89
all 52529
imp 52530 89
imp 52531 89
imp 52526 52532
imp 52533 89
* 50827 1
= 52535 5
imp 52536 89
all 52537
imp 52538 89
+ 829 5
= 52540 52527
imp 52541 89
all 52542
imp 52543 89
imp 52544 89
imp 52526 52545
imp 52546 89
imp 52539 52547
imp 52534 52548
all 52549
all 52550
= 771 492
imp 52552 89
all 52553
imp 52554 89
imp 52555 89
imp 490 52556
imp 52557 89
= 19732 492
imp 52559 89
all 52560
imp 52561 89
imp 52562 89
imp 490 52563
imp 52564 89
imp 504 52565
imp 52558 52566
all 52567
all 52568
all 52569
spec 518 542 5350
spec 52570 394 52571
spec 52551 5 52572
spec 52522 1 52573
spec 52493 52495 52574
mp 558 52575 5350
= 51646 52320
imp 52577 89
all 52578
imp 52579 89
* 872 549
s 52581
* 52582 142
s 52583
= 52480 52584
imp 52585 89
all 52586
imp 52587 89
* 52584 5
= 52480 52589
imp 52590 89
all 52591
imp 52592 89
imp 52588 52593
= 52508 17
imp 52595 89
all 52596
imp 52597 89
= 52508 69
imp 52599 89
all 52600
imp 52601 89
imp 52598 52602
all 52603
spec 279 52254 5350
spec 52604 52257 52605
spec 52594 52494 52606
* 6 549
s 52608
* 52609 1
= 52610 52584
imp 52611 89
all 52612
imp 52613 89
imp 11079 52614
spec 52615 5 5350
mp 541 52616 5350
mp 52580 52607 52617
mp 52479 52576 52618
intro 52619
intro 52620
gen 52621
gen 52622
mp 52335 52475 52623
intro 52624
mp 52338 52344 52625
intro 52626
mp 52306 5350 52627
intro 52628
gen 52629
mp 52265 52288 52630
intro 52631
dne 52632
intro 52633
intro 52634
intro 52635
gen 52636
gen 52637
gen 52638
gen 52639
mp 582 52253 52640
intro 52641
mp 490 5350 5350
intro 52643
intro 52644
mp 498 5350 52645
intro 52646
dne 52647
mp 490 5350 52648
mp 496 5350 5350
intro 52650
intro 52651
mp 498 5350 52652
intro 52653
dne 52654
= 34090 52289
imp 52656 89
all 52657
imp 52658 89
= 51568 17
imp 52660 89
all 52661
+ 51052 142
= 1718 52663
imp 52664 89
all 52665
imp 52666 89
* 8 51020
+ 52668 127
= 34090 52669
spec 52665 8 5350
* 18 51047
+ 52672 142
= 40544 52673
* 5 51020
+ 52675 127
subst 3220 542 52676 5350 13571
* 17 51047
+ 52678 142
+ 52679 1
= 52680 52673
* 51047 5
= 1 52682
refl 51568
law 52684
subst 52683 51568 17 5350 52685
subst 2573 17 51568 52686 16505
+ 52679 52682
= 52688 1
* 1 36686
+ 19873 127
+ 44761 52691
+ 5 52692
+ 19892 52693
+ 52690 52694
+ 1 52695
= 1 52673
= 52673 1
+ 44761 19873
+ 5 52699
+ 19892 52700
+ 52690 52701
+ 1 52702
+ 52703 127
+ 44780 18315
+ 17 52705
+ 14194 52706
+ 45928 52707
+ 5 52708
+ 52709 142
= 52710 1
+ 52702 127
+ 1 52712
+ 52708 142
+ 5 52714
= 52715 8
= 52714 1
+ 52701 127
+ 52690 52718
+ 52707 142
+ 45928 52720
+ 45928 1
= 52721 52722
= 52720 1
+ 52700 127
+ 19892 52725
+ 52706 142
+ 14194 52727
= 52728 40410
= 52727 1
+ 52699 127
+ 5 52731
+ 52705 142
+ 17 52733
= 52734 25
+ 52705 1
+ 44780 40449
= 52736 52737
+ 44912 5
+ 52739 1
+ 44912 8
= 52740 52741
all 52742
spec 23 44761 5350
spec 52743 19873 52744
spec 52738 127 52745
refl 52732
law 52747
subst 52735 52731 52692 52746 52748
+ 52706 1
+ 17 52736
= 52750 52751
spec 35581 52699 35582
spec 52752 127 52753
subst 52730 52732 52693 52749 52754
refl 52726
law 52756
subst 52729 52725 52693 52755 52757
+ 52707 1
+ 14194 52750
= 52759 52760
spec 40539 52700 40540
spec 52761 127 52762
subst 52724 52726 52694 52758 52763
refl 52719
law 52765
subst 52723 52718 52694 52764 52766
+ 52708 1
+ 45928 52759
= 52768 52769
+ 45934 5
+ 52771 1
+ 45934 8
= 52772 52773
all 52774
spec 23 52690 5350
spec 52775 52701 52776
spec 52770 127 52777
subst 52717 52719 52695 52767 52778
refl 52713
law 52780
subst 52716 52712 52695 52779 52781
+ 52709 1
+ 5 52768
= 52783 52784
spec 23 1 5350
spec 22 52702 52786
spec 52785 127 52787
subst 52711 52713 52696 52782 52788
= 52673 33196
= 52672 1
+ 36686 394
+ 51 52792
* 13 52793
+ 36746 542
+ 51 52795
* 19885 52796
= 52797 1
+ 52690 19892
+ 1 52799
+ 52800 52700
+ 45928 14194
+ 5 52802
+ 52803 52706
= 52804 1
+ 52799 52700
+ 1 52806
+ 52802 52706
+ 5 52808
= 52809 8
+ 52802 1
+ 45928 40410
= 52811 52812
spec 52775 19892 52776
spec 52813 52700 52814
refl 52807
law 52816
subst 52810 52806 52702 52815 52817
+ 52803 1
+ 5 52811
= 52819 52820
spec 22 52799 52786
spec 52821 52700 52822
subst 52805 52807 52703 52818 52823
* 1 52793
* 5 52793
+ 52825 52826
* 5 52796
* 17 52796
+ 52828 52829
= 52830 1
+ 52800 52826
+ 52803 52829
= 52833 52819
= 52829 1
* 5 52792
+ 24201 52836
* 17 52795
+ 24202 52838
= 52839 1
+ 5 52836
+ 17 52838
= 52842 25
+ 36746 1
* 17 52844
+ 44780 70
= 52845 52846
spec 45878 36686 45879
spec 52847 394 52848
refl 52841
law 52850
subst 52843 52836 52699 52849 52851
+ 1 52838
= 52839 52853
refl 52837
law 52855
subst 52854 24201 5 46939 52856
subst 52840 52841 52700 52852 52857
* 17 246
+ 24202 70
= 52859 52860
spec 45878 51 45879
spec 52861 52792 52862
subst 52835 52837 52700 52858 52863
refl 52832
law 52865
subst 52834 52826 52700 52864 52866
+ 1 52829
= 52830 52868
= 52828 1
* 1 52792
+ 52 52871
* 5 52795
+ 24201 52873
= 52874 1
+ 1 52871
+ 5 52873
= 52877 8
* 5 52844
+ 45928 59
= 52879 52880
spec 73 36686 35808
spec 52881 394 52882
refl 52876
law 52884
subst 52878 52871 52799 52883 52885
+ 1 52873
= 52874 52887
refl 52872
law 52889
subst 52888 52 1 35816 52890
subst 52875 52876 52800 52886 52891
spec 35823 52792 35824
subst 52870 52872 52800 52892 52893
refl 52827
law 52895
subst 52869 52825 52800 52894 52896
subst 52831 52832 52801 52867 52897
spec 19888 52793 19890
subst 52798 52827 52801 52898 52899
subst 52798 52801 52703 52824 52900
* 13 51020
* 19885 51047
= 52903 19886
= 51047 1
+ 52792 51
+ 52795 51
= 52907 1
+ 36686 15720
+ 36746 246
+ 51 52844
= 52910 52911
+ 44782 8
+ 44782 1
+ 5 52914
= 52913 52915
all 52916
spec 34 36686 5350
spec 52917 51 52918
spec 52912 394 52919
+ 36686 15749
+ 36746 15753
= 52922 52844
refl 52921
law 52924
subst 52923 15749 15720 15752 52925
+ 52795 1
+ 36746 1205
= 52927 52928
+ 44782 5
+ 52930 1
= 52931 52913
all 52932
spec 23 36686 5350
spec 52933 394 52934
spec 52929 51 52935
subst 52908 52921 52909 52926 52936
subst 52908 52909 52793 52920 52937
s 52792
= 1 52907
+ 52792 0
s 52941
+ 52795 0
s 52943
= 52944 208
add0 52792
law 52946
refl 52942
law 52948
subst 52945 52941 52792 52947 52949
addS 52792 0
law 52951
subst 52908 52942 52939 52950 52952
refl 52906
law 52954
subst 52940 52906 52939 52953 52955
= 51047 208
= 51046 1
* 35734 394
* 15720 542
= 52960 1
+ 394 36686
spec 15750 36686 15751
+ 52370 36686
+ 16168 36746
+ 1 36746
= 52965 52966
spec 56 394 5350
refl 52964
law 52969
subst 52967 52370 394 52968 52970
= 45885 45887
spec 35725 142 35726
spec 52972 394 52973
subst 52961 52964 52962 52971 52974
subst 52961 52962 52792 52963 52975
= 51046 38809
= 593 1
= 1 15749
= 15749 1
s 43008
= 15757 208
add0 142
law 52983
refl 52981
law 52985
subst 52982 43008 142 52984 52986
addS 142 0
law 52988
subst 52980 52981 591 52987 52989
refl 35570
law 52991
subst 52979 35570 591 52990 52992
subst 52978 35570 35734 35751 52993
refl 51019
law 52995
subst 52977 591 35734 52994 52996
subst 52958 52959 52792 52976 52997
refl 51020
law 52999
subst 52957 51019 52792 52998 53000
subst 52905 52939 52906 52956 53001
subst 52905 52906 52793 52938 53002
refl 52902
law 53004
subst 52904 51020 52793 53003 53005
= 52672 51052
refl 52668
law 53008
subst 53007 8 13 19896 53009
subst 52791 52902 52794 53006 53010
subst 52791 52794 52703 52901 53011
refl 52669
law 53013
subst 52790 52668 52703 53012 53014
subst 52698 52704 52696 52789 53015
subst 52697 52669 52696 53016 53014
+ 52693 52800
+ 18315 142
+ 44780 53019
+ 17 53020
+ 53021 52803
= 53022 1
+ 19892 52692
+ 52690 53024
+ 1 53025
+ 5 53026
+ 14194 53020
+ 45928 53028
+ 5 53029
+ 17 53030
= 53031 1
+ 5 53025
+ 1 53033
+ 17 53029
+ 5 53035
= 53036 8
= 53035 1
+ 5 53024
+ 52690 53039
+ 17 53028
+ 45928 53041
= 53042 52722
+ 17 40410
+ 14194 25
= 53044 53045
spec 35564 19892 35565
spec 53046 52692 53047
refl 53040
law 53049
subst 53043 53039 52694 53048 53050
+ 17 52722
+ 45928 25
= 53052 53053
spec 35564 52690 35565
spec 53054 53024 53055
subst 53038 53040 52695 53051 53056
refl 53034
law 53058
subst 53037 53033 52695 53057 53059
spec 35564 1 35565
spec 32 53025 53061
subst 53032 53034 52696 53060 53062
+ 52692 52800
+ 5 53064
+ 53020 52803
+ 17 53066
= 53067 25
= 53066 1
+ 19892 52691
+ 52690 53070
+ 1 53071
+ 44761 53072
+ 14194 53019
+ 45928 53074
+ 5 53075
+ 44780 53076
= 53077 1
+ 44761 53071
+ 1 53079
+ 44780 53075
+ 5 53081
= 53082 8
= 53081 1
+ 44761 53070
+ 52690 53085
+ 44780 53074
+ 45928 53087
= 53088 52722
+ 44780 40410
+ 44780 1
+ 14194 53091
= 53090 53092
+ 44912 1
+ 5 53094
= 52741 53095
all 53096
spec 34 44761 5350
spec 53097 19892 53098
spec 53093 52691 53099
refl 53086
law 53101
subst 53089 53085 53024 53100 53102
+ 44780 52722
+ 45928 53091
= 53104 53105
spec 53097 52690 53098
spec 53106 53070 53107
subst 53084 53086 53025 53103 53108
refl 53080
law 53110
subst 53083 53079 53025 53109 53111
+ 44780 8
+ 5 53091
= 53113 53114
spec 53097 1 53098
spec 53115 53071 53116
subst 53078 53080 53026 53112 53117
+ 52691 52800
+ 44761 53119
+ 53019 52803
+ 44780 53121
= 53122 53091
= 53121 1
+ 52690 39977
+ 1 53125
+ 19873 53126
+ 45928 39979
+ 5 53128
+ 18315 53129
= 53130 1
+ 19873 53125
+ 1 53132
+ 18315 53128
+ 5 53134
= 53135 8
= 53134 1
+ 19873 39977
+ 52690 53138
+ 18315 39979
+ 45928 53140
= 53141 52722
+ 18315 40410
+ 14194 40449
= 53143 53144
+ 5 44116
= 40570 53146
all 53147
spec 34 19873 5350
spec 53148 19892 53149
spec 53145 127 53150
refl 53139
law 53152
subst 53142 53138 53070 53151 53153
+ 18315 52722
+ 45928 40449
= 53155 53156
spec 53148 52690 53149
spec 53157 39977 53158
subst 53137 53139 53071 53154 53159
refl 53133
law 53161
subst 53136 53132 53071 53160 53162
+ 18315 8
+ 5 40449
= 53164 53165
spec 53148 1 53149
spec 53166 53125 53167
subst 53131 53133 53072 53163 53168
+ 127 52800
+ 19873 53170
+ 142 52803
+ 18315 53172
= 53173 40449
= 53172 1
+ 127 52799
+ 1 53176
+ 142 52802
+ 5 53178
= 53179 8
= 53178 1
+ 52690 40015
+ 45928 40417
= 53183 52722
refl 53182
law 53185
subst 53184 40015 39977 40016 53186
+ 142 52722
+ 45928 143
= 53188 53189
spec 35628 52690 35629
spec 53190 19892 53191
subst 53181 53182 53125 53187 53192
refl 53177
law 53194
subst 53180 53176 53125 53193 53195
spec 35628 1 35629
spec 35741 52799 53197
subst 53175 53177 53126 53196 53198
refl 53171
law 53200
subst 53174 53170 53126 53199 53201
+ 53019 1
+ 18315 143
= 53203 53204
spec 40572 127 40573
spec 53205 52800 53206
subst 53124 53171 53127 53202 53207
subst 53124 53127 53072 53169 53208
refl 53120
law 53210
subst 53123 53119 53072 53209 53211
+ 53020 1
+ 44780 53203
= 53213 53214
spec 52743 52691 52744
spec 53215 52800 53216
subst 53069 53120 53073 53212 53217
subst 53069 53073 53026 53118 53218
refl 53065
law 53220
subst 53068 53064 53026 53219 53221
+ 53021 1
+ 17 53213
= 53223 53224
spec 35581 52692 35582
spec 53225 52800 53226
subst 53023 53065 53027 53222 53227
subst 53023 53027 52696 53063 53228
+ 52693 51568
+ 53021 52682
= 53231 53223
= 52682 1
* 52793 1
* 52796 5
= 53235 1
* 52792 1
+ 55 53237
* 52795 5
+ 756 53239
= 53240 1
+ 1 53237
+ 5 53239
= 53243 8
= 53239 1
+ 36947 2373
* 36746 5
+ 53247 2469
= 53248 1
+ 52690 2373
+ 45928 2469
= 53251 52722
refl 53250
law 53253
subst 53252 2373 19892 39948 53254
= 53248 39429
= 53247 1
* 142 19892
* 394 14194
= 53259 1
* 18335 394
* 19873 1
* 5 2373
= 53262 53263
spec 85 142 34537
spec 53264 394 53265
* 2656 394
* 2371 542
= 53268 38809
refl 53267
law 53270
subst 53269 2656 18335 35693 53271
= 1 53268
spec 37110 1 37111
spec 36932 394 53274
subst 53273 53267 53258 53275 53271
subst 53260 53267 53261 53272 53276
subst 53260 53261 52690 53266 53277
* 394 2469
= 53279 2373
refl 36948
law 53281
subst 53280 2373 19892 39948 53282
spec 46099 1 46100
subst 53257 36948 53258 53283 53284
subst 53257 53258 52690 53278 53285
refl 53246
law 53287
subst 53256 36947 52690 53286 53288
subst 53249 53250 52799 53255 53289
* 52795 1
+ 46097 2471
= 53291 53292
* 52930 1
+ 46123 59
= 53294 53295
all 53296
spec 80 36686 5350
spec 53297 394 53298
spec 53293 1 53299
subst 53245 53246 52799 53290 53300
refl 53242
law 53302
subst 53244 53237 52799 53301 53303
+ 1 53239
= 53240 53305
refl 53238
law 53307
subst 53306 55 1 27851 53308
subst 53241 53242 52800 53304 53309
* 52796 1
+ 55 53291
= 53311 53312
spec 35725 52792 35726
spec 53313 1 53314
subst 53236 53238 52800 53310 53315
= 52682 64
subst 53317 51020 52793 53003 52685
subst 53233 53234 52800 53316 53318
refl 53230
law 53320
subst 53232 51568 52800 53319 53321
+ 1 52682
= 52688 53323
= 52679 1
= 52679 33196
= 52678 1
= 52678 70
refl 52675
law 53329
subst 53328 51020 52793 53003 53330
subst 53327 52826 52700 52864 53331
refl 52676
law 53333
subst 53326 52675 52700 53332 53334
subst 53325 52725 52693 52755 53335
+ 52676 51568
refl 53337
law 53338
subst 53324 52676 52693 53336 53339
subst 52689 53230 53018 53322 53340
subst 52689 53018 52696 53229 53341
subst 52689 52696 52669 53017 53342
subst 52681 51568 17 52687 53343
subst 52674 52676 542 52677 53344
mp 52670 52671 53345
intro 53346
mp 52667 5350 53347
intro 53348
gen 53349
mp 52662 5350 53350
intro 53351
dne 53352
mp 52659 5350 53353
intro 53354
gen 53355
mp 495 52655 53356
intro 53357
dne 53358
mp 509 52649 53359
intro 53360
intro 53361
intro 53362
gen 53363
gen 53364
gen 53365
gen 53366
gen 53367
mp 519 52642 53368
intro 53369
* 696 2748
+ 127 53371
= 53372 1
* 127 127
* 17 53374
* 1 53375
+ 17 2893
+ 5 53377
+ 53376 53378
+ 37000 53379
+ 34522 53380
+ 64 53381
* 5 2748
+ 53383 127
* 53384 591
+ 53385 17
= 1 53386
= 53386 1
+ 53376 53377
+ 37000 53389
+ 34522 53390
+ 64 53391
+ 53392 5
* 142 142
* 127 53394
* 5 53395
+ 127 36219
+ 53396 53397
+ 36903 53398
+ 44791 53399
+ 33128 53400
+ 53401 17
= 53402 1
+ 53391 5
+ 64 53404
+ 53400 17
+ 33128 53406
= 53407 45470
= 53406 1
+ 53390 5
+ 34522 53410
+ 53399 17
+ 44791 53412
= 53413 44819
= 53412 1
+ 53389 5
+ 37000 53416
+ 53398 17
+ 36903 53418
+ 36903 1
= 53419 53420
= 53418 1
+ 53377 5
+ 53376 53423
+ 53397 17
+ 53396 53425
+ 53396 1
= 53426 53427
= 53425 1
+ 5 2893
+ 17 53430
+ 127 25
+ 17 128
= 53432 53433
spec 35742 5 35743
spec 53434 2893 53435
+ 17 45448
+ 36219 17
+ 127 53438
= 53439 128
spec 39920 5 39921
refl 53437
law 53442
subst 53440 45448 53430 53441 53443
+ 53397 1
+ 127 39918
= 53445 53446
spec 35760 2893 35761
spec 53447 5 53448
subst 53429 53437 53431 53444 53449
subst 53429 53431 53378 53436 53450
refl 53424
law 53452
subst 53428 53423 53378 53451 53453
+ 53398 1
+ 53396 53445
= 53455 53456
* 394 394
* 142 53458
* 17 53459
+ 53460 5
+ 53461 1
+ 53460 8
= 53462 53463
all 53464
spec 23 53376 5350
spec 53465 53377 53466
spec 53457 5 53467
subst 53422 53424 53379 53454 53468
refl 53417
law 53470
subst 53421 53416 53379 53469 53471
+ 53399 1
+ 36903 53455
= 53473 53474
* 17 36686
+ 53476 5
+ 53477 1
+ 53476 8
= 53478 53479
all 53480
spec 23 37000 5350
spec 53481 53389 53482
spec 53475 5 53483
subst 53415 53417 53380 53472 53484
refl 53411
law 53486
subst 53414 53410 53380 53485 53487
+ 53400 1
+ 44791 53473
= 53489 53490
spec 45192 53390 45193
spec 53491 5 53492
subst 53409 53411 53381 53488 53493
refl 53405
law 53495
subst 53408 53404 53381 53494 53496
+ 53401 1
+ 33128 53489
= 53498 53499
spec 46351 53391 46352
spec 53500 5 53501
subst 53403 53405 53382 53497 53502
= 53386 42
= 53385 1
+ 37000 17
+ 64 53506
* 53507 33837
+ 36903 127
+ 33128 53509
* 53510 35734
= 53511 1
+ 64 34522
+ 53513 53390
+ 33128 44791
+ 53515 1
+ 33128 44819
= 53516 53517
spec 46351 34522 46352
spec 53518 53390 53519
* 64 33837
* 53506 33837
+ 53521 53522
* 33128 35734
* 53509 35734
+ 53524 53525
= 53526 1
+ 53513 53522
+ 53515 53525
= 53529 53516
= 53525 1
+ 37000 53376
+ 53532 53377
+ 36903 53396
+ 53534 1
+ 36903 53427
= 53535 53536
spec 53481 53376 53482
spec 53537 53377 53538
* 37000 33837
* 17 33837
+ 53540 53541
* 36903 35734
* 127 35734
+ 53543 53544
= 53545 1
+ 53532 53541
+ 53534 53544
= 53548 53535
= 53544 1
+ 24202 2893
* 127 51
+ 53552 36219
= 53553 39919
refl 53551
law 53555
subst 53554 24202 17 36458 53556
* 127 246
+ 53552 268
= 53558 53559
* 142 8
+ 2654 2656
= 53561 53562
all 53563
spec 74 17 5350
spec 53564 51 53565
spec 53560 127 53566
subst 53550 53551 53377 53557 53567
refl 53547
law 53569
subst 53549 53541 53377 53568 53570
+ 1 53544
= 53545 53572
= 53543 1
* 37000 51
* 37000 127
+ 53575 53576
* 36903 51
* 36903 142
+ 53578 53579
= 53580 1
+ 37000 53576
+ 36903 53579
= 53583 53420
= 53579 1
* 2893 127
* 1 53586
* 36219 142
* 5 53588
= 53589 59
spec 37063 127 37064
refl 53587
law 53592
subst 53590 53586 53375 53591 53593
* 36903 1
* 5 37061
= 53595 53596
spec 85 2893 34537
spec 53597 127 53598
subst 53585 53587 53376 53594 53599
refl 53582
law 53601
subst 53584 53576 53376 53600 53602
+ 1 53579
= 53580 53604
spec 53 37000 5350
refl 53577
law 53607
subst 53605 53575 37000 53606 53608
subst 53581 53582 53532 53603 53609
* 36903 246
+ 53578 53595
= 53611 53612
* 53476 8
* 53476 5
* 53476 1
+ 53615 53616
= 53614 53617
all 53618
spec 74 37000 5350
spec 53619 51 53620
spec 53613 127 53621
subst 53574 53577 53532 53610 53622
refl 53542
law 53624
subst 53573 53540 53532 53623 53625
subst 53546 53547 53533 53571 53626
* 53509 1
+ 53595 268
= 53628 53629
* 53477 1
+ 53616 59
= 53631 53632
all 53633
spec 80 37000 5350
spec 53634 17 53635
spec 53630 33837 53636
subst 53531 53542 53533 53627 53637
subst 53531 53533 53390 53539 53638
refl 53528
law 53640
subst 53530 53522 53390 53639 53641
+ 1 53525
= 53526 53643
= 53524 1
* 64 51
+ 53646 34548
* 33128 51
+ 53648 45406
= 53649 1
+ 64 34548
+ 33128 45406
= 53652 45470
refl 53651
law 53654
subst 53653 34548 34522 34553 53655
+ 1 45406
= 53649 53657
spec 53 64 5350
refl 53647
law 53660
subst 53658 53646 64 53659 53661
subst 53650 53651 53513 53656 53662
* 33128 246
+ 53648 34549
= 53664 53665
spec 46314 51 46315
spec 53666 127 53667
subst 53645 53647 53513 53663 53668
refl 53523
law 53670
subst 53644 53521 53513 53669 53671
subst 53527 53528 53514 53642 53672
* 53510 1
+ 34549 53628
= 53674 53675
spec 45452 53506 45453
spec 53676 33837 53677
subst 53512 53523 53514 53673 53678
subst 53512 53514 53392 53520 53679
* 53507 313
* 53510 591
= 53682 53674
= 591 1
= 1 35570
= 35570 1
s 37624
= 52981 208
refl 53687
law 53689
subst 53688 37624 127 37626 53690
addS 127 0
law 53692
subst 53686 53687 313 53691 53693
refl 35568
law 53695
subst 53685 35568 313 53694 53696
subst 53684 35568 33837 35573 53697
refl 53681
law 53699
subst 53683 313 33837 53698 53700
* 1 591
= 53385 53702
= 53384 1
+ 64 37000
+ 53705 17
+ 33128 36903
+ 53707 1
+ 33128 53420
= 53708 53709
spec 46351 37000 46352
spec 53710 17 53711
= 53384 40544
= 53383 1
* 1 53430
* 5 25
+ 33128 59
= 53716 53717
spec 73 5 35808
spec 53718 2893 53719
= 53383 59
= 2748 1
= 2748 42
refl 475
law 53724
subst 53723 378 2893 37009 53725
subst 53722 45448 53430 53441 53726
refl 478
law 53728
subst 53721 475 53430 53727 53729
subst 53714 53715 53705 53720 53730
refl 479
law 53732
subst 53713 478 53705 53731 53733
subst 53704 53706 53507 53712 53734
refl 480
law 53736
subst 53703 479 53507 53735 53737
subst 53505 53681 53508 53701 53738
subst 53505 53508 53392 53680 53739
refl 481
law 53741
subst 53504 480 53392 53740 53742
subst 53388 53393 53382 53503 53743
subst 53387 481 53382 53744 53742
+ 53376 53430
+ 37000 53746
+ 34522 53747
+ 64 53748
+ 17 53749
+ 17 36219
+ 53396 53751
+ 36903 53752
+ 44791 53753
+ 33128 53754
+ 127 53755
= 53756 1
+ 17 53748
+ 64 53758
+ 127 53754
+ 33128 53760
= 53761 45470
= 53760 1
+ 17 53747
+ 34522 53764
+ 127 53753
+ 44791 53766
= 53767 44819
= 53766 1
+ 17 53746
+ 37000 53770
+ 127 53752
+ 36903 53772
= 53773 53420
= 53772 1
+ 53376 53431
+ 127 53751
+ 53396 53777
= 53778 53427
refl 53776
law 53780
subst 53779 53431 53378 53436 53781
+ 127 53427
+ 53396 128
= 53783 53784
spec 35742 53376 35743
spec 53785 53430 53786
subst 53775 53776 53379 53782 53787
refl 53771
law 53789
subst 53774 53770 53379 53788 53790
+ 127 53420
+ 36903 128
= 53792 53793
spec 35742 37000 35743
spec 53794 53746 53795
subst 53769 53771 53380 53791 53796
refl 53765
law 53798
subst 53768 53764 53380 53797 53799
+ 127 44819
+ 44791 128
= 53801 53802
spec 35742 34522 35743
spec 53803 53747 53804
subst 53763 53765 53381 53800 53805
refl 53759
law 53807
subst 53762 53758 53381 53806 53808
+ 127 45470
+ 33128 128
= 53810 53811
spec 35742 64 35743
spec 53812 53748 53813
subst 53757 53759 53382 53809 53814
= 53372 128
= 53371 1
+ 1 33147
+ 51 53818
* 53819 53430
+ 5 18334
+ 51 53821
* 53822 53751
= 53823 1
+ 34522 53532
+ 64 53825
+ 53430 53826
+ 44791 53534
+ 33128 53828
+ 53751 53829
= 53830 1
+ 53376 2893
+ 37000 53832
+ 34522 53833
+ 64 53834
+ 5 53835
+ 53396 36219
+ 36903 53837
+ 44791 53838
+ 33128 53839
+ 17 53840
= 53841 1
+ 5 53834
+ 64 53843
+ 17 53839
+ 33128 53845
= 53846 45470
= 53845 1
+ 5 53833
+ 34522 53849
+ 17 53838
+ 44791 53851
= 53852 44819
= 53851 1
+ 5 53832
+ 37000 53855
+ 17 53837
+ 36903 53857
= 53858 53420
+ 17 53427
+ 53396 25
= 53860 53861
spec 35564 53376 35565
spec 53862 2893 53863
refl 53856
law 53865
subst 53859 53855 53746 53864 53866
+ 17 53420
+ 36903 25
= 53868 53869
spec 35564 37000 35565
spec 53870 53832 53871
subst 53854 53856 53747 53867 53872
refl 53850
law 53874
subst 53853 53849 53747 53873 53875
+ 17 44819
+ 44791 25
= 53877 53878
spec 35564 34522 35565
spec 53879 53833 53880
subst 53848 53850 53748 53876 53881
refl 53844
law 53883
subst 53847 53843 53748 53882 53884
+ 17 45470
+ 33128 25
= 53886 53887
spec 35564 64 35565
spec 53888 53834 53889
subst 53842 53844 53749 53885 53890
+ 2893 53826
+ 5 53892
+ 36219 53829
+ 17 53894
= 53895 25
= 53894 1
+ 2893 53825
+ 64 53898
+ 36219 53828
+ 33128 53900
= 53901 45470
= 53900 1
+ 2893 53532
+ 34522 53904
+ 36219 53534
+ 44791 53906
= 53907 44819
= 53906 1
+ 2893 53376
+ 37000 53910
+ 36219 53396
+ 36903 53912
= 53913 53420
spec 39920 53376 39921
refl 53911
law 53916
subst 53914 53910 53832 53915 53917
+ 36219 53420
+ 36903 39918
= 53919 53920
+ 36686 8
+ 36686 1
+ 5 53923
= 53922 53924
all 53925
spec 34 2893 5350
spec 53926 37000 53927
spec 53921 53376 53928
subst 53909 53911 53833 53918 53929
refl 53905
law 53931
subst 53908 53904 53833 53930 53932
+ 36219 44819
+ 44791 39918
= 53934 53935
spec 53926 34522 53927
spec 53936 53532 53937
subst 53903 53905 53834 53933 53938
refl 53899
law 53940
subst 53902 53898 53834 53939 53941
+ 36219 45470
+ 33128 39918
= 53943 53944
spec 53926 64 53927
spec 53945 53825 53946
subst 53897 53899 53835 53942 53947
refl 53893
law 53949
subst 53896 53892 53835 53948 53950
+ 53751 1
+ 17 39918
= 53952 53953
spec 35581 2893 35582
spec 53954 53826 53955
subst 53831 53893 53836 53951 53956
subst 53831 53836 53749 53891 53957
* 51 53430
* 53818 53430
+ 53959 53960
* 51 53751
* 53821 53751
+ 53962 53963
= 53964 1
+ 53430 53960
+ 53751 53963
= 53967 53952
= 53963 1
+ 34522 53376
+ 53705 53970
+ 44791 53396
+ 53707 53972
= 53973 1
+ 37000 53970
+ 64 53975
+ 36903 53972
+ 33128 53977
= 53978 45470
+ 36903 44819
+ 44791 53420
= 53980 53981
+ 53476 1
+ 5 53983
= 53479 53984
all 53985
spec 34 37000 5350
spec 53986 34522 53987
spec 53982 53376 53988
refl 53976
law 53990
subst 53979 53975 53825 53989 53991
spec 53710 53970 53711
subst 53974 53976 53826 53992 53993
* 33147 53430
+ 53715 53995
* 5 53751
* 18334 53751
+ 53997 53998
= 53999 1
+ 53705 53995
+ 53707 53998
= 54002 53708
= 53998 1
* 33147 2893
+ 34525 54005
* 18334 36219
+ 34526 54007
= 54008 1
+ 34522 54005
+ 44791 54007
= 54011 44819
= 54007 1
* 127 2893
* 1 54014
* 142 36219
* 5 54016
= 54017 59
= 54016 1
* 378 127
* 2747 142
= 54021 18335
refl 54020
law 54023
subst 54022 378 2893 37009 54024
= 1 54021
* 142 268
= 36987 54027
spec 36933 17 36934
spec 54028 127 54029
subst 54026 54020 54014 54030 54024
subst 54019 54020 53586 54025 54031
subst 54019 53586 53375 53591 54032
refl 54015
law 54034
subst 54018 54014 53375 54033 54035
spec 34536 2893 34538
subst 54013 54015 53376 54036 54037
refl 54010
law 54039
subst 54012 54005 53376 54038 54040
+ 1 54007
= 54008 54042
refl 54006
law 54044
subst 54043 34525 34522 34540 54045
subst 54009 54010 53970 54041 54046
* 18334 25
+ 34526 34534
= 54048 54049
* 2883 8
* 2883 5
* 2883 1
+ 54052 54053
= 54051 54054
all 54055
spec 74 33147 5350
spec 54056 5 54057
spec 54050 2893 54058
subst 54004 54006 53970 54047 54059
refl 54001
law 54061
subst 54003 53995 53970 54060 54062
+ 1 53998
= 53999 54064
refl 53996
law 54066
subst 54065 53715 53705 53720 54067
subst 54000 54001 53971 54063 54068
* 53821 1
+ 59 34534
= 54070 54071
spec 79 33147 19889
spec 54072 53430 54073
subst 53969 53996 53971 54069 54074
subst 53969 53971 53826 53994 54075
refl 53966
law 54077
subst 53968 53960 53826 54076 54078
+ 1 53963
= 53964 54080
= 53962 1
* 51 2893
+ 756 54083
* 51 36219
+ 27492 54085
= 54086 1
+ 5 54083
+ 17 54085
= 54089 25
spec 56 2893 5350
refl 54088
law 54092
subst 54090 54083 2893 54091 54093
+ 1 54085
= 54086 54095
refl 54084
law 54097
subst 54096 756 5 27857 54098
subst 54087 54088 53430 54094 54099
* 51 25
+ 27492 55
= 54101 54102
spec 45381 5 45382
spec 54103 2893 54104
subst 54082 54084 53430 54100 54105
refl 53961
law 54107
subst 54081 53959 53430 54106 54108
subst 53965 53966 53827 54079 54109
* 53822 1
+ 55 54070
= 54111 54112
spec 35725 53818 35726
spec 54113 53430 54114
subst 53824 53961 53827 54110 54115
subst 53824 53827 53749 53958 54116
* 53819 475
* 53822 2748
= 54119 54111
refl 54118
law 54121
subst 54120 475 53430 53727 54122
* 1 2748
= 53371 54124
= 696 1
+ 53818 51
+ 53821 51
= 54128 1
+ 51 33147
+ 1 54130
+ 5 246
= 54132 43798
spec 34 1 5350
spec 33 51 54134
spec 54133 33147 54135
+ 33147 51
+ 1 54137
+ 18334 51
+ 5 54139
= 54140 8
+ 18334 1
+ 1 18334
= 54142 54143
spec 15 33147 5350
spec 54144 51 54145
refl 54138
law 54147
subst 54141 54137 54130 54146 54148
+ 53821 1
+ 5 54142
= 54150 54151
spec 22 33147 52786
spec 54152 51 54153
subst 54129 54138 54131 54149 54154
subst 54129 54131 53819 54136 54155
s 53818
= 1 54128
+ 53818 0
s 54159
+ 53821 0
s 54161
= 54162 208
add0 53818
law 54164
refl 54160
law 54166
subst 54163 54159 53818 54165 54167
addS 53818 0
law 54169
subst 54129 54160 54157 54168 54170
refl 54127
law 54172
subst 54158 54127 54157 54171 54173
= 696 208
= 598 1
* 33837 1
* 35734 5
= 54178 1
+ 55 268
+ 756 2654
= 54181 1
+ 1 268
+ 5 2654
= 54184 8
refl 54183
law 54186
subst 54185 268 33147 34542 54187
+ 1 2654
= 54181 54189
refl 54180
law 54191
subst 54190 55 1 27851 54192
subst 54182 54183 53818 54188 54193
* 35734 1
+ 55 2656
= 54195 54196
spec 35725 127 35726
spec 54197 1 54198
subst 54179 54180 53818 54194 54199
= 598 64
refl 318
law 54202
subst 54201 313 33837 53698 54203
subst 54176 54177 53818 54200 54204
refl 474
law 54206
subst 54175 318 53818 54205 54207
subst 54126 54157 54127 54174 54208
subst 54126 54127 53819 54156 54209
refl 476
law 54211
subst 54125 474 53819 54210 54212
subst 53817 54118 53820 54123 54213
subst 53817 53820 53749 54117 54214
refl 477
law 54216
subst 53816 476 53749 54215 54217
subst 53373 53750 53382 53815 54218
subst 53373 53382 481 53745 54219
gen 54220
gen 54221
gen 54222
gen 54223
mp 486 53370 54224
intro 54225
imp 453 52261
all 54227
imp 54228 89
all 54229
imp 54230 89
imp 219 54231
all 54232
spec 54232 1 5350
mp 107 54234 33889
intro 54235
imp 317 52261
all 54237
imp 54238 89
all 54239
imp 54240 89
imp 409 54241
imp 54232 54242
all 54243
imp 1475 464
all 54245
imp 54246 89
all 54247
imp 54248 89
imp 112 54249
ind 54232
s 38104
* 54252 1
* 333 0
s 54254
= 54253 54255
imp 54256 89
all 54257
imp 54258 89
imp 1475 54259
all 54260
spec 54247 0 5350
spec 196 1 5350
imp 112 201
imp 953 54264
spec 33785 0 33786
spec 54265 1 54266
mp 1475 54267 5350
mp 112 54268 36417
mp 195 54263 54269
intro 54270
dne 54271
intro 54272
gen 54273
mp 54261 54262 54274
intro 54275
intro 54276
mp 54250 54251 54277
spec 51527 5 51528
mp 117 54279 51530
mp 409 54280 5350
mp 219 5350 54281
* 51047 17
s 54283
= 52271 54284
imp 54285 89
all 54286
imp 54287 89
imp 37238 54288
all 54289
imp 54290 89
all 54291
imp 54292 89
* 414 5
= 54294 52444
imp 54295 89
all 54296
imp 54297 89
imp 54298 89
all 54299
* 544 5
= 54301 52455
imp 54302 89
all 54303
imp 54304 89
imp 54305 89
all 54306
imp 54307 89
imp 2715 54308
imp 25274 54309
imp 51045 54310
imp 1795 54311
imp 38094 3754
imp 259 54313
all 54314
* 715 5
s 52480
= 54316 54317
imp 54318 89
all 54319
imp 54320 89
imp 54321 89
all 54322
imp 54323 89
imp 409 54324
imp 25307 54325
imp 54315 54326
imp 3987 54327
all 54328
imp 393 3219
imp 259 54330
all 54331
* 970 5
* 50167 1
s 54334
= 54333 54335
imp 54336 89
all 54337
imp 54338 89
imp 54339 89
all 54340
imp 54341 89
imp 409 54342
imp 405 54343
imp 54332 54344
imp 3456 54345
all 54346
all 54347
spec 430 127 5350
spec 54348 17 54349
spec 54329 17 54350
spec 54312 5 54351
mp 389 54352 5350
mp 401 54353 5350
spec 107 17 5350
mp 37140 54354 54355
mp 991 54356 5350
* 52582 17
s 54358
= 52610 54359
imp 54360 89
all 54361
imp 54362 89
imp 39684 54363
all 54364
imp 54365 89
all 54366
imp 54367 89
= 7 872
imp 54369 89
all 54370
imp 54371 89
* 51284 1
* 51315 17
s 54374
= 54373 54375
imp 54376 89
all 54377
imp 54378 89
imp 54372 54379
all 54380
imp 54381 89
all 54382
imp 54383 89
* 142 54359
+ 54385 17
* 52582 54386
s 54387
= 52610 54388
imp 54389 89
all 54390
imp 54391 89
imp 39684 54392
all 54393
* 17 52444
+ 54395 1
spec 54382 54396 5350
* 970 1
= 54398 5
imp 54399 89
all 54400
imp 54401 89
s 52682
* 52320 54403
* 127 54403
+ 54405 5
* 51047 54406
s 54407
= 1 54388
* 52582 1
s 54410
* 142 54411
+ 54412 1
* 52582 54413
s 54414
* 52584 54411
= 54415 54416
* 51315 1
s 54418
* 5 54419
+ 54420 1
* 51315 54421
s 54422
* 51315 5
s 54424
* 54425 54419
= 54423 54426
all 54427
spec 441 51047 5350
spec 54428 127 54429
spec 54417 5 54430
refl 54408
law 54432
subst 54409 54408 54404 54431 54433
imp 6950 89
* 52584 54359
= 52610 54436
imp 54437 89
all 54438
imp 54439 89
* 51315 394
s 54441
= 54398 54442
imp 54443 89
all 54444
imp 54445 89
* 54442 5
= 54398 54447
imp 54448 89
all 54449
imp 54450 89
imp 54446 54451
= 52535 17
imp 54453 89
all 54454
imp 54455 89
= 52535 69
imp 54457 89
all 54458
imp 54459 89
imp 54456 54460
all 54461
* 208 542
s 54463
spec 279 54464 5350
spec 54462 52320 54465
spec 54452 54403 54466
= 54373 54442
imp 54468 89
all 54469
imp 54470 89
imp 11079 54471
spec 54472 1 5350
spec 224 142 52215
spec 281 142 37239
mp 39684 54475 5350
mp 42180 54474 54476
mp 54435 54477 5350
mp 2756 54473 54478
mp 52614 54467 54479
mp 54440 5350 54480
intro 54481
* 51315 127
s 54483
* 54442 54484
= 54373 54485
imp 54486 89
all 54487
imp 54488 89
subst 2969 1 142 5350 24371
* 872 720
s 54491
* 54492 1
= 54493 5
imp 54494 89
all 54495
imp 54496 89
* 54403 52320
= 1 54436
* 52584 1
* 1 52584
= 54500 54501
spec 66 52320 5350
spec 54502 54403 54503
refl 54404
law 54505
subst 54499 54404 54498 54504 54506
* 50137 1
= 54508 54359
imp 54509 89
all 54510
imp 54511 89
= 54493 54484
imp 54513 89
all 54514
imp 54515 89
* 54484 5
= 54493 54517
imp 54518 89
all 54519
imp 54520 89
imp 54516 54521
* 1197 800
s 54523
* 54524 1
= 54525 17
imp 54526 89
all 54527
imp 54528 89
= 54525 69
imp 54530 89
all 54531
imp 54532 89
imp 54529 54533
all 54534
spec 279 50108 5350
spec 54535 54403 54536
spec 54522 52320 54537
* 50108 17
= 54539 54403
spec 54510 17 5350
mp 54540 54541 5350
intro 54542
mp 54512 54538 54543
subst 54497 54498 54404 54507 54544
subst 54489 142 1 54490 54545
mp 54440 5350 54546
intro 54547
mp 54435 54482 54548
intro 54549
dne 54550
subst 54402 54404 54408 54434 54551
intro 54552
gen 54553
mp 54394 54397 54554
intro 54555
mp 54384 5350 54556
intro 54557
gen 54558
mp 54297 5350 54559
intro 54560
dne 54561
mp 54368 5350 54562
intro 54563
gen 54564
mp 54300 54357 54565
intro 54566
dne 54567
mp 54293 5350 54568
intro 54569
gen 54570
mp 54230 54282 54571
intro 54572
dne 54573
intro 54574
intro 54575
gen 54576
mp 54244 54278 54577
mp 54233 54236 54578
intro 54579
intro 54580
gen 54581
gen 54582
mp 473 54226 54583
intro 54584
s 163
* 17 54586
+ 54587 5
* 127 54588
s 54589
= 54590 1
* 17 17
* 5 54592
* 1 54593
+ 27660 33128
+ 54594 54595
+ 51 54596
s 378
* 54598 54586
= 1 54599
= 54599 1
+ 51 33128
+ 51 27660
* 54602 54603
+ 51 2893
+ 51 33133
* 54605 54606
= 54607 1
+ 54594 33128
+ 54603 54609
* 5 53375
+ 54611 2893
+ 54606 54612
= 54613 1
+ 27660 54609
+ 51 54615
+ 33133 54612
+ 51 54617
= 54618 246
+ 54611 1
+ 33133 54620
+ 54611 35689
= 54621 54622
+ 2888 8
+ 5 33139
= 54624 54625
all 54626
spec 34 27660 5350
spec 54627 54594 54628
spec 54623 33128 54629
refl 54616
law 54631
subst 54619 54615 54596 54630 54632
+ 54606 1
+ 51 35689
= 54634 54635
spec 43800 27660 43801
spec 54636 54609 54637
subst 54614 54616 54597 54633 54638
* 51 54603
* 33128 54603
+ 54640 54641
* 51 54606
* 2893 54606
+ 54643 54644
= 54645 1
+ 54603 54641
+ 54606 54644
= 54648 54634
= 54644 1
+ 33128 54594
+ 1 2893
= 33172 54652
spec 15 33128 5350
spec 54653 54594 54654
* 33128 27660
+ 53648 54656
* 2893 51
* 2893 33133
+ 54658 54659
= 54660 1
+ 33128 54656
+ 2893 54659
= 54663 33172
= 54659 1
* 1 54592
* 5 54666
* 5 53374
* 17 54668
= 54669 1
* 64 54592
spec 34551 54592 34552
* 59 54592
* 69 53374
* 1 53374
= 54674 54675
refl 54673
law 54677
subst 54676 59 64 34557 54678
= 1 54674
spec 84 54592 45484
subst 54680 54673 54667 54681 54678
subst 54670 54673 54671 54679 54682
subst 54670 54671 54594 54672 54683
* 17 27660
* 5 54685
* 127 33133
* 17 54687
= 54688 70
= 54687 1
* 27660 17
spec 37040 17 37041
* 70 17
* 163 127
= 54694 33147
refl 54693
law 54696
subst 54695 70 27660 35699 54697
= 1 54694
spec 36917 17 37051
subst 54699 54693 54685 54700 54697
subst 54690 54693 54691 54698 54701
subst 54690 54691 54666 54692 54702
refl 54686
law 54704
subst 54689 54685 54666 54703 54705
spec 38926 27660 38927
subst 54665 54686 54667 54706 54707
subst 54665 54667 54594 54684 54708
refl 54662
law 54710
subst 54664 54656 54594 54709 54711
+ 1 54659
= 54660 54713
spec 53 33128 5350
refl 54657
law 54716
subst 54714 53648 33128 54715 54717
subst 54661 54662 54651 54712 54718
* 2893 246
+ 54658 37033
= 54720 54721
* 36219 8
+ 36905 37061
= 54723 54724
all 54725
spec 74 33128 5350
spec 54726 51 54727
spec 54722 27660 54728
subst 54650 54657 54651 54719 54729
subst 54650 54651 54609 54655 54730
refl 54647
law 54732
subst 54649 54641 54609 54731 54733
+ 1 54644
= 54645 54735
= 54643 1
* 51 27660
+ 24199 54738
* 51 33133
+ 24199 54740
= 54741 1
+ 51 54738
+ 51 54740
= 54744 246
spec 56 27660 5350
refl 54743
law 54747
subst 54745 54738 27660 54746 54748
+ 1 54740
= 54741 54750
refl 54739
law 54752
subst 54751 24199 51 24494 54753
subst 54742 54743 54603 54749 54754
* 51 246
+ 24199 55
= 54756 54757
spec 45381 51 45382
spec 54758 27660 54759
subst 54737 54739 54603 54755 54760
refl 54642
law 54762
subst 54736 54640 54603 54761 54763
subst 54646 54647 54610 54734 54764
* 54605 1
+ 55 37033
= 54766 54767
spec 35725 33128 35726
spec 54768 54603 54769
subst 54608 54642 54610 54765 54770
subst 54608 54610 54597 54639 54771
* 54602 432
* 54605 54586
= 54774 54766
= 54586 1
+ 27660 51
+ 1 33133
= 35689 54778
spec 15 27660 5350
spec 54779 51 54780
s 27660
+ 33133 51
= 1 54783
= 54783 1
+ 27660 0
s 54786
+ 33133 0
s 54788
= 54789 208
add0 27660
law 54791
refl 54787
law 54793
subst 54790 54786 27660 54792 54794
addS 27660 0
law 54796
subst 54785 54787 54782 54795 54797
refl 54777
law 54799
subst 54784 54777 54782 54798 54800
= 54586 208
refl 432
law 54803
subst 54802 70 27660 35699 54804
subst 54776 54782 54777 54801 54805
subst 54776 54777 54603 54781 54806
refl 54773
law 54808
subst 54775 432 54603 54807 54809
* 1 54586
= 54599 54811
= 54598 1
+ 33128 51
spec 54653 51 54654
s 33128
+ 2893 51
= 1 54817
= 54817 1
+ 33128 0
s 54820
+ 2893 0
s 54822
= 54823 208
add0 33128
law 54825
refl 54821
law 54827
subst 54824 54820 33128 54826 54828
addS 33128 0
law 54830
subst 54819 54821 54816 54829 54831
refl 54814
law 54833
subst 54818 54814 54816 54832 54834
= 54598 208
refl 437
law 54837
subst 54836 69 33128 33150 54838
subst 54813 54816 54814 54835 54839
subst 54813 54814 54602 54815 54840
refl 438
law 54842
subst 54812 437 54602 54841 54843
subst 54601 54773 54604 54810 54844
subst 54601 54604 54597 54772 54845
subst 54600 438 54597 54846 54843
+ 54596 51
+ 33133 2893
+ 54611 54849
+ 54850 51
= 54851 1
+ 51 54595
+ 54594 54853
+ 54611 246
+ 51 54620
= 54855 54856
* 17 53395
+ 54858 8
+ 54858 1
+ 5 54860
= 54859 54861
all 54862
spec 34 54594 5350
spec 54863 51 54864
spec 54857 54595 54865
+ 54595 51
+ 54594 54867
+ 54849 51
+ 54611 54869
= 54870 54620
= 54869 1
+ 27660 54602
+ 33133 246
= 54874 54635
spec 54627 51 54628
spec 54875 33128 54876
+ 27660 54814
+ 33133 54817
= 54879 35689
refl 54878
law 54881
subst 54880 54814 54602 54815 54882
+ 54849 1
+ 33133 33172
= 54884 54885
+ 2888 5
+ 54887 1
= 54888 54624
all 54889
spec 23 27660 5350
spec 54890 33128 54891
spec 54886 51 54892
subst 54872 54878 54873 54883 54893
subst 54872 54873 54853 54877 54894
refl 54868
law 54896
subst 54871 54867 54853 54895 54897
+ 54850 1
+ 54611 54884
= 54899 54900
+ 54858 5
+ 54902 1
= 54903 54859
all 54904
spec 23 54594 5350
spec 54905 54595 54906
spec 54901 51 54907
subst 54852 54868 54854 54898 54908
subst 54852 54854 54597 54866 54909
s 54596
= 1 54851
+ 54596 0
s 54913
+ 54850 0
s 54915
= 54916 208
add0 54596
law 54918
refl 54914
law 54920
subst 54917 54913 54596 54919 54921
addS 54596 0
law 54923
subst 54852 54914 54911 54922 54924
refl 54848
law 54926
subst 54912 54848 54911 54925 54927
= 54590 208
= 54589 1
* 1 33128
+ 54931 5
+ 1 54932
* 17 54933
* 5 2893
+ 54935 17
+ 5 54936
* 127 54937
= 54938 1
* 17 54932
+ 70 54940
* 127 54936
+ 163 54942
= 54943 1
+ 27660 54940
+ 33133 54942
= 54946 35689
= 54942 1
* 17 54931
+ 54949 69
* 127 54935
+ 54951 378
= 54952 1
+ 54594 69
+ 54611 378
= 54955 54620
refl 54954
law 54957
subst 54956 69 33128 33150 54958
= 54952 33154
= 54951 1
* 17 33128
* 1 54962
* 5 54014
= 54964 59
= 54014 1
* 33128 17
spec 38926 17 38927
* 69 17
= 54020 33147
refl 54969
law 54971
subst 54970 69 33128 33150 54972
= 1 54020
spec 38936 17 38937
subst 54974 54969 54962 54975 54972
subst 54966 54969 54967 54973 54976
subst 54966 54967 54593 54968 54977
refl 54963
law 54979
subst 54965 54962 54593 54978 54980
* 27660 33128
spec 37040 33128 37041
* 70 33128
* 163 2893
= 54985 37000
refl 54984
law 54987
subst 54986 70 27660 35699 54988
= 1 54985
spec 36917 33128 37051
subst 54990 54984 54949 54991 54988
subst 54961 54984 54982 54989 54992
subst 54961 54982 54963 54983 54993
subst 54961 54963 54594 54981 54994
refl 54950
law 54996
subst 54960 54949 54594 54995 54997
subst 54953 54954 54609 54959 54998
+ 54935 1
* 127 55000
+ 54951 268
= 55001 55002
spec 53564 54931 53565
spec 55003 5 55004
subst 54948 54950 54609 54999 55005
refl 54945
law 55007
subst 54947 54940 54609 55006 55008
+ 1 54942
= 54943 55010
refl 54941
law 55012
subst 55011 70 27660 35699 55013
subst 54944 54945 54615 55009 55014
spec 53564 1 53565
spec 45877 54932 55016
subst 54939 54941 54615 55015 55017
subst 54939 54615 54596 54630 55018
= 54589 268
= 54588 1
+ 54932 1
+ 54936 5
= 55023 1
+ 54931 13
+ 54935 8
+ 5 55000
= 55026 55027
* 17 36219
+ 55029 8
+ 55029 1
+ 5 55031
= 55030 55032
all 55033
spec 34 54931 5350
spec 55034 1 55035
spec 55028 5 55036
+ 54931 8
+ 54935 18
= 55039 55000
refl 55038
law 55041
subst 55040 8 13 19896 55042
+ 54936 1
+ 54935 25
= 55044 55045
+ 55029 5
+ 55047 1
= 55048 55030
all 55049
spec 23 54931 5350
spec 55050 5 55051
spec 55046 1 55052
subst 55024 55038 55025 55043 55053
subst 55024 55025 54933 55037 55054
= 54588 13
= 54587 1
* 5 54603
* 17 54606
= 55059 1
+ 5 54931
spec 19894 54931 19895
* 5 27660
+ 24201 55063
* 17 33133
+ 24202 55065
= 55066 1
+ 5 55063
+ 17 55065
= 55069 25
= 55065 1
* 64 17
spec 34551 17 34552
* 59 17
* 69 127
= 55075 33147
refl 55074
law 55077
subst 55076 59 64 34557 55078
= 1 55075
spec 84 17 45484
subst 55080 55074 55063 55081 55078
subst 55071 55074 55072 55079 55082
subst 55071 55072 54931 55073 55083
refl 55068
law 55085
subst 55070 55063 54931 55084 55086
+ 1 55065
= 55066 55088
refl 55064
law 55090
subst 55089 24201 5 46939 55091
subst 55067 55068 55061 55087 55092
spec 52861 27660 52862
subst 55060 55064 55061 55093 55094
subst 55060 55061 54932 55062 55095
= 54587 70
refl 433
law 55098
subst 55097 432 54603 54807 55099
subst 55057 55058 54932 55096 55100
refl 434
law 55102
subst 55056 433 54932 55101 55103
subst 55021 55022 54933 55055 55104
refl 435
law 55106
subst 55020 434 54933 55105 55107
subst 54930 54934 54596 55019 55108
refl 436
law 55110
subst 54929 435 54596 55109 55111
subst 54591 54911 54848 54928 55112
subst 54591 54848 54597 54910 55113
subst 54591 54597 438 54847 55114
gen 55115
gen 55116
gen 55117
mp 442 54585 55118
intro 55119
* 49504 5
* 50108 1
s 55122
= 55121 55123
imp 55124 89
all 55125
imp 55126 89
imp 55127 89
all 55128
imp 55129 89
= 58 394
imp 55131 89
all 55132
spec 51044 208 5350
spec 250 1 5350
mp 250 55134 55135
spec 37246 127 37247
+ 208 5
= 55138 17
spec 451 5 5350
+ 6 17
= 55141 1
+ 51 13
+ 183 5
= 1 55144
= 55144 1
+ 33767 5
= 55147 1
+ 51 18
= 55149 246
refl 43798
law 55151
subst 55150 8 13 19896 55152
= 33772 35559
spec 43800 5 43801
spec 55154 1 55155
subst 55148 43798 55143 55153 55156
= 55144 13
refl 7
law 55159
subst 55158 6 33757 35652 55160
subst 55146 33758 55143 55157 55161
subst 55145 7 55143 55162 55160
+ 246 5
spec 43800 1 43801
spec 43799 5 55165
= 55141 42
refl 55138
law 55168
subst 55167 208 246 33815 55169
subst 55142 55164 55143 55166 55170
subst 55142 55143 7 55163 55171
subst 55142 7 17 5350 55172
mp 55139 55140 55173
intro 55174
mp 453 55137 55175
mp 1337 55176 5350
mp 2715 55136 55177
* 51178 5
s 54508
= 55179 55180
imp 55181 89
all 55182
imp 55183 89
imp 55184 89
all 55185
imp 55186 89
* 49504 1
* 49503 49503
* 49503 55189
s 55190
= 55188 55191
imp 55192 89
all 55193
= 246 49503
imp 55195 89
all 55196
imp 55197 89
spec 376 410 5350
spec 48515 394 48516
mp 21735 55200 48518
mp 3987 55201 5350
mp 55198 55199 55202
* 593 720
s 55204
* 55205 5
s 54493
= 55206 55207
imp 55208 89
all 55209
imp 55210 89
imp 55211 89
all 55212
imp 55213 89
* 591 51177
* 36095 55215
+ 55216 5
* 51178 55217
= 55218 55180
imp 55219 89
all 55220
imp 55221 89
* 313 49503
* 35187 55223
+ 55224 1
spec 55212 55225 5350
* 49504 55225
* 50108 55224
s 55228
= 55227 55229
spec 55220 55224 5350
= 55218 1
* 49504 55224
+ 55233 55188
* 51178 55216
+ 55235 55179
= 55236 1
+ 55233 55191
* 51177 51177
* 51177 55239
s 55240
+ 55235 55241
= 55242 1
* 543 55224
s 55244
+ 55233 55245
* 50046 55216
s 55247
+ 55235 55248
= 55249 1
+ 49504 543
* 55251 55224
s 55252
+ 51178 50046
* 55254 55216
s 55255
* 1 55216
s 55257
= 55256 55258
= 1 50137
= 50137 1
+ 313 183
* 55262 542
s 55263
+ 591 313
* 55265 549
s 55266
= 55267 1
+ 49503 543
s 55269
= 1 55254
+ 51178 1
+ 51177 1
s 55273
= 55272 55274
spec 11 49503 5350
spec 55275 543 55276
refl 55251
law 55278
subst 55271 55251 55270 55277 55279
= 55267 208
* 55265 1
+ 601 318
= 55282 55283
+ 593 5
* 55285 1
+ 43262 59
= 55286 55287
all 55288
spec 80 313 5350
spec 55289 183 55290
spec 55284 542 55291
refl 55264
law 55293
subst 55281 55263 55269 55292 55294
subst 55268 55270 55251 55280 55295
s 16178
= 50137 55297
s 1995
= 1 55265
addS 313 17
law 55301
refl 55262
law 55303
subst 55300 55262 55299 55302 55304
= 593 208
= 1 7461
refl 1995
law 55308
subst 55307 1995 142 5350 55309
refl 591
law 55311
subst 55306 142 1995 55310 55312
subst 52978 55299 55262 55305 55313
refl 50108
law 55315
subst 55298 591 55262 55314 55316
subst 55261 55264 55251 55296 55317
subst 55260 50108 55251 55318 55316
refl 55253
law 55320
subst 55259 55251 50108 55319 55321
+ 55233 55244
s 55323
+ 55235 55247
s 55325
= 55326 208
= 1 55255
* 55254 1
* 51178 1
* 50046 1
+ 55330 55331
= 55329 55332
+ 55205 5
* 55334 1
* 55205 1
+ 55336 59
= 55335 55337
all 55338
spec 80 49504 5350
spec 55339 543 55340
spec 55333 55224 55341
refl 55252
law 55343
subst 55328 55252 55323 55342 55344
refl 55324
law 55346
subst 55327 55323 55252 55345 55347
addS 55233 55244
law 55349
subst 55250 55324 55253 55348 55350
subst 55250 55253 55229 55322 55351
+ 55235 208
= 55242 55353
= 1 55247
= 55247 1
* 183 35187
* 542 55223
* 55357 55358
* 549 55215
* 1 55360
= 55361 55240
* 313 36095
= 1 55363
= 55363 1
* 313 776
* 591 49272
= 55367 601
refl 55366
law 55369
subst 55368 776 542 5350 55370
+ 54935 33133
+ 33128 55372
+ 5 55373
= 1 55367
= 55367 1
+ 5 33128
* 33837 55377
* 35734 53377
= 55379 1
+ 55377 55372
+ 53377 1
+ 17 33172
= 55382 55383
spec 35581 33128 35582
spec 55384 55372 55385
* 51 55377
* 127 55377
+ 55387 55388
* 51 53377
* 142 53377
+ 55390 55391
= 55392 1
+ 55377 55388
+ 53377 55391
= 55395 55382
= 55391 1
+ 33133 54935
spec 33141 54935 33142
* 127 33128
+ 163 55400
* 142 2893
+ 161 55402
= 55403 1
+ 33133 55400
+ 2888 55402
= 55406 33139
= 55402 1
* 5 378
* 17 2747
= 55410 70
refl 55409
law 55412
subst 55411 378 2893 37009 55413
* 33133 17
spec 36914 17 36920
* 163 17
* 161 127
= 55418 33147
refl 55417
law 55420
subst 55419 163 33133 33158 55421
= 1 55418
spec 36929 17 36935
subst 55423 55417 55400 55424 55421
subst 55408 55417 55415 55422 55425
subst 55408 55415 55409 55416 55426
subst 55408 55409 54935 55414 55427
refl 55405
law 55429
subst 55407 55400 54935 55428 55430
+ 1 55402
= 55403 55432
refl 55401
law 55434
subst 55433 163 33133 33158 55435
subst 55404 55405 55398 55431 55436
* 142 25
+ 161 2656
= 55438 55439
* 394 8
+ 2371 2373
= 55441 55442
all 55443
spec 74 127 5350
spec 55444 5 55445
spec 55440 33128 55446
subst 55397 55401 55398 55437 55447
subst 55397 55398 55372 55399 55448
refl 55394
law 55450
subst 55396 55388 55372 55449 55451
+ 1 55391
= 55392 55453
= 55390 1
* 51 33128
+ 756 55456
+ 27492 54083
= 55458 1
+ 5 55456
+ 17 54083
= 55461 25
spec 56 33128 5350
refl 55460
law 55464
subst 55462 55456 33128 55463 55465
+ 1 54083
= 55458 55467
refl 55457
law 55469
subst 55468 756 5 27857 55470
subst 55459 55460 55377 55466 55471
spec 54103 33128 54104
subst 55455 55457 55377 55472 55473
refl 55389
law 55475
subst 55454 55387 55377 55474 55476
subst 55393 55394 55381 55452 55477
spec 54197 55377 54198
subst 55380 55389 55381 55478 55479
subst 55380 55381 55374 55386 55480
* 33837 776
* 35734 49272
= 55483 54195
= 49272 1
* 33767 5
* 33837 17
= 55487 1
+ 756 69
+ 27492 378
= 55490 1
+ 5 69
+ 17 378
= 55493 25
refl 55492
law 55495
subst 55494 69 33128 33150 55496
= 55490 33154
refl 55489
law 55499
subst 55498 756 5 27857 55500
subst 55491 55492 55377 55497 55501
= 54177 54180
spec 35725 17 35726
spec 55503 5 55504
subst 55488 55489 55377 55502 55505
= 49272 27660
= 313 1
spec 41224 51 41225
= 1 35568
= 35568 1
= 53687 208
refl 35639
law 55513
subst 55512 35373 17 35375 55514
addS 17 0
law 55516
subst 55511 35639 183 55515 55517
refl 35636
law 55519
subst 55510 35636 183 55518 55520
subst 55508 35636 33767 55509 55521
refl 776
law 55523
subst 55507 183 33767 55522 55524
subst 55485 55486 55377 55506 55525
refl 55482
law 55527
subst 55484 776 55377 55526 55528
* 1 49272
= 55367 55530
subst 55531 313 33837 53698 55370
subst 55376 55482 55378 55529 55532
subst 55376 55378 55374 55481 55533
subst 55375 55366 55374 55534 55370
+ 5 33133
* 33767 55536
+ 17 2888
* 33837 55538
= 55539 1
+ 33128 54935
+ 55536 55541
+ 2893 55029
+ 55538 55543
= 55544 1
+ 33133 55541
+ 5 55546
+ 2888 55543
+ 17 55548
= 55549 25
= 55548 1
+ 33128 55398
+ 2888 55029
+ 2893 55553
= 55554 33172
refl 55552
law 55556
subst 55555 55398 55372 55399 55557
+ 2888 33172
+ 2893 33139
= 55559 55560
+ 36605 8
+ 5 40092
= 55562 55563
all 55564
spec 34 33133 5350
spec 55565 33128 55566
spec 55561 54935 55567
subst 55551 55552 55373 55558 55568
refl 55547
law 55570
subst 55550 55546 55373 55569 55571
+ 55538 1
+ 17 33139
= 55573 55574
spec 35581 33133 35582
spec 55575 55541 55576
subst 55545 55547 55374 55572 55577
* 51 55536
* 17 55536
+ 55579 55580
* 51 55538
* 127 55538
+ 55582 55583
= 55584 1
+ 55536 55580
+ 55538 55583
= 55587 55573
= 55583 1
+ 69 55065
* 127 2888
+ 378 55591
= 55592 1
+ 33128 55065
+ 2893 55591
= 55595 33172
= 55591 1
* 33128 127
spec 38926 127 38927
* 378 142
= 55600 18335
refl 55075
law 55602
subst 55601 69 33128 33150 55603
= 1 55600
spec 38936 127 38937
subst 55605 55075 55065 55606 55603
subst 55597 55075 55598 55604 55607
subst 55597 55598 54935 55599 55608
refl 55594
law 55610
subst 55596 55065 54935 55609 55611
+ 1 55591
= 55592 55613
refl 55590
law 55615
subst 55614 69 33128 33150 55616
subst 55593 55594 55541 55612 55617
* 127 25
+ 378 268
= 55619 55620
spec 53564 5 53565
spec 55621 33133 55622
subst 55589 55590 55541 55618 55623
refl 55586
law 55625
subst 55588 55580 55541 55624 55626
+ 1 55583
= 55584 55628
= 55582 1
+ 756 54740
* 51 2888
+ 27492 55632
= 55633 1
+ 5 54740
+ 17 55632
= 55636 25
spec 56 33133 5350
refl 55635
law 55639
subst 55637 54740 33133 55638 55640
+ 1 55632
= 55633 55642
refl 55631
law 55644
subst 55643 756 5 27857 55645
subst 55634 55635 55536 55641 55646
spec 54103 33133 54104
subst 55630 55631 55536 55647 55648
refl 55581
law 55650
subst 55629 55579 55536 55649 55651
subst 55585 55586 55542 55627 55652
spec 55503 55536 55504
subst 55540 55581 55542 55653 55654
subst 55540 55542 55374 55578 55655
* 33767 35187
* 33837 36095
= 55658 54177
= 36095 1
* 33837 5
* 35734 17
= 55662 1
+ 756 163
+ 27492 161
= 55665 1
+ 5 163
+ 17 161
= 55668 25
refl 55667
law 55670
subst 55669 163 33133 33158 55671
= 55665 33177
refl 55664
law 55674
subst 55673 756 5 27857 55675
subst 55666 55667 55536 55672 55676
spec 54197 5 54198
subst 55663 55664 55536 55677 55678
= 36095 27660
refl 35187
law 55681
subst 55680 313 33837 53698 55682
subst 55660 55661 55536 55679 55683
refl 55657
law 55685
subst 55659 35187 55536 55684 55686
* 1 36095
= 55363 55688
refl 55357
law 55690
subst 55689 183 33767 55522 55691
subst 55365 55657 55537 55687 55692
subst 55365 55537 55374 55656 55693
subst 55365 55374 55366 55535 55694
subst 55365 55366 49503 55371 55695
subst 55364 55357 49503 55696 55691
* 51177 1
= 55698 55240
= 1 55360
= 55360 1
* 542 313
* 55702 49503
* 5077 51177
* 1 51177
= 55704 55705
spec 38803 313 38804
refl 55703
law 55708
subst 55706 55702 49503 55707 55709
= 1 55704
* 5077 1
* 549 601
= 55712 55713
spec 38831 313 38832
spec 55714 49503 55715
subst 55711 55703 55358 55716 55709
subst 55701 55703 55189 55710 55717
refl 55358
law 55719
subst 55700 55358 55189 55718 55720
refl 55190
law 55722
subst 55699 55189 55358 55721 55723
subst 55362 49503 55357 55697 55724
* 36095 1
* 50046 55726
* 55363 4170
= 55727 55728
* 50092 59
* 598 1889
= 55730 55731
all 55732
* 36113 59
* 1127 70
= 55734 55735
all 55736
all 55737
spec 384 183 5350
spec 55738 542 55739
spec 55733 35187 55740
spec 55729 55223 55741
subst 55356 55359 55190 55725 55742
refl 55244
law 55744
subst 55355 55244 55190 55743 55745
refl 55238
law 55747
subst 55354 55190 55244 55746 55748
subst 55243 55246 55229 55352 55749
+ 55235 1
= 55236 55751
refl 55234
law 55753
subst 55752 55188 55191 5350 55754
subst 55237 55238 55229 55750 55755
+ 55216 1
* 51178 55757
+ 55235 55330
= 55758 55759
* 55205 8
+ 55206 55336
= 55761 55762
all 55763
spec 74 49504 5350
spec 55764 55224 55765
spec 55760 1 55766
subst 55232 55234 55229 55756 55767
mp 55230 55231 55768
intro 55769
mp 55222 55226 55770
intro 55771
mp 55214 5350 55772
intro 55773
gen 55774
mp 55194 55203 55775
intro 55776
dne 55777
mp 55187 5350 55778
intro 55779
gen 55780
mp 55133 55178 55781
intro 55782
dne 55783
mp 55130 5350 55784
intro 55785
gen 55786
mp 408 5350 55787
intro 55788
dne 55789
intro 55790
intro 55791
intro 55792
intro 55793
gen 55794
gen 55795
gen 55796
gen 55797
mp 431 55120 55798
intro 55799
* 2747 69
= 55801 1
* 127 83
* 127 69
* 142 55804
= 55805 1
* 127 34550
* 161 163
= 1 55808
spec 36929 70 36935
refl 380
law 55811
subst 55809 380 55807 55810 55812
= 55805 2656
= 55804 1
* 17 163
= 1 55816
= 55816 1
= 55816 70
refl 34550
law 55820
subst 55819 70 27660 35699 55821
subst 55818 55063 54931 55084 55822
subst 55817 34550 54931 55823 55821
* 17 64
= 55400 1
* 1 69
= 55409 59
refl 55827
law 55829
subst 55828 69 33128 33150 55830
* 27660 5
spec 37040 5 37041
* 70 5
= 55417 27660
refl 55834
law 55836
subst 55835 70 27660 35699 55837
= 1 55417
spec 36917 5 37051
subst 55839 55834 55825 55840 55837
subst 55826 55834 55832 55838 55841
subst 55826 55832 55827 55833 55842
subst 55826 55827 54931 55831 55843
= 55804 268
refl 83
law 55846
subst 55845 59 64 34557 55847
subst 55815 55825 54931 55844 55848
subst 55815 54931 34550 55824 55849
refl 55803
law 55851
subst 55814 83 34550 55850 55852
subst 55806 55807 380 55813 55853
spec 54028 59 54029
subst 55802 55803 380 55854 55855
gen 55856
gen 55857
gen 55858
gen 55859
mp 385 55800 55860
intro 55861
* 17 54592
s 55863
= 1154 55864
imp 55865 89
all 55866
imp 55867 89
s 59
* 6 55869
= 55870 371
spec 55866 55869 5350
s 64
* 208 55873
* 1 1
* 1 55875
s 55876
= 55874 55877
* 6 5
s 55879
* 7641 55880
= 55881 1
+ 55875 55876
+ 55875 55883
+ 55875 55884
+ 1 55885
+ 1 55886
+ 1 55887
+ 51 55888
+ 51 55889
* 208 208
* 208 55891
s 55892
* 6 6
* 6 55894
s 55895
= 1 55896
= 55896 1
+ 55889 51
+ 369 370
+ 369 55900
+ 369 55901
+ 5 55902
+ 5 55903
+ 5 55904
+ 51 55905
+ 55906 51
= 55907 1
+ 55888 51
+ 51 55909
+ 55905 51
+ 51 55911
= 55912 246
= 55911 1
+ 51 55887
+ 1 55915
spec 54133 55887 54135
+ 55887 51
+ 1 55918
+ 55904 51
+ 5 55920
= 55921 8
= 55920 1
+ 51 55886
+ 1 55924
spec 54133 55886 54135
+ 55886 51
+ 1 55927
+ 55903 51
+ 5 55929
= 55930 8
= 55929 1
+ 51 55885
+ 1 55933
spec 54133 55885 54135
+ 55885 51
+ 1 55936
+ 55902 51
+ 5 55938
= 55939 8
= 55938 1
+ 51 55884
+ 55875 55942
+ 369 246
+ 369 1
+ 51 55945
= 55944 55946
+ 54592 8
+ 54592 1
+ 5 55949
= 55948 55950
all 55951
spec 34 55875 5350
spec 55952 51 55953
spec 55947 55884 55954
+ 55884 51
+ 55875 55956
+ 55901 51
+ 369 55958
= 55959 55945
= 55958 1
+ 51 55883
+ 55875 55962
spec 55947 55883 55954
+ 55883 51
+ 55875 55965
+ 55900 51
+ 369 55967
= 55968 55945
= 55967 1
+ 51 55876
+ 55875 55971
spec 55947 55876 55954
+ 55876 51
+ 55875 55974
+ 370 51
+ 369 55976
= 55977 55945
+ 370 1
+ 1 370
= 55979 55980
spec 15 55876 5350
spec 55981 51 55982
refl 55975
law 55984
subst 55978 55974 55971 55983 55985
+ 55900 1
+ 369 55979
= 55987 55988
+ 54592 5
+ 55990 1
= 55991 55948
all 55992
spec 23 55875 5350
spec 55993 55876 55994
spec 55989 51 55995
subst 55970 55975 55972 55986 55996
subst 55970 55972 55962 55973 55997
refl 55966
law 55999
subst 55969 55965 55962 55998 56000
+ 55901 1
+ 369 55987
= 56002 56003
spec 55993 55883 55994
spec 56004 51 56005
subst 55961 55966 55963 56001 56006
subst 55961 55963 55942 55964 56007
refl 55957
law 56009
subst 55960 55956 55942 56008 56010
+ 55902 1
+ 369 56002
= 56012 56013
spec 55993 55884 55994
spec 56014 51 56015
subst 55941 55957 55943 56011 56016
subst 55941 55943 55933 55955 56017
refl 55937
law 56019
subst 55940 55936 55933 56018 56020
+ 55903 1
+ 5 56012
= 56022 56023
spec 22 55885 52786
spec 56024 51 56025
subst 55932 55937 55934 56021 56026
subst 55932 55934 55924 55935 56027
refl 55928
law 56029
subst 55931 55927 55924 56028 56030
+ 55904 1
+ 5 56022
= 56032 56033
spec 22 55886 52786
spec 56034 51 56035
subst 55923 55928 55925 56031 56036
subst 55923 55925 55915 55926 56037
refl 55919
law 56039
subst 55922 55918 55915 56038 56040
+ 55905 1
+ 5 56032
= 56042 56043
spec 22 55887 52786
spec 56044 51 56045
subst 55914 55919 55916 56041 56046
subst 55914 55916 55889 55917 56047
refl 55910
law 56049
subst 55913 55909 55889 56048 56050
+ 55906 1
+ 51 56042
= 56052 56053
spec 43800 55888 43801
spec 56054 51 56055
subst 55908 55910 55890 56051 56056
s 55889
= 1 55907
+ 55889 0
s 56060
+ 55906 0
s 56062
= 56063 208
add0 55889
law 56065
refl 56061
law 56067
subst 56064 56060 55889 56066 56068
addS 55889 0
law 56070
subst 55908 56061 56058 56069 56071
refl 55899
law 56073
subst 56059 55899 56058 56072 56074
= 55896 208
= 55895 1
+ 1 55875
+ 1 56078
+ 51 56079
* 246 56080
+ 5 369
+ 5 56082
+ 51 56083
* 33757 56084
= 56085 1
+ 1 55884
+ 56080 56087
+ 5 55901
+ 56084 56089
= 56090 1
+ 56079 56087
+ 51 56092
+ 56083 56089
+ 51 56094
= 56095 246
= 56094 1
+ 56078 56087
+ 1 56098
+ 56082 56089
+ 5 56100
= 56101 8
= 56100 1
+ 55875 56087
+ 1 56104
+ 369 56089
+ 5 56106
= 56107 8
+ 369 8
+ 5 55945
= 56109 56110
spec 55952 1 55953
spec 56111 55884 56112
refl 56105
law 56114
subst 56108 56104 55886 56113 56115
+ 56082 1
= 56117 56110
spec 22 55875 52786
spec 56118 56087 56119
subst 56103 56105 55887 56116 56120
refl 56099
law 56122
subst 56102 56098 55887 56121 56123
+ 56083 1
+ 5 56117
= 56125 56126
spec 22 56078 52786
spec 56127 56087 56128
subst 56097 56099 55888 56124 56129
refl 56093
law 56131
subst 56096 56092 55888 56130 56132
+ 56084 1
+ 51 56125
= 56134 56135
spec 43800 56079 43801
spec 56136 56087 56137
subst 56091 56093 55889 56133 56138
* 51 56080
* 1 56080
+ 56140 56141
* 51 56084
* 5 56084
+ 56143 56144
= 56145 1
+ 56080 56141
+ 56084 56144
= 56148 56134
= 56144 1
* 1 56079
+ 52 56151
* 5 56083
+ 24201 56153
= 56154 1
+ 1 56151
+ 5 56153
= 56157 8
= 56153 1
* 1 56078
+ 55875 56160
* 5 56082
+ 369 56162
= 56163 55945
* 5 8
+ 369 59
= 56165 56166
spec 73 1 35808
spec 56167 55875 56168
refl 56161
law 56170
subst 56164 56160 55883 56169 56171
spec 56167 56078 56168
subst 56159 56161 55884 56172 56173
refl 56156
law 56175
subst 56158 56151 55884 56174 56176
+ 1 56153
= 56154 56178
refl 56152
law 56180
subst 56179 52 1 35816 56181
subst 56155 56156 56087 56177 56182
spec 35823 56079 35824
subst 56150 56152 56087 56183 56184
refl 56147
law 56186
subst 56149 56141 56087 56185 56187
+ 1 56144
= 56145 56189
= 56143 1
* 51 56079
+ 24199 56192
* 51 56083
+ 24199 56194
= 56195 1
+ 51 56192
+ 51 56194
= 56198 246
= 56194 1
* 51 56078
+ 55 56201
* 51 56082
+ 756 56203
= 56204 1
+ 1 56201
+ 5 56203
= 56207 8
= 56203 1
* 51 55875
+ 55 56210
* 51 369
+ 756 56212
= 56213 1
+ 1 56210
+ 5 56212
= 56216 8
spec 56 55875 5350
refl 56215
law 56219
subst 56217 56210 55875 56218 56220
+ 1 56212
= 56213 56222
refl 56211
law 56224
subst 56223 55 1 27851 56225
subst 56214 56215 56078 56221 56226
spec 45381 1 45382
spec 45380 55875 56228
subst 56209 56211 56078 56227 56229
refl 56206
law 56231
subst 56208 56201 56078 56230 56232
+ 1 56203
= 56204 56234
refl 56202
law 56236
subst 56235 55 1 27851 56237
subst 56205 56206 56079 56233 56238
spec 45380 56078 56228
subst 56200 56202 56079 56239 56240
refl 56197
law 56242
subst 56199 56192 56079 56241 56243
+ 1 56194
= 56195 56245
refl 56193
law 56247
subst 56246 24199 51 24494 56248
subst 56196 56197 56080 56244 56249
spec 54758 56079 54759
subst 56191 56193 56080 56250 56251
refl 56142
law 56253
subst 56190 56140 56080 56252 56254
subst 56146 56147 56088 56188 56255
spec 35725 1 35726
spec 35724 56080 56257
subst 56086 56142 56088 56256 56258
subst 56086 56088 55889 56139 56259
* 246 55891
* 33757 55894
= 56262 35722
= 55894 1
* 246 246
* 33757 33757
= 56266 1
+ 246 56078
spec 43799 56078 55165
* 1 246
+ 54756 56270
* 51 33757
* 5 33757
+ 56272 56273
= 56274 1
+ 246 56270
+ 33757 56273
= 56277 33758
= 56273 1
+ 52 55875
+ 24201 369
+ 1 369
= 56281 56282
refl 56280
law 56284
subst 56283 52 1 35816 56285
spec 35823 1 35824
subst 56279 56280 56078 56286 56287
refl 56276
law 56289
subst 56278 56270 56078 56288 56290
+ 1 56273
= 56274 56292
= 56272 1
+ 24199 756
= 56295 1
+ 51 55
+ 51 756
= 56298 246
refl 56297
law 56300
subst 56299 55 1 27851 56301
= 56295 27855
refl 54757
law 56304
subst 56303 24199 51 24494 56305
subst 56296 56297 246 56302 56306
spec 54758 1 54759
subst 56294 54757 246 56307 56308
refl 56271
law 56310
subst 56293 54756 246 56309 56311
subst 56275 56276 56268 56291 56312
spec 35724 246 56257
subst 56267 56271 56268 56313 56314
subst 56267 56268 56080 56269 56315
* 246 208
* 33757 6
= 56318 35722
refl 56317
law 56320
subst 56319 208 246 33815 56321
* 1 6
= 55894 56323
refl 55891
law 56325
subst 56324 208 246 33815 56326
subst 56264 56317 56265 56322 56327
subst 56264 56265 56080 56316 56328
refl 56261
law 56330
subst 56263 55891 56080 56329 56331
* 1 55894
= 55895 56333
refl 55892
law 56335
subst 56334 208 246 33815 56336
subst 56077 56261 56081 56332 56337
subst 56077 56081 55889 56260 56338
refl 55893
law 56340
subst 56076 55892 55889 56339 56341
subst 55898 56058 55899 56075 56342
subst 55898 55899 55890 56057 56343
subst 55897 55893 55890 56344 56341
+ 51 246
+ 51 56078
* 56346 56347
+ 51 33757
+ 51 56082
* 56349 56350
= 56351 1
+ 1 56087
+ 51 56353
+ 56347 56354
+ 5 56089
+ 51 56356
+ 56350 56357
= 56358 1
+ 56078 56354
+ 51 56360
+ 56082 56357
+ 51 56362
= 56363 246
= 56362 1
+ 55875 56354
+ 1 56366
+ 369 56357
+ 5 56368
= 56369 8
= 56368 1
+ 55875 56353
+ 51 56372
+ 369 56356
+ 51 56374
= 56375 246
= 56374 1
spec 56111 56087 56112
subst 56377 56105 55887 56116 56378
refl 56373
law 56380
subst 56376 56372 55887 56379 56381
spec 55947 56353 55954
subst 56371 56373 55915 56382 56383
refl 56367
law 56385
subst 56370 56366 55915 56384 56386
spec 56118 56354 56119
subst 56365 56367 55916 56387 56388
subst 56365 55916 55889 55917 56389
refl 56361
law 56391
subst 56364 56360 55889 56390 56392
+ 56350 1
+ 51 56117
= 56394 56395
spec 43800 56078 43801
spec 56396 56354 56397
subst 56359 56361 55890 56393 56398
* 51 56347
* 246 56347
+ 56400 56401
* 51 56350
* 33757 56350
+ 56403 56404
= 56405 1
+ 56347 56401
+ 56350 56404
= 56408 56394
= 56404 1
+ 1 55883
+ 56347 56411
+ 5 55900
+ 56350 56413
= 56414 1
+ 56078 56411
+ 51 56416
+ 56082 56413
+ 51 56418
= 56419 246
= 56418 1
+ 55875 56411
+ 1 56422
+ 369 56413
+ 5 56424
= 56425 8
spec 56111 55883 56112
refl 56423
law 56428
subst 56426 56422 56087 56427 56429
spec 56118 56411 56119
subst 56421 56423 56353 56430 56431
refl 56417
law 56433
subst 56420 56416 56353 56432 56434
spec 56396 56411 56397
subst 56415 56417 56354 56435 56436
* 1 56347
+ 56400 56438
* 5 56350
+ 56403 56440
= 56441 1
+ 56347 56438
+ 56350 56440
= 56444 56394
= 56440 1
+ 52 56160
+ 24201 56162
= 56448 1
+ 1 56160
+ 5 56162
= 56451 8
refl 56450
law 56453
subst 56452 56160 55883 56169 56454
+ 1 56162
= 56448 56456
refl 56447
law 56458
subst 56457 52 1 35816 56459
subst 56449 56450 56411 56455 56460
spec 35823 56078 35824
subst 56446 56447 56411 56461 56462
refl 56443
law 56464
subst 56445 56438 56411 56463 56465
+ 1 56440
= 56441 56467
= 56403 1
+ 24199 56201
+ 24199 56203
= 56471 1
+ 51 56201
+ 51 56203
= 56474 246
refl 56473
law 56476
subst 56475 56201 56078 56230 56477
= 56471 56234
refl 56470
law 56480
subst 56479 24199 51 24494 56481
subst 56472 56473 56347 56478 56482
spec 54758 56078 54759
subst 56469 56470 56347 56483 56484
refl 56439
law 56486
subst 56468 56400 56347 56485 56487
subst 56442 56443 56412 56466 56488
spec 35724 56347 56257
subst 56410 56439 56412 56489 56490
subst 56410 56412 56354 56437 56491
refl 56407
law 56493
subst 56409 56401 56354 56492 56494
+ 1 56404
= 56405 56496
refl 56402
law 56498
subst 56497 56400 56347 56485 56499
subst 56406 56407 56355 56495 56500
* 56349 1
+ 55 35722
= 56502 56503
spec 35725 246 35726
spec 56504 56347 56505
subst 56352 56402 56355 56501 56506
subst 56352 56355 55890 56399 56507
* 208 1
s 56509
* 56346 56510
* 56349 55880
= 56512 56502
= 55880 1
+ 56078 51
+ 56082 51
= 56516 1
+ 51 55875
+ 1 56518
spec 54133 55875 54135
+ 55875 51
+ 1 56521
+ 369 51
+ 5 56523
= 56524 8
= 55945 56282
spec 15 55875 5350
spec 56526 51 56527
refl 56522
law 56529
subst 56525 56521 56518 56528 56530
spec 56118 51 56119
subst 56517 56522 56519 56531 56532
subst 56517 56519 56347 56520 56533
s 56078
= 1 56516
+ 56078 0
s 56537
+ 56082 0
s 56539
= 56540 208
add0 56078
law 56542
refl 56538
law 56544
subst 56541 56537 56078 56543 56545
addS 56078 0
law 56547
subst 56517 56538 56535 56546 56548
refl 56515
law 56550
subst 56536 56515 56535 56549 56551
= 55880 208
= 55879 1
* 246 1
* 33757 5
= 56556 1
+ 55 55875
+ 756 369
= 56559 56282
refl 56558
law 56561
subst 56560 55 1 27851 56562
spec 35724 1 56257
subst 56557 56558 56078 56563 56564
= 55879 64
refl 56509
law 56567
subst 56566 208 246 33815 56568
subst 56554 56555 56078 56565 56569
refl 56510
law 56571
subst 56553 56509 56078 56570 56572
subst 56514 56535 56515 56552 56573
subst 56514 56515 56347 56534 56574
refl 56511
law 56576
subst 56513 56510 56347 56575 56577
* 1 55880
= 55881 56579
s 208
= 7641 1
+ 246 51
+ 33757 51
= 56584 1
+ 51 33794
+ 51 33797
= 56587 246
refl 56586
law 56589
subst 56588 33794 246 33796 56590
spec 43799 51 55165
subst 56585 56586 56346 56591 56592
s 246
= 1 56584
+ 246 0
s 56596
+ 33757 0
s 56598
= 56599 208
add0 246
law 56601
refl 56597
law 56603
subst 56600 56596 246 56602 56604
addS 246 0
law 56606
subst 56585 56597 56594 56605 56607
refl 56583
law 56609
subst 56595 56583 56594 56608 56610
= 7641 208
refl 56581
law 56613
subst 56612 208 246 33815 56614
subst 56582 56594 56583 56611 56615
subst 56582 56583 56346 56593 56616
* 56581 56510
refl 56618
law 56619
subst 56580 56581 56346 56617 56620
subst 55882 56511 56348 56578 56621
subst 55882 56348 55890 56508 56622
subst 55882 55890 55893 56345 56623
subst 55878 208 5 39653 56624
mp 55871 55872 56625
intro 56626
mp 55868 5350 56627
intro 56628
gen 56629
mp 211 39646 56630
intro 56631
dne 56632
intro 56633
gen 56634
mp 377 55862 56635
intro 56636
mp 207 41673 38361
intro 56638
gen 56639
mp 368 56637 56640
intro 56641
imp 346 89
all 56643
= 51548 17
imp 56645 89
all 56646
imp 56647 89
imp 56648 89
imp 646 56649
imp 56650 89
imp 56651 89
all 56652
imp 56653 89
* 208 5
spec 330 56655 5350
spec 56654 17 56656
imp 654 89
all 56658
imp 56659 89
spec 56658 1 5350
imp 51555 654
* 411 1
+ 56663 5
= 56664 542
imp 56665 89
all 56666
imp 56667 89
imp 56668 89
imp 49237 56669
imp 56670 89
imp 56671 49246
all 56672
= 339 549
imp 56674 89
all 56675
imp 56676 89
imp 56677 89
imp 337 56678
imp 56679 89
= 549 348
imp 56681 89
all 56682
imp 56683 89
imp 56684 89
imp 337 56685
imp 56686 89
imp 56680 56687
all 56688
all 56689
spec 359 127 5350
spec 56690 17 56691
spec 56673 5 56692
spec 56662 1 56693
mp 346 56694 5350
mp 355 56661 56695
intro 56696
mp 56660 5350 56697
intro 56698
gen 56699
mp 56644 56657 56700
intro 56701
dne 56702
gen 56703
gen 56704
gen 56705
mp 366 56642 56706
intro 56707
mp 345 5350 51694
intro 56709
dne 56710
mp 337 5350 56711
mp 343 5350 5350
intro 56713
intro 56714
mp 345 5350 56715
intro 56716
dne 56717
spec 494 1 5350
= 1 51707
subst 56720 339 142 5350 51715
subst 38095 339 348 51716 56721
mp 349 56719 56722
intro 56723
mp 496 5350 56724
intro 56725
gen 56726
mp 342 56718 56727
intro 56728
dne 56729
mp 352 56712 56730
intro 56731
intro 56732
gen 56733
gen 56734
gen 56735
gen 56736
mp 360 56708 56737
intro 56738
= 319 183
imp 56740 89
all 56741
imp 56742 89
imp 56743 89
imp 317 56744
imp 56745 89
imp 56746 89
all 56747
imp 56748 89
imp 329 56749
all 56750
= 39658 0
imp 56752 89
all 56753
imp 56754 89
imp 56755 89
imp 39657 56756
imp 56757 89
imp 56758 89
all 56759
imp 56760 89
ind 329
+ 58 0
= 56763 0
imp 56764 89
all 56765
imp 56766 89
imp 56767 89
imp 250 56768
imp 56769 89
spec 56759 0 5350
mp 250 5350 55135
* 208 0
+ 56773 0
= 56774 0
spec 56765 0 5350
* 6 0
+ 56777 0
= 56778 1
mul0 208
law 56780
add0 56773
law 56782
subst 56779 56773 0 56781 56783
mp 56775 56776 56784
intro 56785
mp 56767 56772 56786
intro 56787
mp 56770 56771 56788
intro 56789
mp 56761 56762 56790
+ 601 5
= 56792 313
imp 56793 89
all 56794
imp 56795 89
imp 56796 89
imp 37238 56797
imp 56798 89
imp 56799 89
all 56800
imp 56801 89
mp 323 5350 5350
intro 56803
intro 56804
mp 325 5350 56805
intro 56806
dne 56807
+ 43262 5
= 56809 591
imp 56810 89
all 56811
imp 56812 89
imp 56813 89
imp 39684 56814
imp 56815 89
imp 56816 89
all 56817
imp 56818 89
= 6 313
imp 56820 89
= 8147 591
imp 56822 89
all 56823
imp 56824 89
+ 601 183
= 56826 313
imp 56827 89
all 56828
imp 56829 89
imp 56830 89
imp 56825 56831
imp 56832 89
spec 56817 6 5350
imp 35634 89
imp 56835 42125
imp 33782 56836
spec 225 6 5350
spec 56837 313 56838
mp 50951 56839 5350
mp 56821 56840 5350
mp 56825 5350 56841
+ 318 6
= 56843 183
spec 56828 1 5350
+ 598 183
= 56846 1
s 319
s 51737
= 56849 208
refl 56848
law 56851
subst 56850 319 17 5350 56852
addS 318 5
law 56854
subst 56847 56848 183 56853 56855
mp 56844 56845 56856
intro 56857
mp 56830 56842 56858
intro 56859
mp 56833 56834 56860
intro 56861
mp 56819 5350 56862
intro 56863
+ 601 0
= 56865 313
imp 56866 89
all 56867
imp 56868 89
imp 56869 89
imp 3585 56870
imp 56871 89
spec 56817 0 5350
spec 250 127 5350
mp 3585 5350 56874
* 313 208
+ 56876 0
= 56877 183
spec 56867 208 5350
+ 52127 0
= 56880 1
+ 318 313
= 51972 1
+ 64 1
+ 64 183
= 56884 56885
= 1 591
= 1 183
refl 6
law 56889
subst 56888 6 313 5350 56890
refl 313
law 56892
subst 56887 313 6 56891 56893
+ 58 6
refl 56895
law 56896
subst 56886 6 313 56894 56897
subst 56883 56843 183 56856 56898
mulS 313 1
law 56900
add0 56876
law 56902
subst 56881 56876 56882 56901 56903
subst 56881 56882 183 56899 56904
mp 56878 56879 56905
intro 56906
mp 56869 56875 56907
intro 56908
mp 56872 56873 56909
intro 56910
mp 56819 5350 56911
intro 56912
mp 56821 56864 56913
intro 56914
dne 56915
mp 56819 5350 56916
intro 56917
gen 56918
mp 322 56808 56919
intro 56920
dne 56921
intro 56922
mp 325 5350 51864
intro 56924
dne 56925
mp 317 56923 56926
mp 56802 5350 56927
intro 56928
gen 56929
mp 328 5350 56930
intro 56931
dne 56932
intro 56933
gen 56934
mp 56751 56791 56935
gen 56936
mp 331 56739 56937
intro 56938
imp 42130 298
imp 259 56940
all 56941
imp 56942 302
imp 56943 89
imp 56944 89
imp 259 56945
imp 56946 89
imp 56947 89
all 56948
imp 56949 89
imp 310 56950
all 56951
imp 2546 298
imp 259 56953
all 56954
imp 56955 215
imp 56956 89
imp 56957 89
imp 259 56958
imp 56959 89
imp 56960 89
all 56961
imp 56962 89
ind 310
= 59 183
imp 56965 89
all 56966
imp 56967 89
imp 2546 56968
imp 259 56969
all 56970
imp 117 89
imp 56971 56972
imp 56973 89
imp 56974 89
imp 250 56975
imp 56976 89
spec 56961 208 5350
spec 196 0 5350
spec 13622 1 13623
spec 13621 0 56980
mp 259 56981 5350
mp 2546 56982 5350
mp 4115 56979 56983
intro 56984
dne 56985
intro 56986
intro 56987
gen 56988
mp 56971 5350 56989
mp 117 56990 51530
intro 56991
mp 56974 56772 56992
intro 56993
mp 56977 56978 56994
intro 56995
mp 56963 56964 56996
= 8 591
imp 56998 89
all 56999
imp 57000 89
imp 57001 298
imp 259 57002
all 57003
imp 665 89
imp 57004 57005
imp 57006 89
imp 57007 89
imp 259 57008
imp 57009 89
imp 57010 89
all 57011
imp 57012 89
* 5 183
= 246 57014
imp 57015 89
all 57016
imp 57017 89
* 17 313
= 59 57019
imp 57020 89
all 57021
imp 57022 89
imp 42130 57023
imp 259 57024
all 57025
= 128 57014
imp 57027 89
all 57028
imp 57029 89
imp 57030 89
imp 57026 57031
imp 57032 89
imp 57033 89
imp 57018 57034
imp 57035 89
spec 57011 56323 5350
spec 266 1 5350
spec 265 6 57038
mp 259 57039 5350
spec 250 5 5350
mp 21459 57040 57041
mp 57018 5350 57042
imp 56888 89
spec 36267 183 36269
imp 393 446
imp 259 57046
spec 57047 1 5350
mp 259 57048 5350
spec 281 17 37239
spec 224 183 52215
mp 42130 57051 5350
mp 57044 57052 5350
mp 317 57050 57053
mp 294 57049 57054
mp 298 57045 57055
mp 57023 5350 57056
intro 57057
= 64 57014
spec 57021 5 5350
= 27660 57019
subst 2969 1 183 5350 24371
* 1 313
= 318 57063
spec 66 183 5350
spec 57064 5 57065
subst 57061 183 1 57062 57066
mp 57059 57060 57067
intro 57068
mp 57023 5350 57069
intro 57070
mp 57044 57058 57071
intro 57072
dne 57073
intro 57074
intro 57075
gen 57076
mp 57026 5350 57077
= 8 57014
imp 57079 89
all 57080
imp 57081 89
spec 36405 1 36406
spec 33912 56323 57083
mp 136 57084 5350
spec 289 1 5350
spec 288 6 57086
mp 21459 57087 57041
mp 57082 57085 57088
mp 57030 57078 57089
intro 57090
mp 57033 57043 57091
intro 57092
mp 57036 57037 57093
intro 57094
intro 57095
mp 136 5350 5350
intro 57097
intro 57098
mp 303 5350 57099
intro 57100
dne 57101
mp 136 57096 57102
intro 57103
mp 301 5350 5350
intro 57105
intro 57106
mp 303 5350 57107
intro 57108
dne 57109
mp 301 57104 57110
intro 57111
mp 304 5350 5350
intro 57113
intro 57114
mp 306 5350 57115
intro 57116
dne 57117
mp 304 57112 57118
intro 57119
mp 306 5350 50917
intro 57121
dne 57122
mp 259 57120 57123
intro 57124
mp 307 57125 5350
mp 57013 5350 57126
intro 57127
gen 57128
mp 309 5350 57129
intro 57130
dne 57131
intro 57132
gen 57133
mp 56952 56997 57134
gen 57135
mp 312 56939 57136
intro 57137
+ 24202 1
= 57139 69
imp 57140 89
all 57141
imp 57142 89
= 25 24202
imp 57144 89
all 57145
imp 57146 89
= 128 53552
imp 57148 89
all 57149
imp 57150 89
+ 53552 1
= 57152 5
imp 57153 89
all 57154
imp 57155 89
imp 57156 136
imp 57151 57157
spec 33913 24201 33914
spec 57158 59 57159
= 5 24201
spec 52218 24201 52219
mp 57161 57162 46940
mp 57147 57160 57163
= 57152 163
imp 57165 89
all 57166
imp 57167 89
imp 259 57168
imp 37140 57169
= 162 2654
imp 57171 89
all 57172
imp 57173 89
imp 123 57174
imp 25274 57175
all 57176
= 37675 163
imp 57178 89
all 57179
imp 57180 89
imp 123 57181
imp 33987 57182
all 57183
all 57184
spec 172 5 5350
spec 57185 5 57186
spec 57177 51 57187
spec 57170 1 57188
mp 33740 57189 33927
mp 259 57190 5350
mp 57143 57164 57191
intro 57192
gen 57193
gen 57194
mp 290 57138 57195
intro 57196
+ 35636 1
= 57198 33797
imp 57199 89
all 57200
imp 57201 89
= 35758 18
imp 57203 89
all 57204
imp 57205 89
imp 57206 3101
all 57207
spec 181 5 5350
spec 57208 1 57209
spec 179 51 57210
= 184 33797
imp 57212 89
all 57213
imp 57214 89
= 57198 183
imp 57216 89
all 57217
imp 57218 89
+ 35568 1
= 57220 313
imp 57221 89
all 57222
imp 57223 89
= 57220 5
imp 57225 89
all 57226
imp 57227 89
imp 33782 57228
imp 57224 57229
+ 35570 1
= 57231 17
imp 57232 89
all 57233
imp 57234 89
= 57231 5
imp 57236 89
all 57237
imp 57238 89
imp 123 57239
imp 57235 57240
all 57241
spec 140 33797 5350
spec 57242 6 57243
spec 57230 33794 57244
= 33797 6
imp 35638 57228
spec 125 33797 5350
spec 57247 6 57248
subst 56888 6 33757 35652 56890
subst 35638 33757 6 57250 35635
mp 57246 57249 57251
mp 57219 57245 57252
= 7 33797
imp 57254 89
all 57255
imp 57256 89
imp 201 33782
imp 38103 57258
spec 46517 208 46518
spec 57259 33794 57260
mp 188 57261 5350
= 208 33794
spec 33791 33794 33792
subst 33798 33794 246 33796 33813
subst 33790 246 33794 57265 33815
mp 57263 57264 57266
mp 57257 57262 57267
mp 57215 57253 57268
mp 57202 57211 57269
intro 57270
gen 57271
gen 57272
mp 283 57197 57273
intro 57274
= 2656 378
imp 57276 89
all 57277
imp 57278 89
* 127 64
= 57280 69
spec 57277 64 5350
* 142 33128
= 57283 1
subst 34541 268 17 5350 34544
spec 37023 5 37024
subst 34523 34519 57280 57286 34544
subst 57284 34519 69 57285 57287
mp 57281 57282 57288
intro 57289
mp 57279 5350 57290
intro 57291
gen 57292
mp 271 5350 57293
intro 57294
dne 57295
intro 57296
gen 57297
gen 57298
gen 57299
mp 280 57275 57300
intro 57301
+ 24199 1
= 57303 69
imp 57304 89
all 57305
imp 57306 89
= 246 24199
imp 57308 89
all 57309
imp 57310 89
= 57303 5
imp 57312 89
all 57313
imp 57314 89
imp 57315 259
imp 57311 57316
spec 13622 24199 13623
spec 57317 59 57318
= 51 24199
imp 24198 259
spec 125 51 5350
spec 57321 24199 57322
mp 57320 57323 24495
mp 57311 57319 57324
= 57303 163
imp 57326 89
all 57327
imp 57328 89
imp 259 57329
imp 523 57330
= 52403 2654
imp 57332 89
all 57333
imp 57334 89
imp 123 57335
imp 389 57336
all 57337
spec 52418 5 52419
spec 57338 51 57339
spec 57331 1 57340
mp 255 57341 5350
mp 259 57342 5350
mp 57307 57325 57343
intro 57344
intro 57345
gen 57346
gen 57347
mp 267 57302 57348
intro 57349
gen 38383
mp 251 57350 57351
intro 57352
imp 132 89
= 236 235
= 235 36882
imp 57356 37291
imp 1337 57357
= 36882 236
imp 57359 2762
imp 3101 57360
all 57361
spec 241 5 5350
spec 57362 17 57363
spec 57358 1 57364
imp 57005 393
spec 221 17 5350
spec 57366 5 57367
mp 57354 57368 5350
mp 405 57365 57369
* 127 6
= 1 57371
refl 235
law 57373
subst 57372 235 236 5350 57374
mp 57355 57370 57375
subst 2592 5 17 57376 16401
mp 37 5350 57377
intro 57378
= 36882 235
imp 57380 42169
imp 147 57381
* 142 208
= 57383 236
imp 57384 37890
imp 3095 57385
all 57386
spec 241 17 5350
spec 57387 5 57388
spec 57382 1 57389
mp 132 57390 5350
mp 237 57391 5350
mp 37 5350 57392
intro 57393
mp 57354 57379 57394
intro 57395
dne 57396
intro 57397
gen 57398
gen 57399
gen 57400
mp 245 57353 57401
intro 57402
= 56323 0
= 142 143
= 1 43008
refl 37624
law 57407
subst 57406 37624 127 37626 57408
subst 57405 0 1 36351 57409
subst 27775 128 17 5350 57410
intro 57411
= 56884 0
= 45470 0
imp 57414 206
spec 233 64 5350
spec 57415 1 57416
+ 33128 5
= 57418 1
= 1 57014
mulS 1 5
law 57421
refl 56323
law 57423
subst 57420 56323 56884 57422 57424
subst 57419 56323 0 5350 57425
mp 57413 57417 57426
mp 206 57412 57427
intro 57428
+ 57371 56323
+ 57371 0
= 57430 57431
+ 1 57014
= 57433 15799
= 57014 0
imp 57434 57435
+ 1 57019
= 57437 13
= 57019 5
imp 57438 57439
all 57440
spec 46 56323 5350
spec 57441 0 57442
spec 57436 57371 57443
* 142 183
+ 57445 57014
= 57446 1
* 128 6
* 33186 183
= 57449 1
* 17 6
* 127 183
= 57452 1
+ 57445 0
= 1 57454
add0 57371
law 57456
refl 57431
law 57458
subst 57455 57431 57371 57457 57459
= 1 57445
refl 57371
law 57462
subst 57461 57371 57451 5350 57463
subst 57453 57371 57431 57460 57464
* 1 183
= 57449 57466
refl 57448
law 57468
subst 57467 128 17 5350 57469
subst 57450 57451 57431 57465 57470
+ 33133 127
+ 64 57472
+ 1 57473
= 1 57449
* 40544 33757
+ 5 142
* 57477 33767
= 57478 1
+ 1 64
+ 57480 57472
+ 55377 1
+ 5 45470
= 57482 57483
spec 22 64 52786
spec 57484 57472 57485
* 1 33757
* 127 33757
+ 57487 57488
* 5 33767
* 142 33767
+ 57490 57491
= 57492 1
+ 57480 57488
+ 55377 57491
= 57495 57482
= 57491 1
+ 127 33133
spec 33197 33133 33198
+ 53552 163
+ 36489 161
= 57501 1
+ 127 163
+ 142 161
= 57504 143
refl 57503
law 57506
subst 57505 163 33133 33158 57507
= 57501 33177
spec 53 127 5350
refl 57500
law 57511
subst 57509 53552 127 57510 57512
subst 57502 57503 57498 57508 57513
* 142 246
+ 36489 2656
= 57515 57516
spec 55444 51 55445
spec 57517 5 57518
subst 57497 57500 57498 57514 57519
subst 57497 57498 57472 57499 57520
refl 57494
law 57522
subst 57496 57488 57472 57521 57523
+ 1 57491
= 57492 57525
= 57490 1
+ 52 64
+ 24201 33128
+ 1 33128
= 57529 57530
refl 57528
law 57532
subst 57531 52 1 35816 57533
spec 35823 5 35824
subst 57527 57528 57480 57534 57535
refl 57489
law 57537
subst 57526 57487 57480 57536 57538
subst 57493 57494 57481 57524 57539
* 57477 1
+ 59 2656
= 57541 57542
spec 79 127 19889
spec 57543 33757 57544
subst 57479 57489 57481 57540 57545
subst 57479 57481 57474 57486 57546
* 40544 6
* 57477 183
= 57549 57541
refl 57548
law 57551
subst 57550 6 33757 35652 57552
spec 33197 1 33198
subst 57467 128 40544 57554 57469
subst 57450 57548 57476 57553 57555
subst 57450 57476 57474 57547 57556
subst 57475 57448 57474 57557 57469
+ 57472 57480
+ 2888 142
+ 57560 55377
= 57561 1
+ 64 127
+ 1 57563
+ 33133 57564
+ 33128 142
+ 5 57566
+ 2888 57567
= 57568 1
+ 33133 57563
+ 1 57570
+ 2888 57566
+ 5 57572
= 57573 8
+ 2888 45470
+ 33128 33139
= 57575 57576
spec 55565 64 55566
spec 57577 127 57578
refl 57571
law 57580
subst 57574 57570 57473 57579 57581
spec 55565 1 55566
spec 54626 57563 57583
subst 57569 57571 57474 57582 57584
+ 127 57480
+ 33133 57586
+ 142 55377
+ 2888 57588
= 57589 33139
= 57588 1
+ 127 64
+ 1 57592
+ 142 33128
+ 5 57594
= 57595 8
spec 33197 64 33198
refl 57593
law 57598
subst 57596 57592 57563 57597 57599
spec 35741 64 53197
subst 57591 57593 57564 57600 57601
refl 57587
law 57603
subst 57590 57586 57564 57602 57604
+ 57560 1
+ 2888 143
= 57606 57607
+ 36605 5
+ 57609 1
= 57610 55562
all 57611
spec 23 33133 5350
spec 57612 127 57613
spec 57608 57480 57614
subst 57562 57587 57565 57605 57615
subst 57562 57565 57474 57585 57616
+ 57472 56323
+ 57560 57014
= 57619 57606
= 57014 1
= 57014 59
subst 57622 6 33757 35652 57424
subst 57621 57487 57480 57536 57623
refl 57618
law 57625
subst 57620 56323 57480 57624 57626
= 57446 57433
= 57445 1
= 57445 2656
subst 57630 6 33757 35652 57463
subst 57629 57488 57472 57521 57631
refl 57430
law 57633
subst 57628 57371 57472 57632 57634
subst 57447 57618 57559 57627 57635
subst 57447 57559 57474 57617 57636
subst 57447 57474 57448 57558 57637
subst 57447 57448 57431 57471 57638
mp 57432 57444 57639
mp 57404 57429 57640
mp 42169 5350 57641
intro 57642
gen 57643
mp 131 5350 57644
intro 57645
dne 57646
intro 57647
intro 57648
gen 57649
gen 57650
gen 57651
mp 242 57403 57652
intro 57653
+ 5 208
= 57655 0
= 208 0
imp 57656 57657
imp 232 57658
all 57659
= 15799 0
imp 57661 1910
ind 232
mp 57662 57663 38356
= 9 0
nz 8
law 57666
s 18
= 57668 1
+ 17 6
= 1 57670
addS 5 1
law 57672
refl 57655
law 57674
subst 57671 57655 9 57673 57675
subst 57669 57655 0 5350 57676
mp 57665 57667 57677
intro 57678
dne 57679
intro 57680
intro 57681
gen 57682
mp 57660 57664 57683
gen 57684
mp 234 57654 57685
intro 57686
spec 49716 1 49717
mp 123 57688 5350
mp 202 57689 5350
mp 201 46520 57690
mp 219 57691 5350
mp 42939 46514 57692
intro 57693
dne 57694
intro 57695
intro 57696
gen 57697
gen 57698
mp 230 57687 57699
intro 57700
spec 1329 1 5350
= 42259 1
= 1 148
refl 150
law 57705
subst 57704 150 17 5350 57706
subst 2573 17 150 57707 16505
= 42259 143
+ 51 40544
+ 127 208
+ 142 6
= 1 57712
= 57712 1
+ 142 33757
= 57715 1
+ 51 33186
= 57717 246
refl 35737
law 57719
subst 57718 128 40544 57554 57720
spec 35624 1 35630
subst 57716 35737 57710 57721 57722
= 57712 143
refl 57711
law 57725
subst 57724 208 246 33815 57726
subst 57714 35736 57710 57723 57727
subst 57713 57711 57710 57728 57726
+ 35734 5
= 57730 1
+ 35734 1
= 57732 35623
spec 43800 127 43801
spec 57733 1 57734
subst 57731 35737 57710 57721 57735
= 42259 13
refl 695
law 57738
subst 57737 313 33837 53698 57739
subst 57703 33838 57710 57736 57740
subst 57703 57710 57711 57729 57741
subst 57709 208 5 39653 57742
subst 57703 150 17 57708 57743
mp 747 57702 57744
intro 57745
mp 1331 5350 57746
intro 57747
gen 57748
mp 211 41674 57749
intro 57750
dne 57751
mp 750 5350 57752
intro 57753
= 127 128
= 1 37624
refl 35373
law 57757
subst 57756 35373 17 35375 57758
subst 57755 0 1 36351 57759
subst 24197 25 5 5350 57760
mp 37 5350 57761
intro 57762
dne 57763
mp 750 5350 57764
intro 57765
mp 207 57754 57766
intro 57767
dne 57768
mp 750 5350 57769
intro 57770
gen 57771
mp 122 5350 57772
intro 57773
dne 57774
intro 57775
intro 57776
gen 57777
gen 57778
mp 226 57701 57779
intro 57780
imp 946 42074
all 57782
imp 221 57783
all 57784
imp 112 89
imp 57786 2546
all 57787
ind 221
mp 112 5350 36417
intro 57790
dne 57791
intro 57792
gen 57793
mp 57788 57789 57794
spec 190 1 5350
spec 189 17 57796
spec 57366 1 5350
imp 665 38074
spec 190 17 5350
spec 57799 1 57800
mp 136 57801 5350
subst 38050 208 5 39653 57802
mp 750 5350 57803
intro 57804
mp 302 57798 57805
mp 294 57797 57806
subst 57001 208 5 39653 57807
mp 37166 5350 57808
intro 57809
gen 57810
mp 211 41674 57811
intro 57812
dne 57813
mp 42074 5350 57814
intro 57815
spec 112 6 5350
subst 42130 0 1 36351 57817
mp 42074 5350 57818
intro 57819
mp 207 57816 57820
intro 57821
dne 57822
intro 57823
gen 57824
intro 57825
gen 57826
mp 57785 57795 57827
mp 222 57781 57828
intro 57829
imp 57657 89
= 6 208
imp 57832 89
all 57833
imp 57834 89
imp 57831 57835
imp 213 57836
all 57837
imp 1910 89
= 0 208
imp 57840 89
all 57841
imp 57842 89
imp 57839 57843
ind 213
mp 1910 5350 22818
intro 57846
dne 57847
intro 57848
mp 57844 57845 57849
= 208 208
spec 57833 1 5350
refl 208
law 57853
mp 57851 57852 57854
intro 57855
intro 57856
intro 57857
gen 57858
mp 57838 57850 57859
mp 214 57830 57860
intro 57861
spec 125 1 5350
spec 124 5 57863
subst 2592 5 1 5350 16401
mp 2969 57864 57865
mp 219 46521 57866
mp 42939 46514 57867
intro 57868
intro 57869
gen 57870
gen 57871
mp 205 57862 57872
intro 57873
nz 1
law 57875
= 57655 33801
+ 1 6
= 57878 15799
= 6 0
imp 57879 57880
+ 1 183
= 57882 13
= 183 5
imp 57883 57884
all 57885
spec 46 208 5350
spec 57886 0 57887
spec 57881 5 57888
= 57670 1
= 1 35373
refl 33801
law 57892
subst 57891 33801 5 35642 57893
subst 55146 5 33801 57894 5350
+ 17 33757
= 57896 1
spec 35560 1 35566
subst 57897 43798 55143 55153 57898
= 57670 25
subst 57900 208 246 33815 57675
subst 57890 54132 55143 57899 57901
subst 57890 55143 7 55163 57902
subst 57890 7 33801 57895 57903
mp 57877 57889 57904
mp 57657 57876 57905
mp 89 5350 57906
intro 57907
gen 57908
mp 194 5350 57909
intro 57910
dne 57911
intro 57912
gen 57913
mp 197 57874 57914
intro 57915
spec 38101 1 5350
+ 313 5
= 57918 208
= 1 150
refl 25
law 57921
subst 57920 25 5 5350 57922
subst 2592 5 25 57923 16401
= 57918 1
+ 51 42
s 25
= 1 35547
= 35547 1
+ 42 51
= 35554 1
+ 1 33767
spec 54133 17 54135
+ 1 35636
= 35569 8
refl 57934
law 57936
subst 57935 35636 33767 55509 57937
+ 35550 1
= 57939 35562
spec 22 17 52786
spec 57940 51 57941
subst 57931 57934 57932 57938 57942
subst 57931 57932 57926 57933 57943
s 42
= 1 35554
+ 42 0
s 57947
= 35590 208
add0 42
law 57950
refl 57948
law 57952
subst 57949 57947 42 57951 57953
addS 42 0
law 57955
subst 57931 57948 57945 57954 57956
refl 57930
law 57958
subst 57946 57930 57945 57957 57959
= 35547 208
refl 57927
law 57962
subst 57961 25 42 41226 57963
subst 57929 57945 57930 57960 57964
subst 57929 57930 57926 57944 57965
subst 57928 57927 57926 57966 57963
+ 33837 5
= 57968 1
= 35616 246
refl 35559
law 57971
subst 57970 25 42 41226 57972
= 33838 35737
spec 43800 17 43801
spec 57974 1 57975
subst 57969 35559 57926 57973 57976
= 57918 13
refl 184
law 57979
subst 57978 183 33767 55522 57980
subst 57925 33772 57926 57977 57981
subst 57925 57926 57927 57967 57982
subst 57919 25 5 57924 57983
mp 185 57917 57984
intro 57985
mp 38103 5350 57986
intro 57987
gen 57988
mp 122 5350 57989
intro 57990
dne 57991
intro 57992
gen 57993
gen 57994
mp 191 57916 57995
intro 57996
spec 145 1 5350
+ 128 5
= 57999 18
= 35758 128
imp 58001 33996
= 50477 8
imp 58003 34043
all 58004
spec 40 128 5350
spec 58005 17 58006
spec 58002 5 58007
+ 33186 17
= 58009 1
+ 1 35550
+ 148 5
= 1 58012
= 58012 1
+ 2453 5
= 58015 1
+ 5 40544
spec 32 127 53061
+ 17 33186
= 58019 25
refl 35562
law 58021
subst 58020 128 40544 57554 58022
spec 35579 1 35583
subst 58016 35562 58017 58023 58024
subst 58016 58017 58011 58018 58025
= 58012 13
refl 174
law 58028
subst 58027 150 35550 35606 58029
subst 58014 57939 58011 58026 58030
subst 58013 174 58011 58031 58029
+ 40544 5
+ 57477 17
= 58034 1
+ 1 150
+ 5 148
= 58037 8
refl 58036
law 58039
subst 58038 150 35550 35606 58040
+ 57477 1
= 58042 35740
spec 22 127 52786
spec 58043 5 58044
subst 58035 58036 58011 58041 58045
= 58009 42
refl 57999
law 58048
subst 58047 128 40544 57554 58049
subst 58010 58033 58011 58046 58050
subst 58010 58011 174 58032 58051
subst 58010 174 18 5350 58052
mp 58000 58008 58053
mp 129 57998 58054
intro 58055
mp 147 5350 58056
intro 58057
gen 58058
mp 177 5350 58059
intro 58060
dne 58061
intro 58062
gen 58063
gen 58064
gen 58065
mp 182 57997 58066
intro 58067
+ 14202 1
= 58069 161
imp 58070 89
all 58071
imp 58072 89
= 25089 14202
imp 58074 89
all 58075
imp 58076 89
+ 33133 2656
+ 14202 58078
= 58079 161
spec 58075 58078 5350
+ 2888 64
+ 14238 58082
= 58083 33147
= 1 34090
refl 505
law 58086
subst 58085 505 142 5350 58087
subst 3085 142 505 58088 38211
* 34090 5
+ 2888 58090
+ 14238 58091
* 34090 1
= 58092 58093
= 1 33186
refl 128
law 58096
subst 58095 128 17 5350 58097
subst 2573 17 128 58098 16505
= 58092 1
+ 33133 36605
+ 19892 58101
+ 64 58102
* 505 128
* 34090 33186
= 1 58105
= 58105 1
+ 5 394
* 58108 40544
+ 17 542
* 58110 57477
= 58111 1
+ 64 33133
+ 19892 36605
+ 58113 58114
+ 33128 2888
+ 14194 36614
+ 58116 58117
= 58118 1
+ 33133 58114
+ 64 58120
+ 2888 58117
+ 33128 58122
= 58123 45470
+ 2888 40410
+ 14194 33139
= 58125 58126
spec 55565 19892 55566
spec 58127 36605 58128
refl 58121
law 58130
subst 58124 58120 58102 58129 58131
+ 58116 1
= 58133 57576
spec 46351 33133 46352
spec 58134 58114 58135
subst 58119 58121 58103 58132 58136
* 5 40544
* 394 40544
+ 58138 58139
* 17 57477
* 542 57477
+ 58141 58142
= 58143 1
+ 58113 58139
+ 58116 58142
= 58146 58133
= 58142 1
+ 2373 14202
+ 2469 14238
= 58150 1
+ 19892 14202
+ 14194 14238
= 58153 40410
refl 58152
law 58155
subst 58154 14202 36605 45240 58156
+ 1 14238
= 58150 58158
refl 58149
law 58160
subst 58159 2373 19892 39948 58161
subst 58151 58152 58114 58157 58162
* 542 8
+ 2469 2471
= 58164 58165
spec 39460 1 39461
spec 58166 127 58167
subst 58148 58149 58114 58163 58168
refl 58145
law 58170
subst 58147 58139 58114 58169 58171
+ 1 58142
= 58143 58173
= 58141 1
+ 59 33133
+ 69 2888
= 58177 33140
refl 58176
law 58179
subst 58178 59 64 34557 58180
spec 72 127 45880
subst 58175 58176 58113 58181 58182
refl 58140
law 58184
subst 58174 58138 58113 58183 58185
subst 58144 58145 58115 58172 58186
* 58110 1
+ 70 2471
= 58188 58189
spec 45512 394 45513
spec 58190 40544 58191
subst 58112 58140 58115 58187 58192
subst 58112 58115 58103 58137 58193
* 58108 128
* 58110 33186
= 58196 58188
refl 58195
law 58198
subst 58197 128 40544 57554 58199
* 1 33186
= 58105 58201
spec 15750 5 15751
refl 58104
law 58204
subst 58202 505 58108 58203 58205
subst 58107 58195 58109 58200 58206
subst 58107 58109 58103 58194 58207
subst 58106 58104 58103 58208 58205
+ 19892 33133
+ 64 58210
+ 36605 58211
+ 14194 2888
+ 33128 58213
+ 36614 58214
= 58215 1
+ 36605 58210
+ 64 58217
+ 36614 58213
+ 33128 58219
= 58220 45470
= 58219 1
+ 36605 33133
+ 19892 58223
+ 36614 2888
+ 14194 58225
= 58226 40410
+ 36614 1
+ 1 36614
= 58228 58229
spec 15 36605 5350
spec 58230 33133 58231
refl 58224
law 58233
subst 58227 58223 58101 58232 58234
+ 36614 40410
+ 14194 58228
= 58236 58237
+ 36709 8
+ 36709 1
+ 5 58240
= 58239 58241
all 58242
spec 34 36605 5350
spec 58243 19892 58244
spec 58238 33133 58245
subst 58222 58224 58102 58235 58246
refl 58218
law 58248
subst 58221 58217 58102 58247 58249
+ 36614 45470
+ 33128 58228
= 58251 58252
spec 58243 64 58244
spec 58253 58210 58254
subst 58216 58218 58103 58250 58255
* 505 1
+ 33133 58257
+ 36605 58258
+ 36614 58091
= 58260 58228
= 58091 1
+ 64 19892
+ 33133 58263
+ 33128 14194
+ 2888 58265
= 58266 1
+ 33133 19892
+ 64 58268
+ 2888 14194
+ 33128 58270
= 58271 45470
spec 33141 19892 33142
refl 58269
law 58274
subst 58272 58268 58210 58273 58275
spec 57577 19892 57578
subst 58267 58269 58211 58276 58277
= 58091 33139
= 58090 1
* 58108 1
* 58110 5
= 58282 1
+ 59 2373
+ 69 2469
= 58285 1
+ 64 2373
+ 33128 2469
= 58288 45470
refl 58287
law 58290
subst 58289 2373 19892 39948 58291
= 58285 39429
refl 58284
law 58294
subst 58293 59 64 34557 58295
subst 58286 58287 58263 58292 58296
spec 58190 1 58191
subst 58283 58284 58263 58297 58298
= 58090 64
refl 58257
law 58301
subst 58300 505 58108 58203 58302
subst 58280 58281 58263 58299 58303
refl 58258
law 58305
subst 58279 58257 58263 58304 58306
subst 58262 58264 58211 58278 58307
refl 58259
law 58309
subst 58261 58258 58211 58308 58310
+ 1 58091
= 58092 58312
+ 14202 58258
refl 58314
law 58315
subst 58313 14202 36605 45240 58316
subst 58100 58259 58212 58311 58317
subst 58100 58212 58103 58256 58318
subst 58100 58103 58104 58209 58319
subst 58094 128 17 58099 58320
subst 58084 505 142 58089 58321
mp 58080 58081 58322
intro 58323
mp 58077 5350 58324
intro 58325
gen 58326
mp 131 5350 58327
intro 58328
dne 58329
mp 58073 5350 58330
intro 58331
gen 58332
mp 146 5350 58333
intro 58334
dne 58335
intro 58336
intro 58337
gen 58338
gen 58339
gen 58340
gen 58341
mp 173 58068 58342
intro 58343
+ 752 1
= 58345 148
imp 58346 89
all 58347
imp 58348 89
+ 3009 1
= 58350 752
imp 58351 89
all 58352
imp 58353 89
+ 752 8
= 58355 148
spec 58352 8 5350
+ 3009 18
= 58358 40544
+ 34090 1
= 58358 58360
= 58358 1
+ 5 35671
+ 1 58363
+ 505 128
+ 34090 33186
= 1 58366
= 58366 1
+ 58108 40544
+ 58110 57477
= 58370 1
+ 1 35671
+ 5 58372
spec 32 35671 53061
+ 394 40544
+ 5 58375
+ 542 57477
+ 17 58377
= 58378 25
= 58377 1
+ 1 752
+ 5 3009
= 58382 8
spec 15750 127 15751
refl 58381
law 58385
subst 58383 752 35671 58384 58386
spec 15653 1 15654
spec 41182 127 58388
subst 58380 58381 58372 58387 58389
refl 58376
law 58391
subst 58379 58375 58372 58390 58392
+ 58110 1
+ 17 1205
= 58394 58395
spec 35581 394 35582
spec 58396 40544 58397
subst 58371 58376 58373 58393 58398
subst 58371 58373 58364 58374 58399
+ 58108 128
+ 58110 33186
= 58402 58394
refl 58401
law 58404
subst 58403 128 40544 57554 58405
+ 1 33186
= 58366 58407
refl 58365
law 58409
subst 58408 505 58108 58203 58410
subst 58368 58401 58369 58406 58411
subst 58368 58369 58364 58400 58412
subst 58367 58365 58364 58413 58410
+ 35671 13
+ 40378 19885
= 58416 1
+ 1 58108
+ 127 58418
+ 5 58110
+ 142 58420
= 58421 1
+ 127 58108
+ 1 58423
+ 142 58110
+ 5 58425
= 58426 8
+ 142 25
= 58428 35578
spec 35628 5 35629
spec 58429 394 58430
refl 58424
law 58432
subst 58427 58423 58363 58431 58433
spec 35741 58108 53197
subst 58422 58424 58364 58434 58435
+ 394 13
+ 127 58437
+ 542 19885
+ 142 58439
= 58440 143
= 58439 1
+ 1 505
+ 5 34090
= 58444 8
refl 58443
law 58446
subst 58445 505 58108 58203 58447
spec 41182 5 58388
subst 58442 58443 58418 58448 58449
refl 58438
law 58451
subst 58441 58437 58418 58450 58452
+ 40378 1
+ 142 1205
= 58454 58455
= 39194 35625
all 58457
spec 23 127 5350
spec 58458 394 58459
spec 58456 13 58460
subst 58417 58438 58419 58453 58461
subst 58417 58419 58364 58436 58462
+ 35671 8
+ 40378 18
= 58465 58454
refl 58464
law 58467
subst 58466 8 13 19896 58468
+ 1 18
= 58358 58470
refl 58355
law 58472
subst 58471 752 35671 58384 58473
subst 58362 58464 58415 58469 58474
subst 58362 58415 58364 58463 58475
subst 58362 58364 58365 58414 58476
subst 58361 128 17 58099 58477
subst 58359 505 142 58089 58478
mp 58356 58357 58479
intro 58480
mp 58354 5350 58481
intro 58482
gen 58483
mp 131 5350 58484
intro 58485
dne 58486
mp 58349 5350 58487
intro 58488
gen 58489
mp 146 5350 58490
intro 58491
dne 58492
intro 58493
intro 58494
gen 58495
gen 58496
gen 58497
gen 58498
mp 160 58344 58499
intro 58500
= 35739 17
spec 33985 8 5350
+ 394 18
= 58504 1
= 58504 13
= 1 34042
subst 58507 33186 127 5350 50593
subst 6950 127 33186 58508 27841
+ 1 57477
+ 34042 5
= 1 58511
= 58511 1
+ 40330 5
= 58514 1
+ 5 33196
spec 32 142 53061
+ 17 505
= 58518 25
spec 35749 1 35750
refl 35740
law 58521
subst 58519 143 33196 58520 58522
+ 40330 1
+ 17 1797
= 58524 58525
spec 35581 142 35582
spec 58526 1 58527
subst 58515 35740 58516 58523 58528
subst 58515 58516 58510 58517 58529
= 58511 13
spec 35749 5 35750
refl 35758
law 58533
subst 58531 33186 57477 58532 58534
subst 58513 58042 58510 58530 58535
subst 58512 35758 58510 58536 58534
+ 142 13
+ 394 19885
= 58539 1
+ 5 34042
= 58541 8
refl 58407
law 58543
subst 58542 33186 57477 58532 58544
spec 41183 1 41184
spec 35627 5 58546
subst 58540 58407 58510 58545 58547
= 58504 1797
refl 35739
law 58550
subst 58549 8 13 19896 58551
subst 58505 58538 58510 58548 58552
subst 58505 58510 35758 58537 58553
subst 58506 33186 127 58509 58554
subst 58505 128 17 58099 58555
mp 58502 58503 58556
intro 58557
mp 33987 5350 58558
intro 58559
gen 58560
mp 131 5350 58561
intro 58562
dne 58563
mp 3101 5350 58564
intro 58565
gen 58566
mp 131 5350 58567
intro 58568
dne 58569
intro 58570
intro 58571
gen 58572
gen 58573
gen 58574
mp 141 58501 58575
intro 58576
spec 121 0 5350
= 35373 1
subst 58579 5 1 5350 35642
mp 39803 58578 58580
intro 58581
intro 58582
gen 58583
gen 58584
mp 126 58577 58585
intro 58586
= 33794 208
spec 115 51 5350
= 1 6
subst 58590 208 246 33815 57854
subst 33799 246 208 58591 33796
mp 58588 58589 58592
intro 58593
gen 58594
mp 118 58587 58595
intro 58596
spec 110 1 5350
mp 3 58598 37820
intro 58599
gen 58600
mp 113 58597 58601
intro 58602
= 15799 1
spec 105 0 5350
mp 58604 58605 33805
intro 58606
gen 58607
mp 108 58603 58608
intro 58609
* 1 0
= 58611 0
spec 100 0 5350
mul0 1
law 58614
mp 58612 58613 58615
intro 58616
gen 58617
mp 103 58610 58618
intro 58619
spec 95 1 5350
mp 56 58621 27851
intro 58622
gen 58623
mp 98 58620 58624
intro 58625
spec 90 51 5350
mp 53 58627 35816
intro 58628
gen 58629
mp 93 58626 58630
intro 58631
* 69 208
* 17 236
= 58633 58634
imp 84 58635
all 58636
* 5 58611
= 1962 58638
ind 84
* 69 0
= 58641 1
= 1 38342
refl 58611
law 58644
subst 58643 58611 0 58615 58645
subst 46541 0 58611 58646 46559
subst 13609 38342 58638 58647 46564
mul0 59
law 58649
subst 58642 0 58638 58648 58650
mp 58639 58640 58651
* 378 6
= 58653 1
+ 82 69
* 378 5
+ 58656 378
= 58657 1
+ 83 69
+ 55804 378
= 58660 1
+ 59 5
* 17 58662
+ 69 17
* 127 58664
= 58665 268
= 1 57451
mulS 5 1
law 58668
refl 236
law 58670
subst 58667 236 58662 58669 58671
refl 58663
law 58673
subst 58666 58662 236 58672 58674
= 1 58665
* 127 2559
+ 55804 268
= 58677 58678
spec 53564 59 53565
spec 58679 5 58680
subst 58676 58663 58659 58681 58674
subst 58661 58663 58634 58675 58682
= 58657 33154
refl 58655
law 58685
subst 58684 82 83 5350 58686
subst 58658 58659 58634 58683 58687
mulS 69 1
law 58689
subst 58654 58655 58634 58688 58690
intro 58691
gen 58692
mp 58637 58652 58693
gen 58694
gen 58695
mp 87 58632 58696
intro 58697
= 33130 1
* 1 18
* 5 2439
= 58701 1
+ 27660 64
= 33138 1
+ 70 64
+ 163 33128
= 58706 36384
spec 66 1 5350
spec 65 5 58708
refl 58705
law 58710
subst 58707 64 59 58709 58711
= 33138 57530
spec 65 17 58708
refl 58703
law 58715
subst 58713 27660 70 58714 58716
subst 58704 58705 77 58712 58717
spec 35807 5 35809
subst 58702 58703 77 58718 58719
* 2439 1
* 1 2439
= 58721 58722
spec 66 18 5350
spec 58723 1 58724
subst 58699 58700 77 58720 58725
gen 58726
gen 58727
gen 58728
mp 81 58698 58729
intro 58730
* 17 57655
+ 69 235
= 58732 58733
imp 72 58734
all 58735
* 5 15799
+ 59 38342
= 58737 58738
ind 72
* 17 33801
= 58741 1
= 69 1
+ 59 0
+ 69 0
= 58745 2559
refl 58744
law 58747
subst 58746 0 38342 46564 58748
= 1 58745
add0 59
law 58751
subst 58750 58744 59 58752 58748
subst 58743 58744 58738 58749 58753
= 58741 70
refl 58737
law 58756
subst 58755 15799 1 33805 58757
subst 58742 59 58738 58754 58758
mp 58739 58740 58759
* 127 57670
= 58761 1
* 17 9
* 127 57668
= 58764 1
+ 68 17
* 127 18
+ 58767 127
= 58768 1
+ 71 17
+ 378 163
+ 58771 127
= 58772 1
+ 70 17
+ 69 58774
+ 163 127
+ 378 58776
= 58777 2716
mulS 17 1
law 58779
subst 57372 235 58774 58780 57374
refl 58775
law 58782
subst 58778 58774 235 58781 58783
+ 58771 1
+ 378 36384
= 58785 58786
+ 37871 1
+ 2747 8
= 58788 58789
all 58790
spec 23 69 5350
spec 58791 70 58792
spec 58787 17 58793
subst 58773 58775 58733 58784 58794
= 58768 40544
refl 58766
law 58797
subst 58796 68 71 5350 58798
subst 58769 58770 58733 58795 58799
mulS 17 8
law 58801
subst 58765 58766 58733 58800 58802
= 58761 268
refl 58732
law 58805
subst 58804 57655 9 57673 58806
subst 58762 58763 58733 58803 58807
intro 58808
gen 58809
mp 58736 58760 58810
gen 58811
gen 58812
mp 75 58731 58813
intro 58814
= 236 56655
imp 65 58816
all 58817
= 58611 48
ind 65
= 38342 1
subst 36369 48 0 16523 36371
subst 58821 0 48 58822 58615
mp 58819 58820 58823
= 57451 1
= 58664 1
+ 64 5
= 1 49732
spec 62 1 5350
spec 61 5 58829
refl 56655
law 58831
subst 58828 56655 58827 58830 58832
= 58664 42
refl 58662
law 58835
subst 58834 59 64 5350 58836
subst 58826 58827 56655 58833 58837
subst 58825 58662 56655 58838 58669
intro 58839
gen 58840
mp 58818 58824 58841
gen 58842
mp 67 58815 58843
intro 58844
* 6 208
+ 236 208
= 58846 58847
imp 61 58848
all 58849
+ 58611 0
= 56773 58851
ind 61
= 56777 1
+ 38342 0
= 1 58855
add0 58611
law 58857
refl 58851
law 58859
subst 58856 58851 58611 58858 58860
subst 13609 58611 58851 58861 58646
subst 58854 0 58851 58862 56781
mp 58852 58853 58863
* 183 6
= 58865 1
+ 776 183
= 58867 1
+ 60 6
+ 69 5
+ 58870 183
= 58871 1
+ 60 5
s 58873
+ 58870 17
s 58875
= 58876 1
+ 58662 1
s 58878
+ 58664 5
s 58880
= 58881 1
+ 58662 208
+ 58664 6
= 58884 57878
refl 58883
law 58886
subst 58885 58662 236 58672 58887
= 1 58884
addS 58662 1
law 58890
subst 58889 58883 58879 58891 58887
subst 58882 58883 58847 58888 58892
= 58876 208
+ 58870 1
+ 2559 5
= 58895 58896
+ 475 1
+ 2716 5
= 58898 58899
all 58900
spec 29 59 5350
spec 58901 1 58902
spec 58897 5 58903
refl 58874
law 58905
subst 58894 58873 58878 58904 58906
subst 58877 58879 58847 58893 58907
addS 60 5
law 58909
subst 58872 58874 58847 58908 58910
= 58867 57882
subst 58912 58 60 5350 56897
subst 58868 58869 58847 58911 58913
mulS 6 1
law 58915
subst 58866 56895 58847 58914 58916
intro 58917
gen 58918
mp 58850 58864 58919
gen 58920
mp 63 58845 58921
intro 58922
* 51 208
= 58924 208
imp 56 58925
all 58926
* 51 0
= 58928 0
ind 56
mul0 51
law 58931
mp 58929 58930 58932
* 51 6
= 58934 1
+ 55 51
+ 756 51
= 58937 1
+ 55 0
s 58939
+ 756 0
s 58941
= 58942 1
s 55
= 757 208
refl 58944
law 58946
subst 58945 55 1 5350 58947
= 58942 208
add0 55
law 58950
refl 58940
law 58952
subst 58949 58939 55 58951 58953
subst 58943 58944 208 58948 58954
addS 55 0
law 58956
subst 58938 58940 208 58955 58957
mulS 51 1
law 58959
subst 58935 58936 208 58958 58960
intro 58961
gen 58962
mp 58927 58933 58963
mp 57 58923 58964
intro 58965
= 24201 1
+ 58611 1
+ 38342 5
= 58969 1
= 58969 13
refl 58968
law 58972
subst 58971 58611 0 58615 58973
subst 58970 2 1 37820 58974
mulS 1 0
law 58976
subst 58967 58968 1 58975 58977
gen 58978
mp 54 58966 58979
intro 58980
* 0 208
= 58982 0
imp 49 58983
all 58984
* 0 0
= 58986 0
ind 49
mul0 0
law 58989
mp 58987 58988 58990
* 0 6
= 58992 1
+ 48 0
+ 16173 0
= 58995 1
add0 48
law 58997
subst 58996 48 0 5350 58998
mulS 0 1
law 59000
subst 58993 58994 0 58999 59001
intro 59002
gen 59003
mp 58985 58991 59004
mp 50 58981 59005
intro 59006
= 128 25
imp 59008 42169
= 143 8
imp 59010 37890
all 59011
spec 40 17 5350
spec 59012 5 59013
spec 59009 1 59014
= 150 1
= 35550 1
spec 14 5 33795
subst 59017 13 8 59018 5350
subst 59016 42 8 59019 41226
mp 36 59015 59020
intro 59021
gen 59022
gen 59023
gen 59024
mp 47 59007 59025
intro 59026
+ 17 208
= 59028 57655
imp 59029 37
imp 38 59030
all 59031
= 33801 15799
imp 59033 119
ind 38
subst 58579 15799 1 33805 5350
subst 2763 33801 1 59036 57894
intro 59037
mp 59034 59035 59038
= 57927 9
inj 25 8
law 59041
= 35546 1
subst 59043 57655 9 57673 5350
= 1 35546
addS 17 1
law 59046
refl 59028
law 59048
subst 59045 59028 57927 59047 59049
subst 57929 59028 9 59044 59050
mp 59040 59042 59051
mp 36 5350 59052
intro 59053
intro 59054
gen 59055
mp 59032 59039 59056
gen 59057
gen 59058
mp 41 59027 59059
intro 59060
+ 127 18
= 59062 1
+ 2439 5
= 59064 1
+ 19885 1
+ 2455 1
= 59067 53433
spec 35581 17 35582
spec 59068 1 59069
= 59064 13
spec 41224 5 41225
refl 19
law 59073
subst 59071 18 19885 59072 59074
subst 59065 59066 31 59070 59075
= 1 59064
= 33830 53432
spec 35760 5 35761
spec 59078 1 59079
subst 59077 19 20 59080 59074
subst 59063 19 31 59076 59081
gen 59082
gen 59083
gen 59084
mp 35 59061 59085
intro 59086
+ 17 13
+ 150 17
= 1 59089
spec 35760 1 35761
spec 35580 5 59091
refl 26
law 59093
subst 59090 26 59088 59092 59094
= 59062 128
refl 20
law 59097
subst 59096 8 13 19896 59098
subst 59063 59088 26 59095 59099
subst 59065 20 26 59100 59080
gen 59101
gen 59102
gen 59103
mp 30 59087 59104
intro 59105
+ 18 208
+ 17 57655
= 59107 59108
imp 21 59109
all 59110
+ 8 0
+ 5 15799
= 59112 59113
ind 21
+ 18 0
= 59116 1
= 18 25
= 1 33801
refl 15799
law 59120
subst 59119 15799 1 33805 59121
subst 59118 1 15799 59122 42794
add0 8
law 59124
subst 59117 8 59113 59123 59125
mp 59114 59115 59126
+ 2439 6
= 59128 1
s 19
s 59064
= 59131 1
s 20
s 59062
= 59134 1
+ 17 9
+ 127 57668
= 59137 128
refl 59136
law 59139
subst 59138 9 57655 57676 59140
= 1 59137
addS 17 8
law 59143
subst 59142 59136 59133 59144 59140
subst 59135 59136 59108 59141 59145
= 59131 208
refl 59130
law 59148
subst 59147 19 20 5350 59149
subst 59132 59133 59108 59146 59150
addS 18 1
law 59152
subst 59129 59130 59108 59151 59153
intro 59154
gen 59155
mp 59111 59127 59156
gen 59157
gen 59158
mp 24 59106 59159
intro 59160
= 57655 55138
imp 14 59162
all 59163
= 15799 2
ind 14
= 1 39188
refl 2
law 59168
subst 59167 2 1 37820 59169
subst 39803 1 2 59170 33805
mp 59165 59166 59171
s 13
= 1 55141
spec 11 1 5350
spec 10 5 59175
subst 59174 55138 59173 59176 55169
= 57668 208
refl 9
law 59179
subst 59178 8 13 5350 59180
subst 57669 59173 55138 59177 59181
subst 57890 9 55138 59182 57673
intro 59183
gen 59184
mp 59164 59172 59185
gen 59186
mp 16 59161 59187
intro 59188
+ 6 208
s 57655
= 59190 59191
imp 10 59192
all 59193
+ 208 0
= 59195 33800
ind 10
+ 6 0
= 59198 1
subst 57832 1 15799 59122 57854
add0 208
law 59201
subst 59199 208 33800 59200 59202
mp 59196 59197 59203
+ 183 6
= 59205 1
s 7
s 55144
= 59208 1
s 9
s 57668
= 59211 208
refl 59210
law 59213
subst 59212 9 57655 57676 59214
= 59208 208
refl 59207
law 59217
subst 59216 7 9 5350 59218
subst 59209 59210 59191 59215 59219
addS 6 1
law 59221
subst 59206 59207 59191 59220 59222
intro 59223
gen 59224
mp 59194 59204 59225
gen 59226
mp 12 59189 59227
intro 59228
+ 0 208
= 59230 208
imp 3 59231
all 59232
= 24793 0
ind 3
mp 59234 59235 24795
+ 0 6
= 59237 1
s 2
s 39188
= 59240 208
refl 59239
law 59242
subst 59241 2 1 5350 59243
addS 0 1
law 59245
subst 59238 59239 208 59244 59246
intro 59247
gen 59248
mp 59233 59236 59249
mp 4 59229 59250"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 12
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 5
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 9
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 7
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 5
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 1
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 1
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 6
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 11
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 8
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 10
theorem result15 : part15.passed := by decide +kernel
noncomputable def part16 := take Peanis.Theory.pa part15.rest 12
theorem result16 : part16.passed := by decide +kernel
noncomputable def part17 := take Peanis.Theory.pa part16.rest 6
theorem result17 : part17.passed := by decide +kernel
noncomputable def part18 := take Peanis.Theory.pa part17.rest 2
theorem result18 : part18.passed := by decide +kernel
noncomputable def part19 := take Peanis.Theory.pa part18.rest 2
theorem result19 : part19.passed := by decide +kernel
noncomputable def part20 := take Peanis.Theory.pa part19.rest 2
theorem result20 : part20.passed := by decide +kernel
noncomputable def part21 := take Peanis.Theory.pa part20.rest 3
theorem result21 : part21.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part21.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 12 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 9 result7
    (link Peanis.Theory.pa target part7.rest 7 result8
    (link Peanis.Theory.pa target part8.rest 5 result9
    (link Peanis.Theory.pa target part9.rest 1 result10
    (link Peanis.Theory.pa target part10.rest 1 result11
    (link Peanis.Theory.pa target part11.rest 6 result12
    (link Peanis.Theory.pa target part12.rest 11 result13
    (link Peanis.Theory.pa target part13.rest 8 result14
    (link Peanis.Theory.pa target part14.rest 10 result15
    (link Peanis.Theory.pa target part15.rest 12 result16
    (link Peanis.Theory.pa target part16.rest 6 result17
    (link Peanis.Theory.pa target part17.rest 2 result18
    (link Peanis.Theory.pa target part18.rest 2 result19
    (link Peanis.Theory.pa target part19.rest 2 result20
    (link Peanis.Theory.pa target part20.rest 3 result21 bodyOk))))))))))))))))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((∀ n0 : Nat, (((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0)))) → False)) → False) → (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n2) + n8) = n0) → False)) → False) → (((∀ n8 : Nat, ((((Nat.succ n4) + n8) = n0) → False)) → False) → ((((((∀ n8 : Nat, ((((Nat.succ ((n0 * n1) + n2)) + n8) = ((n0 * n3) + n4)) → False)) → False) → (n5 = 0)) → ((((∀ n8 : Nat, (((((n0 * n3) + n4) + n8) = ((n0 * n1) + n2)) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((((((n0 * n3) + n4) + n8) = ((n0 * n1) + n2)) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = ((n0 * n1) + n2)) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ ((n0 * n1) + n2)) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ ((n0 * n1) + n2)) * n13))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = ((n0 * n3) + n4)) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ ((n0 * n3) + n4)) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ ((n0 * n3) + n4)) * n13))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n8) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n8) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n8) * n13))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n10 * n11) * n5) = n9) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n8 : Nat, ((((Nat.succ n2) + n8) = n4) → False)) → False) → (n6 = 0)) → ((((∀ n8 : Nat, (((n4 + n8) = n2) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((((n4 + n8) = n2) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n2) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ n2) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n2) * n13))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n4) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n4) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n4) * n13))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n8) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n8) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n8) * n13))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n10 * n11) * n6) = n9) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n8 : Nat, ((((Nat.succ n1) + n8) = n3) → False)) → False) → (n7 = 0)) → ((((∀ n8 : Nat, (((n3 + n8) = n1) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((((n3 + n8) = n1) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n1) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ n1) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n1) * n13))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n3) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n3) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n3) * n13))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n8) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n8) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n8) * n13))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n10 * n11) * n7) = n9) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n5 + (n0 * n8)) = ((n6 * n7) + (n0 * n9))) → False)) → False) → False)) → False))))))))))))))) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ (∀ n0 : Nat, (((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, ((n1 * n2) = n0)) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0))))) → (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n2) + n8) = n0)) → ((∃ n8 : Nat, (((Nat.succ n4) + n8) = n0)) → ((((∃ n8 : Nat, (((Nat.succ ((n0 * n1) + n2)) + n8) = ((n0 * n3) + n4))) → (n5 = 0)) ∧ ((∃ n8 : Nat, ((((n0 * n3) + n4) + n8) = ((n0 * n1) + n2))) → (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (((((n0 * n3) + n4) + n8) = ((n0 * n1) + n2)) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = ((n0 * n1) + n2))) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ ((n0 * n1) + n2)) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ ((n0 * n1) + n2)) * n13))) + n9)))))))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = ((n0 * n3) + n4))) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ ((n0 * n3) + n4)) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ ((n0 * n3) + n4)) * n13))) + n10)))))))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n8)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n8) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n8) * n13))) + n11)))))))) ∧ (((n10 * n11) * n5) = n9))))))))))) → ((((∃ n8 : Nat, (((Nat.succ n2) + n8) = n4)) → (n6 = 0)) ∧ ((∃ n8 : Nat, ((n4 + n8) = n2)) → (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (((n4 + n8) = n2) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n2)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ n2) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n2) * n13))) + n9)))))))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n4)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n4) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n4) * n13))) + n10)))))))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n8)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n8) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n8) * n13))) + n11)))))))) ∧ (((n10 * n11) * n6) = n9))))))))))) → ((((∃ n8 : Nat, (((Nat.succ n1) + n8) = n3)) → (n7 = 0)) ∧ ((∃ n8 : Nat, ((n3 + n8) = n1)) → (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (((n3 + n8) = n1) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n1)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ n1) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n1) * n13))) + n9)))))))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n3)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n3) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n3) * n13))) + n10)))))))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n8)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n8) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n8) * n13))) + n11)))))))) ∧ (((n10 * n11) * n7) = n9))))))))))) → (∃ n8 : Nat, (∃ n9 : Nat, ((n5 + (n0 * n8)) = ((n6 * n7) + (n0 * n9)))))))))))))))))))) :=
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
