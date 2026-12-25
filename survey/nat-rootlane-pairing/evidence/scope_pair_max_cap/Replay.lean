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
  peanis_table% "v n4
s 0
v n0
+ 1 2
v n3
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n1
v n2
* 11 11
+ 12 4
= 10 13
imp 9 14
+ 4 2
= 16 0
imp 17 6
all 18
imp 19 6
* 4 4
+ 21 4
+ 22 11
= 10 23
imp 20 24
imp 25 6
imp 15 26
imp 27 6
+ 0 2
= 29 4
imp 30 6
all 31
imp 32 6
= 2 11
imp 33 34
= 2 4
imp 20 36
imp 37 6
imp 35 38
imp 39 6
s 11
+ 41 2
s 10
* 43 43
= 42 44
imp 45 6
all 46
imp 47 6
imp 40 48
imp 28 49
all 50
all 51
all 52
all 53"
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
= 8 5
bot
imp 70 71
all 72
imp 73 71
all 74
= 2 5
imp 76 71
all 77
imp 78 71
all 79
= 8 6
imp 81 71
all 82
imp 83 71
all 84
= 5 1
= 25 5
imp 87 71
all 88
imp 89 71
imp 86 90
all 91
all 92
v n3
+ 94 1
= 95 17
imp 96 71
all 97
imp 98 71
= 95 5
imp 100 71
all 101
imp 102 71
imp 90 103
imp 99 104
all 105
all 106
all 107
v n4
+ 109 1
= 110 94
imp 111 71
all 112
imp 113 71
+ 109 17
+ 115 1
+ 94 5
= 116 117
imp 118 71
all 119
imp 120 71
imp 90 121
imp 114 122
all 123
all 124
all 125
all 126
s 17
+ 128 1
= 129 6
imp 130 71
all 131
imp 132 71
imp 90 133
all 134
all 135
= 1 0
imp 137 71
s 1
= 5 139
imp 140 71
all 141
imp 142 71
imp 138 143
all 144
imp 90 71
= 8 17
imp 147 71
all 148
imp 149 71
imp 146 150
all 151
all 152
imp 86 71
= 129 5
imp 155 71
all 156
imp 157 71
imp 154 158
imp 90 159
all 160
all 161
= 7 17
imp 163 71
all 164
imp 165 71
imp 146 166
all 167
all 168
imp 158 71
imp 170 150
all 171
all 172
s 94
+ 174 1
= 175 17
imp 176 71
all 177
imp 178 71
* 5 5
+ 180 17
= 1 181
imp 179 182
= 25 94
imp 184 71
all 185
imp 186 71
* 17 17
+ 188 17
+ 189 5
= 1 190
imp 187 191
imp 192 71
imp 183 193
imp 194 71
* 94 94
+ 196 1
= 197 5
imp 198 71
all 199
imp 200 71
* 174 174
= 7 202
imp 203 71
all 204
imp 205 71
imp 206 71
imp 201 207
imp 208 71
imp 187 209
imp 195 210
all 211
all 212
all 213
+ 188 1
= 215 5
imp 216 71
all 217
imp 218 71
* 128 128
= 7 220
imp 221 71
all 222
imp 223 71
imp 224 71
imp 219 225
imp 226 71
imp 179 227
imp 195 228
all 229
all 230
all 231
s 109
+ 233 1
= 234 94
imp 235 71
all 236
imp 237 71
imp 238 71
* 6 6
= 129 240
imp 241 71
all 242
imp 243 71
hyp
= 95 109
imp 246 71
all 247
imp 248 71
= 175 5
imp 250 71
all 251
imp 252 71
* 139 139
* 233 233
= 255 254
= 1 5
= 1 17
imp 114 258
= 1 94
imp 249 260
imp 261 71
imp 259 262
mp 261 245 245
intro 264
intro 265
mp 263 245 266
intro 267
dne 268
mp 249 269 245
refl 1
law 271
subst 257 1 94 270 272
refl 202
law 274
subst 256 94 1 273 275
* 109 109
+ 277 1
= 278 17
imp 279 71
all 280
imp 281 71
= 129 255
imp 283 71
all 284
imp 285 71
imp 286 71
imp 282 287
+ 188 94
= 5 289
imp 238 290
+ 196 94
+ 292 17
= 5 293
imp 249 294
imp 295 71
imp 291 296
imp 297 71
v n5
s 299
+ 300 1
= 301 109
imp 302 71
all 303
imp 304 71
+ 196 109
= 1 306
imp 305 307
= 110 299
imp 309 71
all 310
imp 311 71
+ 277 109
+ 313 94
= 1 314
imp 312 315
imp 316 71
imp 308 317
imp 318 71
* 299 299
+ 320 1
= 321 5
imp 322 71
all 323
imp 324 71
* 300 300
= 7 326
imp 327 71
all 328
imp 329 71
imp 330 71
imp 325 331
imp 332 71
imp 312 333
imp 319 334
v n6
s 336
+ 337 1
= 338 17
imp 339 71
all 340
imp 341 71
+ 180 299
= 1 343
imp 342 344
= 25 336
imp 346 71
all 347
imp 348 71
+ 320 299
+ 350 5
= 1 351
imp 349 352
imp 353 71
imp 345 354
imp 355 71
* 336 336
+ 357 1
= 358 5
imp 359 71
all 360
imp 361 71
* 337 337
= 7 363
imp 364 71
all 365
imp 366 71
imp 367 71
imp 362 368
imp 369 71
imp 349 370
imp 356 371
all 372
spec 213 94 245
spec 373 17 374
spec 335 5 375
mp 298 376 245
mp 249 377 245
mp 286 245 245
intro 379
intro 380
mp 288 378 381
intro 382
dne 383
subst 253 202 254 276 384
intro 385
= 301 5
imp 387 71
all 388
imp 389 71
imp 390 71
= 8 299
imp 392 71
all 393
imp 394 71
imp 391 395
spec 172 94 245
spec 396 17 397
mp 239 398 245
mp 249 386 399
mp 244 245 400
intro 401
= 202 254
mp 259 245 245
intro 404
intro 405
mp 263 245 406
intro 407
dne 408
mp 114 409 245
subst 257 1 17 410 272
refl 220
law 412
subst 403 17 1 411 413
= 197 17
imp 415 71
all 416
imp 417 71
= 129 202
imp 419 71
all 420
imp 421 71
imp 422 71
imp 418 423
= 278 5
imp 425 71
all 426
imp 427 71
= 7 255
imp 429 71
all 430
imp 431 71
imp 432 71
imp 428 433
imp 434 71
imp 305 435
imp 319 436
imp 342 227
imp 356 438
all 439
spec 231 94 245
spec 440 17 441
spec 437 5 442
mp 298 443 245
mp 238 444 245
mp 422 245 245
intro 446
intro 447
mp 424 445 448
intro 449
dne 450
subst 253 220 254 414 451
intro 452
= 110 233
imp 454 71
all 455
imp 456 71
+ 299 1
= 458 300
imp 459 71
all 460
imp 461 71
= 458 5
imp 463 71
all 464
imp 465 71
imp 390 466
imp 462 467
+ 336 1
= 469 17
imp 470 71
all 471
imp 472 71
= 469 5
imp 474 71
all 475
imp 476 71
imp 90 477
imp 473 478
all 479
spec 107 94 245
spec 480 174 481
spec 468 17 482
spec 84 94 245
mp 457 483 484
mp 238 485 245
mp 114 453 486
mp 244 245 487
intro 488
mp 239 402 489
intro 490
dne 491
intro 492
intro 493
gen 494
gen 495
gen 496
gen 497
intro 498
mp 183 245 245
intro 500
intro 501
mp 194 245 502
intro 503
dne 504
mp 179 505 245
subst 257 1 181 506 272
= 181 181
= 215 289
imp 509 71
spec 510 17 245
refl 181
law 512
mp 508 511 513
intro 514
subst 201 181 1 507 515
mp 219 245 516
+ 17 17
+ 188 518
s 519
+ 520 1
= 521 220
imp 522 71
all 523
imp 524 71
s 289
+ 526 1
= 527 520
imp 528 71
all 529
imp 530 71
s 306
+ 532 1
+ 94 94
+ 196 534
s 535
= 533 536
imp 537 71
all 538
imp 539 71
+ 536 1
= 541 5
imp 542 71
all 543
imp 544 71
= 533 5
imp 546 71
all 547
imp 548 71
imp 545 549
imp 540 550
+ 277 299
s 552
+ 553 1
= 554 17
imp 555 71
all 556
imp 557 71
= 554 5
imp 559 71
all 560
imp 561 71
imp 90 562
imp 558 563
all 564
+ 5 5
+ 180 566
s 567
s 181
spec 107 569 245
spec 565 568 570
spec 551 240 571
+ 289 1
= 573 519
imp 574 71
all 575
imp 576 71
+ 306 1
= 578 5
imp 579 71
all 580
imp 581 71
= 533 6
imp 583 71
all 584
imp 585 71
imp 582 586
spec 135 181 245
spec 587 567 588
= 95 518
imp 590 71
all 591
imp 592 71
= 215 188
imp 594 71
all 595
imp 596 71
= 197 196
imp 598 71
all 599
imp 600 71
= 110 5
imp 602 71
all 603
imp 604 71
+ 196 5
= 578 606
imp 607 71
all 608
imp 609 71
imp 605 610
imp 601 611
= 278 277
imp 613 71
all 614
imp 615 71
+ 277 17
+ 617 1
+ 277 5
= 618 619
imp 620 71
all 621
imp 622 71
imp 90 623
imp 616 624
all 625
= 321 94
imp 627 71
all 628
imp 629 71
+ 320 17
+ 631 1
= 632 117
imp 633 71
all 634
imp 635 71
imp 90 636
imp 630 637
all 638
all 639
spec 126 180 245
spec 640 180 641
spec 626 17 642
spec 612 566 643
spec 74 180 245
mp 597 644 645
= 25 518
imp 647 71
all 648
imp 649 71
imp 103 605
imp 114 651
= 458 17
imp 653 71
all 654
imp 655 71
imp 90 466
imp 656 657
all 658
spec 107 17 245
spec 659 5 660
spec 652 566 661
= 95 174
imp 663 71
all 664
imp 665 71
= 234 5
imp 667 71
all 668
imp 669 71
imp 670 605
imp 457 671
spec 659 128 660
spec 672 5 673
spec 84 17 245
mp 666 674 675
mp 179 676 245
mp 99 662 677
= 566 566
spec 648 5 245
refl 566
law 681
mp 679 680 682
intro 683
mp 650 678 684
mp 593 646 685
mp 577 589 686
mp 531 572 687
+ 220 1
= 689 220
imp 690 71
all 691
imp 692 71
= 541 202
imp 694 71
all 695
imp 696 71
+ 202 1
= 698 5
imp 699 71
all 700
imp 701 71
imp 702 545
imp 697 703
+ 109 109
+ 277 705
s 706
+ 707 1
= 708 17
imp 709 71
all 710
imp 711 71
= 708 5
imp 713 71
all 714
imp 715 71
imp 90 716
imp 712 717
all 718
spec 107 568 245
spec 719 240 720
spec 704 240 721
= 568 240
= 520 1
imp 724 545
spec 92 568 245
spec 725 240 726
+ 5 180
+ 5 728
+ 39 729
= 1 220
= 220 1
+ 39 5
* 733 733
+ 39 17
* 735 735
= 736 1
+ 733 728
+ 735 1
+ 39 25
= 739 740
+ 733 1
+ 39 8
= 742 743
all 744
spec 23 39 245
spec 745 5 746
spec 741 728 747
* 39 733
* 5 733
+ 749 750
* 39 735
* 17 735
+ 752 753
= 754 1
+ 733 750
+ 735 753
= 757 739
= 753 1
* 5 39
+ 760 180
* 17 39
+ 762 188
+ 1 188
= 763 764
spec 41 5 245
refl 761
law 767
subst 765 760 5 766 768
+ 39 1
* 17 770
+ 762 58
= 771 772
* 94 8
* 94 5
* 94 1
+ 775 776
= 774 777
all 778
spec 62 5 245
spec 779 39 780
spec 773 5 781
subst 759 761 728 769 782
refl 756
law 784
subst 758 750 728 783 785
+ 1 753
= 754 787
= 752 1
* 39 39
* 39 5
+ 790 791
* 39 17
+ 790 793
= 794 1
+ 39 791
+ 39 793
= 797 770
spec 44 5 245
refl 796
law 800
subst 798 791 5 799 801
+ 1 793
= 794 803
spec 44 39 245
refl 792
law 806
subst 804 790 39 805 807
subst 795 796 733 802 808
* 39 770
+ 790 43
= 810 811
* 39 8
+ 791 43
= 813 814
all 815
spec 62 39 245
spec 816 39 817
spec 812 5 818
subst 789 792 733 809 819
refl 751
law 821
subst 788 749 733 820 822
subst 755 756 738 786 823
* 735 1
+ 43 58
= 825 826
* 733 1
+ 43 47
= 828 829
all 830
spec 68 39 245
spec 831 5 832
spec 827 733 833
subst 737 751 738 824 834
subst 737 738 730 748 835
* 733 6
* 735 128
= 838 825
= 128 1
+ 5 39
+ 1 17
= 25 842
spec 15 5 245
spec 843 39 844
+ 17 39
= 1 846
= 846 1
+ 5 0
s 849
+ 17 0
s 851
= 852 139
add0 5
law 854
refl 850
law 856
subst 853 849 5 855 857
addS 5 0
law 859
subst 848 850 6 858 860
refl 841
law 862
subst 847 841 6 861 863
subst 840 841 733 845 864
refl 837
law 866
subst 839 6 733 865 867
* 1 128
= 220 869
refl 240
law 871
subst 870 6 733 865 872
subst 732 837 734 868 873
subst 732 734 730 836 874
subst 731 240 730 875 872
+ 729 39
+ 17 188
+ 17 878
+ 879 39
= 880 1
+ 39 728
+ 5 882
+ 17 770
= 884 740
+ 94 8
+ 5 95
= 886 887
all 888
spec 34 5 245
spec 889 39 890
spec 885 728 891
+ 728 39
+ 5 893
+ 878 39
+ 17 895
= 896 25
= 895 1
+ 39 180
+ 5 899
spec 885 180 891
+ 180 39
+ 5 902
+ 188 39
+ 17 904
= 905 25
= 215 764
spec 15 180 245
spec 907 39 908
refl 903
law 910
subst 906 902 899 909 911
+ 878 1
+ 17 215
= 913 914
+ 117 1
= 916 886
all 917
spec 23 5 245
spec 918 180 919
spec 915 39 920
subst 898 903 900 912 921
subst 898 900 882 901 922
refl 894
law 924
subst 897 893 882 923 925
+ 879 1
+ 17 913
= 927 928
spec 918 728 919
spec 929 39 930
subst 881 894 883 926 931
subst 881 883 730 892 932
s 729
= 1 880
+ 729 0
s 936
+ 879 0
s 938
= 939 139
add0 729
law 941
refl 937
law 943
subst 940 936 729 942 944
addS 729 0
law 946
subst 881 937 934 945 947
refl 877
law 949
subst 935 877 934 948 950
= 520 139
= 519 1
+ 180 5
+ 5 954
+ 17 189
= 956 25
spec 907 5 908
refl 955
law 959
subst 957 954 728 958 960
+ 188 25
= 962 914
+ 196 8
+ 5 197
= 964 965
all 966
spec 34 180 245
spec 967 5 968
spec 963 5 969
subst 953 955 729 961 970
refl 568
law 972
subst 952 567 729 971 973
subst 724 934 877 951 974
subst 724 877 730 933 975
subst 724 730 240 876 976
mp 723 727 977
mp 525 722 978
= 698 202
imp 980 71
all 981
imp 982 71
imp 702 702
imp 983 984
+ 255 1
= 986 17
imp 987 71
all 988
imp 989 71
= 986 5
imp 991 71
all 992
imp 993 71
imp 90 994
imp 990 995
all 996
spec 107 240 245
spec 997 240 998
spec 985 240 999
spec 74 240 245
mp 693 1000 1001
= 240 240
imp 732 702
spec 92 240 245
spec 1004 240 1005
mp 1003 1006 872
mp 693 1002 1007
mp 693 979 1008
mp 525 688 1009
subst 206 181 1 507 1010
mp 224 517 1011
intro 1012
intro 1013
intro 1014
gen 1015
gen 1016
gen 1017
mp 232 499 1018
intro 1019
mp 192 245 245
intro 1021
intro 1022
mp 194 245 1023
intro 1024
dne 1025
mp 187 1026 245
subst 257 1 190 1027 272
+ 292 1
= 1029 293
imp 1030 71
all 1031
imp 1032 71
= 197 292
imp 1034 71
all 1035
imp 1036 71
= 278 313
imp 1038 71
all 1039
imp 1040 71
+ 313 1
= 1042 5
imp 1043 71
all 1044
imp 1045 71
imp 1046 428
imp 1041 1047
= 321 17
imp 1049 71
all 1050
imp 1051 71
imp 90 325
imp 1052 1053
all 1054
spec 107 188 245
spec 1055 189 1056
spec 1048 190 1057
= 189 189
spec 1035 17 245
refl 189
law 1061
mp 1059 1060 1062
intro 1063
mp 1037 1058 1064
= 190 190
spec 1031 5 245
refl 190
law 1068
mp 1066 1067 1069
intro 1070
mp 1033 1065 1071
subst 428 190 1 1028 1072
mp 201 245 1073
s 293
+ 1075 1
= 1076 536
imp 1077 71
all 1078
imp 1079 71
s 314
+ 1081 1
= 1082 707
imp 1083 71
all 1084
imp 1085 71
= 1082 5
imp 1087 71
all 1088
imp 1089 71
imp 716 1090
imp 1086 1091
+ 350 109
s 1093
+ 1094 1
= 1095 17
imp 1096 71
all 1097
imp 1098 71
= 1095 5
imp 1100 71
all 1101
imp 1102 71
imp 90 1103
imp 1099 1104
all 1105
s 190
spec 107 1107 245
spec 1106 520 1108
spec 1092 220 1109
+ 293 1
= 1111 535
imp 1112 71
all 1113
imp 1114 71
+ 314 1
= 1116 5
imp 1117 71
all 1118
imp 1119 71
= 1082 6
imp 1121 71
all 1122
imp 1123 71
imp 1120 1124
spec 135 190 245
spec 1125 519 1126
= 1111 293
imp 1128 71
all 1129
imp 1130 71
= 1116 314
imp 1132 71
all 1133
imp 1134 71
imp 1120 1120
imp 1135 1136
+ 1093 1
= 1138 17
imp 1139 71
all 1140
imp 1141 71
= 1138 5
imp 1143 71
all 1144
imp 1145 71
imp 90 1146
imp 1142 1147
all 1148
spec 107 190 245
spec 1149 190 1150
spec 1137 519 1151
= 293 1
imp 1153 1120
spec 92 190 245
spec 1154 190 1155
mp 1066 1156 1069
mp 1131 1152 1157
+ 292 94
+ 1159 1
= 1160 535
imp 1161 71
all 1162
imp 1163 71
= 1111 1159
imp 1165 71
all 1166
imp 1167 71
+ 313 109
= 1116 1169
imp 1170 71
all 1171
imp 1172 71
+ 1169 1
= 1174 5
imp 1175 71
all 1176
imp 1177 71
imp 1178 1120
imp 1173 1179
+ 189 17
spec 1149 1181 1150
spec 1180 519 1182
= 1029 292
imp 1184 71
all 1185
imp 1186 71
= 1042 313
imp 1188 71
all 1189
imp 1190 71
+ 313 5
= 1116 1192
imp 1193 71
all 1194
imp 1195 71
imp 103 1196
imp 1191 1197
+ 350 1
= 1199 350
imp 1200 71
all 1201
imp 1202 71
+ 350 17
+ 1204 1
= 1205 351
imp 1206 71
all 1207
imp 1208 71
imp 90 1209
imp 1203 1210
all 1211
+ 357 336
+ 1213 1
= 1214 94
imp 1215 71
all 1216
imp 1217 71
+ 1213 17
+ 1219 1
= 1220 117
imp 1221 71
all 1222
imp 1223 71
imp 90 1224
imp 1218 1225
all 1226
all 1227
spec 126 189 245
spec 1228 189 1229
spec 1212 5 1230
spec 1198 17 1231
spec 74 189 245
mp 1187 1232 1233
mp 187 1234 245
mp 1168 1183 1235
= 1181 519
= 1159 1
imp 1238 1178
spec 92 1181 245
spec 1239 519 1240
= 1 535
= 535 1
+ 94 292
= 1244 95
+ 1 196
= 197 1246
spec 15 188 245
spec 1247 17 1248
refl 956
law 1250
subst 1245 189 878 1249 1251
+ 196 95
+ 94 197
= 1253 1254
+ 277 8
+ 5 278
= 1256 1257
all 1258
spec 34 188 245
spec 1259 17 1260
spec 1255 17 1261
subst 1243 956 879 1252 1262
refl 519
law 1264
subst 1242 519 879 1263 1265
+ 878 17
+ 94 196
+ 1268 94
= 1269 1
+ 1268 1
= 1271 1254
+ 109 5
+ 1273 1
+ 109 8
= 1274 1275
all 1276
spec 23 17 245
spec 1277 188 1278
spec 1272 17 1279
subst 1270 956 879 1252 1280
+ 1 94
= 1159 1282
refl 1181
law 1284
subst 1283 189 878 1249 1285
subst 1238 1267 879 1281 1286
subst 1238 879 519 1266 1287
mp 1237 1241 1288
mp 1164 1236 1289
mp 1115 1158 1290
mp 1115 1127 1291
mp 1080 1110 1292
= 708 255
imp 1294 71
all 1295
imp 1296 71
imp 994 716
imp 1297 1298
+ 299 299
+ 320 1300
s 1301
+ 1302 1
= 1303 17
imp 1304 71
all 1305
imp 1306 71
= 1303 5
imp 1308 71
all 1309
imp 1310 71
imp 90 1311
imp 1307 1312
all 1313
spec 107 520 245
spec 1314 220 1315
spec 1299 220 1316
= 520 220
= 536 1
imp 1319 716
spec 92 520 245
spec 1320 220 1321
+ 39 879
= 1 202
= 202 1
+ 39 94
* 1326 1326
= 1327 1
+ 735 878
+ 1326 1
+ 39 95
= 1330 1331
spec 745 17 746
spec 1332 878 1333
* 39 1326
* 94 1326
+ 1335 1336
= 1337 1
+ 1326 1336
= 1339 1330
= 1336 1
* 94 39
+ 1342 196
= 1343 1246
spec 41 17 245
refl 763
law 1346
subst 1344 762 17 1345 1347
* 94 770
+ 1342 776
= 1349 1350
* 109 8
* 109 5
* 109 1
+ 1353 1354
= 1352 1355
all 1356
spec 62 17 245
spec 1357 39 1358
spec 1351 17 1359
subst 1341 763 878 1348 1360
refl 757
law 1362
subst 1340 753 878 1361 1363
+ 1 1336
= 1337 1365
= 1335 1
* 39 94
+ 790 1368
= 1369 1
+ 39 1368
= 1371 770
spec 44 17 245
refl 797
law 1374
subst 1372 793 17 1373 1375
+ 1 1368
= 1369 1377
refl 794
law 1379
subst 1378 790 39 805 1380
subst 1370 797 735 1376 1381
spec 812 17 818
subst 1367 794 735 1382 1383
refl 754
law 1385
subst 1366 752 735 1384 1386
subst 1338 757 1329 1364 1387
* 1326 1
+ 43 776
= 1389 1390
spec 831 17 832
spec 1391 735 1392
subst 1328 754 1329 1388 1393
subst 1328 1329 1323 1334 1394
* 1326 174
= 1396 1389
= 174 1
= 95 1282
spec 15 17 245
spec 1399 39 1400
+ 94 39
= 1 1402
= 1402 1
+ 94 0
s 1405
= 1406 139
add0 17
law 1408
refl 852
law 1410
subst 1407 851 17 1409 1411
addS 17 0
law 1413
subst 1404 852 128 1412 1414
refl 846
law 1416
subst 1403 846 128 1415 1417
subst 1398 846 735 1401 1418
refl 838
law 1420
subst 1397 128 735 1419 1421
* 1 174
= 202 1423
subst 1424 128 735 1419 413
subst 1325 838 736 1422 1425
subst 1325 736 1323 1395 1426
subst 1324 220 1323 1427 413
+ 94 1268
+ 1429 39
= 1430 1
+ 39 878
+ 17 1432
+ 94 770
= 1434 1331
+ 5 110
= 1275 1436
all 1437
spec 34 17 245
spec 1438 39 1439
spec 1435 878 1440
+ 1268 39
+ 94 1442
= 1443 95
= 1442 1
+ 39 188
+ 17 1446
spec 1435 188 1440
+ 196 39
+ 94 1449
= 1450 95
spec 1247 39 1248
refl 905
law 1453
subst 1451 904 1446 1452 1454
spec 1272 39 1279
subst 1445 905 1447 1455 1456
subst 1445 1447 1432 1448 1457
refl 896
law 1459
subst 1444 895 1432 1458 1460
+ 1429 1
+ 94 1271
= 1462 1463
spec 1277 878 1278
spec 1464 39 1465
subst 1431 896 1433 1461 1466
subst 1431 1433 1323 1441 1467
s 879
= 1 1430
+ 1429 0
s 1471
= 1472 139
add0 879
law 1474
refl 939
law 1476
subst 1473 938 879 1475 1477
addS 879 0
law 1479
subst 1431 939 1469 1478 1480
refl 880
law 1482
subst 1470 880 1469 1481 1483
= 536 139
refl 520
law 1486
subst 1485 519 879 1263 1487
subst 1319 1469 880 1484 1488
subst 1319 880 1323 1468 1489
subst 1319 1323 220 1428 1490
mp 1318 1322 1491
mp 697 1317 1492
= 986 255
imp 1494 71
all 1495
imp 1496 71
imp 994 994
imp 1497 1498
+ 326 1
= 1500 17
imp 1501 71
all 1502
imp 1503 71
= 1500 5
imp 1505 71
all 1506
imp 1507 71
imp 90 1508
imp 1504 1509
all 1510
spec 107 220 245
spec 1511 220 1512
spec 1499 220 1513
spec 74 220 245
mp 983 1514 1515
= 220 220
imp 1325 994
spec 92 220 245
spec 1518 220 1519
mp 1517 1520 413
mp 983 1516 1521
mp 983 1493 1522
mp 697 1293 1523
subst 432 190 1 1028 1524
mp 206 1074 1525
intro 1526
intro 1527
intro 1528
gen 1529
gen 1530
gen 1531
mp 214 1020 1532
intro 1533
imp 150 71
spec 168 1 245
spec 167 5 1536
mp 1535 1537 245
mp 158 245 1538
intro 1539
dne 1540
intro 1541
gen 1542
gen 1543
mp 173 1534 1544
intro 1545
imp 257 71
spec 161 1 245
spec 160 5 1548
imp 103 71
= 8 94
imp 1551 71
all 1552
imp 1553 71
imp 1550 1554
spec 152 5 245
spec 1555 1 1556
mp 146 1557 245
mp 150 1549 1558
= 17 1
imp 1560 103
spec 92 5 245
spec 1561 1 1562
subst 257 1 5 245 272
mp 86 1563 1564
mp 90 245 1565
intro 1566
mp 1547 1559 1567
intro 1568
gen 1569
gen 1570
mp 169 1546 1571
intro 1572
spec 144 1 245
mp 138 1574 245
spec 236 1 245
+ 233 5
= 1577 1
= 1 115
refl 117
law 1580
subst 1579 117 17 245 1581
refl 17
law 1583
subst 260 17 117 1582 1584
= 1577 110
refl 5
law 1587
subst 258 5 139 245 1588
+ 39 1282
+ 94 139
+ 109 6
= 1 1592
= 1592 1
+ 109 733
= 1595 1
+ 39 1273
= 1597 770
+ 1 109
= 110 1599
spec 15 94 245
spec 1600 1 1601
refl 1331
law 1603
subst 1598 95 1282 1602 1604
+ 109 770
+ 39 110
= 1606 1607
+ 299 8
+ 5 458
= 1609 1610
all 1611
spec 34 94 245
spec 1612 39 1613
spec 1608 1 1614
subst 1596 1331 1590 1605 1615
= 1592 110
= 6 1
+ 1 39
spec 15 1 245
spec 14 39 1620
= 1 841
= 841 1
+ 1 0
s 1624
= 850 139
add0 1
law 1627
refl 1625
law 1629
subst 1626 1624 1 1628 1630
addS 1 0
law 1632
subst 1623 1625 139 1631 1633
refl 1619
law 1635
subst 1622 1619 139 1634 1636
subst 1618 1619 770 1621 1637
refl 1591
law 1639
subst 1617 139 770 1638 1640
subst 1594 1434 1590 1616 1641
subst 1593 1591 1590 1642 1640
+ 39 109
+ 1644 5
= 1645 1
+ 1644 1
= 1647 1607
spec 745 94 746
spec 1648 1 1649
subst 1646 1331 1590 1605 1650
= 1577 13
= 233 1
spec 1600 39 1601
+ 109 39
= 1 1655
= 1655 1
+ 109 0
s 1658
= 1659 139
add0 94
law 1661
refl 1406
law 1663
subst 1660 1405 94 1662 1664
addS 94 0
law 1666
subst 1657 1406 174 1665 1667
refl 1402
law 1669
subst 1656 1402 174 1668 1670
subst 1653 1402 1326 1654 1671
refl 175
law 1673
subst 1652 174 1326 1672 1674
subst 1578 1330 1590 1651 1675
subst 1578 1590 1591 1643 1676
subst 1586 139 5 1589 1677
subst 1578 117 17 1585 1678
mp 176 1576 1679
intro 1680
mp 238 245 1681
intro 1682
gen 1683
mp 142 1575 1684
intro 1685
dne 1686
mp 179 245 1687
intro 1688
= 17 5
= 94 1
= 94 95
subst 257 1 0 245 272
= 1 1405
refl 851
law 1695
subst 1694 851 17 1409 1696
subst 1692 0 1 1693 1697
subst 1691 25 5 245 1698
mp 1690 245 1699
intro 1700
dne 1701
mp 179 245 1702
intro 1703
mp 138 1689 1704
intro 1705
dne 1706
mp 179 245 1707
intro 1708
gen 1709
mp 89 245 1710
intro 1711
dne 1712
intro 1713
intro 1714
gen 1715
gen 1716
mp 162 1573 1717
intro 1718
= 8 128
imp 1720 71
all 1721
imp 1722 71
imp 170 1723
all 1724
imp 152 1725
all 1726
imp 79 71
= 8 0
imp 1729 71
all 1730
imp 1731 71
imp 1728 1732
all 1733
ind 152
spec 79 1 245
mp 79 245 1736
intro 1737
dne 1738
intro 1739
gen 1740
mp 1734 1735 1741
= 25 174
imp 1743 71
all 1744
imp 1745 71
= 8 233
imp 1747 71
all 1748
imp 1749 71
spec 135 1 245
spec 134 17 1751
imp 605 71
= 8 109
imp 1754 71
all 1755
imp 1756 71
imp 1753 1757
spec 1758 1 245
= 234 6
imp 1760 71
all 1761
imp 1762 71
imp 605 1763
spec 135 17 245
spec 1764 1 1765
mp 103 1766 245
subst 670 139 5 1589 1767
mp 179 245 1768
intro 1769
mp 1550 1759 1770
mp 1554 1752 1771
subst 1750 139 5 1589 1772
mp 1746 245 1773
intro 1774
gen 1775
mp 142 1575 1776
intro 1777
dne 1778
mp 1723 245 1779
intro 1780
= 8 174
imp 1782 71
all 1783
imp 1784 71
spec 79 6 245
subst 1785 0 1 1693 1786
mp 1723 245 1787
intro 1788
mp 138 1781 1789
intro 1790
dne 1791
intro 1792
gen 1793
intro 1794
gen 1795
mp 1727 1742 1796
mp 153 1719 1797
intro 1798
= 139 0
imp 1800 71
= 6 139
imp 1802 71
all 1803
imp 1804 71
imp 1801 1805
imp 144 1806
all 1807
= 0 0
imp 1809 71
= 0 139
imp 1811 71
all 1812
imp 1813 71
imp 1810 1814
ind 144
refl 0
law 1817
mp 1809 245 1818
intro 1819
dne 1820
intro 1821
mp 1815 1816 1822
= 139 139
spec 1803 1 245
refl 139
law 1826
mp 1824 1825 1827
intro 1828
intro 1829
intro 1830
gen 1831
mp 1808 1823 1832
mp 145 1799 1833
intro 1834
= 175 128
imp 1836 71
all 1837
imp 1838 71
spec 1837 1 245
+ 174 5
= 1841 139
= 1 117
refl 25
law 1844
subst 1843 25 5 245 1845
subst 258 5 25 1846 1588
= 1841 1
+ 39 842
s 25
s 117
= 1 1851
= 1851 1
+ 842 39
+ 5 94
+ 1855 39
= 1856 1
+ 1 735
+ 5 770
= 1859 743
spec 34 1 245
spec 33 39 1861
spec 1860 17 1862
+ 1 846
+ 5 1402
= 1865 8
refl 1864
law 1867
subst 1866 846 735 1401 1868
+ 1855 1
= 1870 887
spec 23 1 245
spec 22 17 1872
spec 1871 39 1873
subst 1857 1864 1858 1869 1874
subst 1857 1858 1849 1863 1875
s 842
= 1 1856
+ 842 0
s 1879
+ 1855 0
s 1881
= 1882 139
add0 842
law 1884
refl 1880
law 1886
subst 1883 1879 842 1885 1887
addS 842 0
law 1889
subst 1857 1880 1877 1888 1890
refl 1854
law 1892
subst 1878 1854 1877 1891 1893
= 1851 139
spec 1399 1 1400
refl 1850
law 1897
subst 1895 25 842 1896 1898
subst 1853 1877 1854 1894 1899
subst 1853 1854 1849 1876 1900
subst 1852 1850 1849 1901 1898
+ 1326 5
= 1903 1
+ 39 117
= 1905 770
refl 740
law 1907
subst 1906 25 842 1896 1908
spec 1332 1 1333
subst 1904 740 1849 1909 1910
= 1841 13
refl 129
law 1913
subst 1912 128 735 1419 1914
subst 1848 739 1849 1911 1915
subst 1848 1849 1850 1902 1916
subst 1842 25 5 1847 1917
mp 130 1840 1918
intro 1919
mp 1839 245 1920
intro 1921
gen 1922
mp 89 245 1923
intro 1924
dne 1925
intro 1926
gen 1927
gen 1928
mp 136 1835 1929
intro 1930
+ 299 94
+ 1932 1
= 1933 115
imp 1934 71
all 1935
imp 1936 71
+ 336 109
+ 1938 1
= 1939 1932
imp 1940 71
all 1941
imp 1942 71
+ 1932 8
= 1944 115
spec 1941 8 245
+ 1938 18
= 1947 1282
+ 299 5
= 1 299
+ 336 17
= 1 1951
refl 1949
law 1953
subst 1952 1949 109 245 1954
refl 109
law 1956
subst 1950 109 1949 1955 1957
+ 1951 1
= 1947 1959
= 1 1273
refl 95
law 1962
subst 1961 95 17 245 1963
subst 260 17 95 1964 1584
= 1947 1
+ 94 299
+ 5 1967
+ 1 1968
+ 1949 95
+ 1951 1273
= 1 1971
= 1971 1
+ 5 299
+ 1974 1282
+ 17 336
+ 5 109
+ 1976 1977
= 1978 1
+ 1 1967
+ 5 1980
spec 889 1 890
spec 32 1967 1982
+ 299 1282
+ 5 1984
+ 336 1977
+ 17 1986
= 1987 25
= 1986 1
+ 1 1932
+ 5 1938
= 1991 8
+ 1 336
= 469 1993
spec 15 299 245
spec 1994 94 1995
refl 1990
law 1997
subst 1992 1932 1967 1996 1998
+ 336 8
+ 5 469
= 2000 2001
v n7
+ 2003 8
+ 2003 1
+ 5 2005
= 2004 2006
all 2007
spec 34 299 245
spec 2008 1 2009
spec 2002 94 2010
subst 1989 1990 1980 1999 2011
refl 1985
law 2013
subst 1988 1984 1980 2012 2014
+ 1976 1
+ 17 469
= 2016 2017
spec 918 299 919
spec 2018 1282 2019
subst 1979 1985 1981 2015 2020
subst 1979 1981 1969 1983 2021
+ 1974 95
+ 1976 1273
= 2024 2016
refl 2023
law 2026
subst 2025 95 1282 1602 2027
+ 1 1273
= 1971 2029
spec 1994 5 1995
refl 1970
law 2032
subst 2030 1949 1974 2031 2033
subst 1973 2023 1975 2028 2034
subst 1973 1975 1969 2022 2035
subst 1972 1970 1969 2036 2033
+ 1967 13
+ 109 336
+ 5 17
+ 2039 2040
= 2041 1
+ 1 1974
+ 94 2043
+ 5 1976
+ 109 2045
= 2046 1
+ 94 1974
+ 1 2048
+ 109 1976
+ 5 2050
= 2051 8
+ 109 25
+ 17 110
= 2053 2054
spec 1612 5 1613
spec 2055 299 2056
refl 2049
law 2058
subst 2052 2048 1968 2057 2059
spec 1612 1 1613
spec 1437 1974 2061
subst 2047 2049 1969 2060 2062
+ 299 13
+ 94 2064
+ 336 2040
+ 109 2066
= 2067 110
= 2066 1
+ 1 1949
+ 5 1951
= 2071 8
refl 2070
law 2073
subst 2072 1949 1974 2031 2074
spec 2002 5 2010
subst 2069 2070 2043 2075 2076
refl 2065
law 2078
subst 2068 2064 2043 2077 2079
+ 2039 1
+ 109 469
= 2081 2082
+ 1949 1
= 2084 1609
all 2085
spec 23 94 245
spec 2086 299 2087
spec 2083 13 2088
subst 2042 2065 2044 2080 2089
subst 2042 2044 1969 2063 2090
+ 1967 8
+ 2039 18
= 2093 2081
spec 843 1 844
refl 2092
law 2096
subst 2094 8 13 2095 2097
+ 1 18
= 1947 2099
refl 1944
law 2101
subst 2100 1932 1967 1996 2102
subst 1966 2092 2038 2098 2103
subst 1966 2038 1969 2091 2104
subst 1966 1969 1970 2037 2105
subst 1960 95 17 1965 2106
subst 1948 1949 109 1958 2107
mp 1945 1946 2108
intro 2109
mp 1943 245 2110
intro 2111
gen 2112
mp 98 245 2113
intro 2114
dne 2115
mp 1937 245 2116
intro 2117
gen 2118
mp 113 245 2119
intro 2120
dne 2121
intro 2122
intro 2123
gen 2124
gen 2125
gen 2126
gen 2127
mp 127 1931 2128
intro 2129
= 110 17
imp 2131 71
all 2132
imp 2133 71
= 458 94
imp 2135 71
all 2136
imp 2137 71
= 1275 17
spec 2136 8 245
+ 299 18
= 2141 1
= 2141 13
= 1 109
+ 299 17
= 1 2145
refl 1273
law 2147
subst 2146 1273 94 245 2148
refl 94
law 2150
subst 2144 94 1273 2149 2151
+ 1 1977
+ 2145 5
= 1 2154
= 2154 1
+ 1977 1
+ 17 299
+ 2158 5
= 2159 1
+ 5 1599
spec 32 109 1982
+ 17 1949
= 2163 25
+ 1 299
= 458 2165
spec 15 109 245
spec 2166 1 2167
refl 1436
law 2169
subst 2164 110 1599 2168 2170
+ 2158 1
+ 17 458
= 2172 2173
spec 918 109 919
spec 2174 1 2175
subst 2160 1436 2161 2171 2176
subst 2160 2161 2153 2162 2177
= 2154 13
spec 2166 5 2167
refl 1274
law 2181
subst 2179 1273 1977 2180 2182
subst 2156 2157 2153 2178 2183
subst 2155 1274 2153 2184 2182
+ 109 13
+ 299 2040
= 2187 1
+ 5 2145
= 2189 8
refl 2029
law 2191
subst 2190 1273 1977 2180 2192
all 2002
spec 34 109 245
spec 2194 1 2195
spec 1611 5 2196
subst 2188 2029 2153 2193 2197
= 2141 458
refl 1275
law 2200
subst 2199 8 13 2095 2201
subst 2142 2186 2153 2198 2202
subst 2142 2153 1274 2185 2203
subst 2143 1273 94 2152 2204
subst 2142 95 17 1965 2205
mp 2139 2140 2206
intro 2207
mp 2138 245 2208
intro 2209
gen 2210
mp 98 245 2211
intro 2212
dne 2213
mp 2134 245 2214
intro 2215
gen 2216
mp 98 245 2217
intro 2218
dne 2219
intro 2220
intro 2221
gen 2222
gen 2223
gen 2224
mp 108 2130 2225
intro 2226
= 849 1
spec 88 0 245
= 851 1
subst 2230 5 1 245 855
mp 2228 2229 2231
intro 2232
intro 2233
gen 2234
gen 2235
mp 93 2227 2236
intro 2237
= 1619 139
spec 82 39 245
= 1 6
subst 2241 139 770 1638 1827
subst 1623 770 139 2242 1621
mp 2239 2240 2243
intro 2244
gen 2245
mp 85 2238 2246
intro 2247
spec 77 1 245
spec 3 1 245
mp 3 2249 2250
intro 2251
gen 2252
mp 80 2248 2253
intro 2254
= 1624 1
spec 72 0 245
mp 2256 2257 1628
intro 2258
gen 2259
mp 75 2255 2260
intro 2261
+ 94 17
* 2263 5
= 2264 1
* 1 18
* 5 2263
= 2267 1
* 1 17
+ 2269 52
* 5 94
* 5 17
+ 2271 2272
= 2273 1
+ 58 52
+ 775 2272
+ 775 1
= 2276 2277
spec 54 1 245
spec 53 5 2279
refl 2275
law 2281
subst 2278 52 47 2280 2282
+ 1 2272
= 2273 2284
spec 53 17 2279
refl 2270
law 2287
subst 2285 2269 58 2286 2288
subst 2274 2275 65 2283 2289
* 5 95
+ 2271 47
= 2291 2292
spec 62 1 245
spec 61 17 2294
spec 2293 5 2295
subst 2268 2270 65 2290 2296
* 2263 1
* 1 2263
= 2298 2299
spec 54 18 245
spec 2300 1 2301
subst 2265 2266 65 2297 2302
gen 2303
gen 2304
gen 2305
mp 69 2262 2306
intro 2307
+ 5 139
* 17 2309
* 17 139
+ 57 2311
= 2310 2312
imp 60 2313
all 2314
* 5 1624
* 5 0
+ 47 2317
= 2316 2318
ind 60
* 17 849
= 2321 1
= 57 1
+ 47 0
+ 57 0
+ 57 1
= 2325 2326
* 17 0
= 1 2328
mul0 5
law 2330
refl 2317
law 2332
subst 2329 2317 0 2331 2333
refl 2324
law 2335
subst 2327 0 2317 2334 2336
= 1 2325
add0 47
law 2339
subst 2338 2324 47 2340 2336
subst 2323 2324 2318 2337 2341
= 2321 58
refl 2316
law 2344
subst 2343 1624 1 1628 2345
subst 2322 47 2318 2342 2346
mp 2319 2320 2347
+ 17 6
* 94 2349
= 2350 1
* 17 9
s 18
* 94 2353
= 2354 1
+ 56 17
* 94 18
+ 2357 94
= 2358 1
+ 59 17
* 94 17
+ 2361 775
+ 2362 94
= 2363 1
+ 58 17
+ 57 2365
+ 775 94
+ 2361 2367
+ 2361 1
= 2368 2369
* 94 6
= 1 2371
mulS 17 1
law 2373
refl 2311
law 2375
subst 2372 2311 2365 2374 2376
refl 2366
law 2378
subst 2370 2365 2311 2377 2379
+ 2362 1
+ 2361 2277
= 2381 2382
* 109 94
+ 2384 5
+ 2385 1
+ 2384 8
= 2386 2387
all 2388
spec 23 57 245
spec 2389 58 2390
spec 2383 17 2391
subst 2364 2366 2312 2380 2392
= 2358 1282
refl 2356
law 2395
subst 2394 56 59 245 2396
subst 2359 2360 2312 2393 2397
mulS 17 8
law 2399
subst 2355 2356 2312 2398 2400
= 2350 776
addS 5 1
law 2403
refl 2310
law 2405
subst 2402 2309 9 2404 2406
subst 2351 2352 2312 2401 2407
intro 2408
gen 2409
mp 2315 2348 2410
gen 2411
gen 2412
mp 63 2308 2413
intro 2414
* 5 139
* 139 5
= 2416 2417
imp 53 2418
all 2419
* 1 0
= 2421 36
ind 53
= 2317 1
* 0 5
= 1 2425
spec 37 1 245
refl 36
law 2428
subst 2426 36 0 2427 2429
mul0 1
law 2431
subst 2424 0 36 2430 2432
mp 2422 2423 2433
* 17 6
= 2435 1
+ 47 5
+ 57 17
= 2438 1
+ 52 5
* 6 17
= 1 2441
spec 50 1 245
spec 49 5 2443
refl 2417
law 2445
subst 2442 2417 2440 2444 2446
= 2438 842
refl 2437
law 2449
subst 2448 47 52 245 2450
subst 2439 2440 2417 2447 2451
mulS 5 1
law 2453
subst 2436 2437 2417 2452 2454
intro 2455
gen 2456
mp 2420 2434 2457
gen 2458
mp 55 2415 2459
intro 2460
* 6 139
+ 2416 139
= 2462 2463
imp 49 2464
all 2465
* 139 0
+ 2421 0
= 2467 2468
ind 49
* 6 0
= 2471 1
= 0 1
+ 2317 0
= 1 2474
add0 2421
law 2476
refl 2468
law 2478
subst 2475 2468 2421 2477 2479
= 1 2317
refl 2421
law 2482
subst 2481 2421 0 2432 2483
subst 2473 2421 2468 2480 2484
mul0 139
law 2486
subst 2472 0 2468 2485 2487
mp 2469 2470 2488
* 128 6
= 2490 1
+ 46 6
* 128 5
+ 2493 128
= 2494 1
+ 48 6
+ 57 5
+ 2497 128
= 2498 1
+ 48 5
s 2500
+ 2497 17
s 2502
= 2503 1
+ 2437 1
s 2505
+ 2438 5
s 2507
= 2508 1
+ 2437 139
+ 2438 6
+ 1 6
= 2511 2512
= 1 2435
refl 2416
law 2515
subst 2514 2416 2437 2454 2516
refl 2510
law 2518
subst 2513 2437 2416 2517 2519
= 1 2511
addS 2437 1
law 2522
subst 2521 2510 2506 2523 2519
subst 2509 2510 2463 2520 2524
= 2503 139
+ 2497 1
+ 2326 5
= 2527 2528
+ 2361 5
+ 2530 1
+ 2369 5
= 2531 2532
all 2533
spec 29 47 245
spec 2534 1 2535
spec 2529 5 2536
refl 2501
law 2538
subst 2526 2500 2505 2537 2539
subst 2504 2506 2463 2525 2540
addS 48 5
law 2542
subst 2499 2501 2463 2541 2543
+ 1 128
= 2494 2545
refl 2492
law 2547
subst 2546 46 48 245 2548
subst 2495 2496 2463 2544 2549
mulS 6 1
law 2551
subst 2491 2492 2463 2550 2552
intro 2553
gen 2554
mp 2466 2489 2555
gen 2556
mp 51 2461 2557
intro 2558
* 39 139
= 2560 139
imp 44 2561
all 2562
* 39 0
= 2564 0
ind 44
mul0 39
law 2567
mp 2565 2566 2568
* 39 6
= 2570 1
+ 43 39
+ 791 39
= 2573 1
+ 43 0
s 2575
+ 791 0
s 2577
= 2578 1
s 43
s 791
= 2581 139
refl 2580
law 2583
subst 2582 43 1 245 2584
= 2578 139
add0 43
law 2587
refl 2576
law 2589
subst 2586 2575 43 2588 2590
subst 2579 2580 139 2585 2591
addS 43 0
law 2593
subst 2574 2576 139 2592 2594
mulS 39 1
law 2596
subst 2571 2572 139 2595 2597
intro 2598
gen 2599
mp 2563 2569 2600
mp 45 2559 2601
intro 2602
= 760 1
+ 2421 1
+ 2317 5
= 2606 1
= 2606 13
refl 2605
law 2609
subst 2608 2421 0 2432 2610
subst 2607 2 1 2250 2611
mulS 1 0
law 2613
subst 2604 2605 1 2612 2614
gen 2615
mp 42 2603 2616
intro 2617
* 0 139
= 2619 0
imp 37 2620
all 2621
* 0 0
= 2623 0
ind 37
mul0 0
law 2626
mp 2624 2625 2627
* 0 6
= 2629 1
+ 36 0
+ 2425 0
= 2632 1
add0 36
law 2634
subst 2633 36 0 245 2635
mulS 0 1
law 2637
subst 2630 2631 0 2636 2638
intro 2639
gen 2640
mp 2622 2628 2641
mp 38 2618 2642
intro 2643
+ 94 18
= 2645 1
+ 2263 5
= 2647 1
+ 2040 1
+ 17 94
+ 2650 1
+ 17 95
= 2651 2652
spec 918 17 919
spec 2653 1 2654
= 2647 13
spec 1399 5 1400
refl 19
law 2658
subst 2656 18 2040 2657 2659
subst 2648 2649 31 2655 2660
= 1 2647
+ 2263 1
+ 94 25
= 2663 2664
spec 1277 5 1278
spec 2665 1 2666
subst 2662 19 20 2667 2659
subst 2646 19 31 2661 2668
gen 2669
gen 2670
gen 2671
mp 35 2644 2672
intro 2673
+ 17 13
+ 117 17
= 1 2676
spec 1277 1 1278
spec 917 5 2678
refl 26
law 2680
subst 2677 26 2675 2679 2681
= 2645 95
refl 20
law 2684
subst 2683 8 13 2095 2685
subst 2646 2675 26 2682 2686
subst 2648 20 26 2687 2667
gen 2688
gen 2689
gen 2690
mp 30 2674 2691
intro 2692
+ 18 139
+ 17 2309
= 2694 2695
imp 21 2696
all 2697
+ 8 0
+ 5 1624
= 2699 2700
ind 21
+ 18 0
= 2703 1
= 18 25
= 1 849
refl 1624
law 2707
subst 2706 1624 1 1628 2708
refl 8
law 2710
subst 2705 1 1624 2709 2711
add0 8
law 2713
subst 2704 8 2700 2712 2714
mp 2701 2702 2715
+ 2263 6
= 2717 1
s 19
s 2647
= 2720 1
s 20
s 2645
= 2723 1
+ 17 9
+ 94 2353
= 2726 95
= 1 2349
refl 2309
law 2729
subst 2728 2309 9 2404 2730
refl 2725
law 2732
subst 2727 9 2309 2731 2733
= 1 2726
addS 17 8
law 2736
subst 2735 2725 2722 2737 2733
subst 2724 2725 2695 2734 2738
= 2720 139
refl 2719
law 2741
subst 2740 19 20 245 2742
subst 2721 2722 2695 2739 2743
addS 18 1
law 2745
subst 2718 2719 2695 2744 2746
intro 2747
gen 2748
mp 2698 2716 2749
gen 2750
gen 2751
mp 24 2693 2752
intro 2753
+ 139 5
= 2309 2755
imp 14 2756
all 2757
= 1624 2
ind 14
+ 0 5
= 1 2761
refl 2
law 2763
subst 2762 2 1 2250 2764
subst 2228 1 2 2765 1628
mp 2759 2760 2766
= 2349 1
= 2353 1
s 13
+ 6 17
= 1 2771
spec 11 1 245
spec 10 5 2773
refl 2755
law 2775
subst 2772 2755 2770 2774 2776
= 2353 139
refl 9
law 2779
subst 2778 8 13 245 2780
subst 2769 2770 2755 2777 2781
subst 2768 9 2755 2782 2404
intro 2783
gen 2784
mp 2758 2767 2785
gen 2786
mp 16 2754 2787
intro 2788
+ 6 139
s 2309
= 2790 2791
imp 10 2792
all 2793
+ 139 0
= 2795 1625
ind 10
+ 6 0
= 2798 1
subst 1802 1 1624 2709 1827
add0 139
law 2801
subst 2799 139 1625 2800 2802
mp 2796 2797 2803
+ 128 6
= 2805 1
s 7
+ 128 5
s 2808
= 2809 1
s 9
s 2353
= 2812 139
refl 2811
law 2814
subst 2813 9 2309 2731 2815
= 2809 139
refl 2807
law 2818
subst 2817 7 9 245 2819
subst 2810 2811 2791 2816 2820
addS 6 1
law 2822
subst 2806 2807 2791 2821 2823
intro 2824
gen 2825
mp 2794 2804 2826
gen 2827
mp 12 2789 2828
intro 2829
+ 0 139
= 2831 139
imp 3 2832
all 2833
+ 0 0
= 2835 0
ind 3
add0 0
law 2838
mp 2836 2837 2839
+ 0 6
= 2841 1
s 2
s 2761
= 2844 139
refl 2843
law 2846
subst 2845 2 1 245 2847
addS 0 1
law 2849
subst 2842 2843 139 2848 2850
intro 2851
gen 2852
mp 2834 2840 2853
mp 4 2830 2854"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 4
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 4 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((((∀ n4 : Nat, ((((Nat.succ n0) + n4) = n1) → False)) → False) → (n2 = ((n1 * n1) + n0))) → ((((∀ n4 : Nat, (((n1 + n4) = n0) → False)) → False) → (n2 = (((n0 * n0) + n0) + n1))) → False)) → False) → ((((((∀ n4 : Nat, (((n0 + n4) = n1) → False)) → False) → (n3 = n1)) → ((((∀ n4 : Nat, (((n1 + n4) = n0) → False)) → False) → (n3 = n0)) → False)) → False) → ((∀ n4 : Nat, ((((Nat.succ n2) + n4) = ((Nat.succ n3) * (Nat.succ n3))) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((∃ n4 : Nat, (((Nat.succ n0) + n4) = n1)) → (n2 = ((n1 * n1) + n0))) ∧ ((∃ n4 : Nat, ((n1 + n4) = n0)) → (n2 = (((n0 * n0) + n0) + n1)))) → ((((∃ n4 : Nat, ((n0 + n4) = n1)) → (n3 = n1)) ∧ ((∃ n4 : Nat, ((n1 + n4) = n0)) → (n3 = n0))) → (∃ n4 : Nat, (((Nat.succ n2) + n4) = ((Nat.succ n3) * (Nat.succ n3)))))))))) :=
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
