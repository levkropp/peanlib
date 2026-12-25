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
  peanis_table% "v n5
s 0
v n0
+ 1 2
v n4
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n3
= 3 10
imp 11 6
all 12
imp 13 6
v n1
v n2
* 16 16
+ 17 4
= 15 18
imp 14 19
+ 10 2
= 21 0
imp 22 6
all 23
imp 24 6
* 4 4
+ 26 4
+ 27 16
= 15 28
imp 25 29
imp 30 6
imp 20 31
imp 32 6
s 4
+ 34 2
= 35 10
imp 36 6
all 37
imp 38 6
+ 17 10
= 2 40
imp 39 41
= 21 4
imp 43 6
all 44
imp 45 6
* 10 10
+ 47 10
+ 48 16
= 2 49
imp 46 50
imp 51 6
imp 42 52
imp 53 6
s 16
+ 55 2
= 56 15
imp 57 6
all 58
imp 59 6
imp 54 60
imp 33 61
imp 9 62
all 63
all 64
all 65
all 66
all 67"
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
* 6 1
* 5 1
+ 40 1
= 39 41
all 42
all 43
* 1 5
= 40 45
all 46
all 47
* 17 8
* 17 5
* 17 1
+ 50 51
= 49 52
all 53
all 54
all 55
* 18 1
+ 51 40
= 57 58
all 59
all 60
all 61
= 8 5
bot
imp 63 64
all 65
imp 66 64
all 67
= 2 5
imp 69 64
all 70
imp 71 64
all 72
= 8 6
imp 74 64
all 75
imp 76 64
all 77
= 5 1
= 25 5
imp 80 64
all 81
imp 82 64
imp 79 83
all 84
all 85
v n3
+ 87 1
= 88 17
imp 89 64
all 90
imp 91 64
= 88 5
imp 93 64
all 94
imp 95 64
imp 83 96
imp 92 97
all 98
all 99
all 100
v n4
+ 102 1
= 103 87
imp 104 64
all 105
imp 106 64
+ 102 17
+ 108 1
+ 87 5
= 109 110
imp 111 64
all 112
imp 113 64
imp 83 114
imp 107 115
all 116
all 117
all 118
all 119
* 102 17
+ 121 1
* 87 5
= 122 123
imp 124 64
all 125
imp 126 64
imp 83 127
imp 107 128
all 129
all 130
all 131
all 132
s 17
+ 134 1
= 135 6
imp 136 64
all 137
imp 138 64
imp 83 139
all 140
all 141
= 1 0
imp 143 64
s 1
= 5 145
imp 146 64
all 147
imp 148 64
imp 144 149
all 150
imp 83 64
= 8 17
imp 153 64
all 154
imp 155 64
imp 152 156
all 157
all 158
imp 79 64
= 135 5
imp 161 64
all 162
imp 163 64
imp 160 164
imp 83 165
all 166
all 167
= 7 17
imp 169 64
all 170
imp 171 64
imp 152 172
all 173
all 174
imp 164 64
imp 176 156
all 177
all 178
s 102
+ 180 1
= 181 87
imp 182 64
all 183
imp 184 64
s 108
+ 186 1
= 187 110
imp 188 64
all 189
imp 190 64
imp 83 191
imp 185 192
all 193
all 194
all 195
all 196
v n5
s 198
+ 199 1
= 200 87
imp 201 64
all 202
imp 203 64
imp 204 64
hyp
= 88 198
imp 207 64
all 208
imp 209 64
= 88 102
imp 211 64
all 212
imp 213 64
* 102 102
+ 215 102
+ 216 17
= 1 17
* 17 17
+ 219 102
= 5 220
imp 204 221
= 5 217
imp 210 223
imp 224 64
imp 222 225
mp 224 206 206
intro 227
intro 228
mp 226 206 229
intro 230
dne 231
mp 210 232 206
refl 5
law 234
subst 218 5 217 233 235
v n6
* 237 237
+ 238 237
+ 239 102
s 240
+ 241 1
= 242 5
imp 243 64
all 244
imp 245 64
* 87 87
+ 247 87
+ 248 17
= 1 5
+ 219 87
= 1 251
imp 185 252
= 1 249
imp 214 254
imp 255 64
imp 253 256
mp 255 206 206
intro 258
intro 259
mp 257 206 260
intro 261
dne 262
mp 214 263 206
refl 1
law 265
subst 250 1 249 264 266
= 88 87
imp 268 64
all 269
imp 270 64
* 198 198
+ 272 198
s 273
+ 274 1
= 275 216
imp 276 64
all 277
imp 278 64
s 239
+ 280 1
= 281 273
imp 282 64
all 283
imp 284 64
= 103 5
imp 286 64
all 287
imp 288 64
+ 273 5
= 242 290
imp 291 64
all 292
imp 293 64
imp 289 294
imp 285 295
v n7
* 297 297
+ 298 297
s 299
+ 300 1
= 301 239
imp 302 64
all 303
imp 304 64
+ 299 17
s 306
+ 307 1
+ 239 5
= 308 309
imp 310 64
all 311
imp 312 64
imp 83 313
imp 305 314
all 315
v n8
* 317 317
+ 318 317
s 319
+ 320 1
= 321 87
imp 322 64
all 323
imp 324 64
+ 319 17
s 326
+ 327 1
= 328 110
imp 329 64
all 330
imp 331 64
imp 83 332
imp 325 333
all 334
all 335
spec 196 216 206
spec 336 248 337
spec 316 17 338
spec 296 17 339
+ 198 272
s 341
+ 342 1
= 343 216
imp 344 64
all 345
imp 346 64
= 275 342
imp 348 64
all 349
imp 350 64
+ 237 238
s 352
= 281 353
imp 354 64
all 355
imp 356 64
+ 353 1
= 358 5
imp 359 64
all 360
imp 361 64
= 281 5
imp 363 64
all 364
imp 365 64
imp 362 366
imp 357 367
= 301 17
imp 369 64
all 370
imp 371 64
= 301 5
imp 373 64
all 374
imp 375 64
imp 83 376
imp 372 377
all 378
+ 102 215
s 380
s 216
spec 100 382 206
spec 379 381 383
spec 368 248 384
= 382 381
= 274 1
imp 387 366
spec 85 382 206
spec 388 381 389
s 0
+ 391 380
= 1 342
= 342 1
+ 380 391
+ 341 391
= 396 1
+ 391 215
+ 102 398
+ 391 1
+ 198 400
+ 198 1
+ 391 402
= 401 403
+ 237 8
+ 237 1
+ 5 406
= 405 407
all 408
spec 34 102 206
spec 409 391 410
spec 404 215 411
+ 215 391
+ 102 413
+ 272 391
+ 198 415
= 416 402
+ 272 1
+ 1 272
= 418 419
spec 15 215 206
spec 420 391 421
refl 414
law 423
subst 417 413 398 422 424
+ 341 1
+ 198 418
= 426 427
+ 237 5
+ 429 1
= 430 405
all 431
spec 23 102 206
spec 432 215 433
spec 428 391 434
subst 397 414 399 425 435
subst 397 399 392 412 436
= 1 396
+ 380 0
s 439
+ 341 0
s 441
= 442 145
add0 380
law 444
refl 440
law 446
subst 443 439 380 445 447
addS 380 0
law 449
subst 397 440 381 448 450
refl 395
law 452
subst 438 395 381 451 453
subst 394 395 392 437 454
refl 381
law 456
subst 393 381 392 455 457
= 274 145
spec 420 102 421
refl 382
law 461
subst 459 216 380 460 462
subst 387 381 395 454 463
subst 387 395 392 437 464
subst 387 392 381 458 465
mp 386 390 466
mp 351 385 467
+ 380 1
= 469 216
imp 470 64
all 471
imp 472 64
= 343 380
imp 474 64
all 475
imp 476 64
= 358 341
imp 478 64
all 479
imp 480 64
= 426 5
imp 482 64
all 483
imp 484 64
imp 485 362
imp 481 486
+ 297 298
s 488
+ 489 1
= 490 17
imp 491 64
all 492
imp 493 64
= 490 5
imp 495 64
all 496
imp 497 64
imp 83 498
imp 494 499
all 500
+ 87 247
spec 100 381 206
spec 501 502 503
spec 487 248 504
= 418 215
imp 506 64
all 507
imp 508 64
= 200 102
imp 510 64
all 511
imp 512 64
s 237
+ 514 1
= 515 198
imp 516 64
all 517
imp 518 64
+ 238 1
= 520 5
imp 521 64
all 522
imp 523 64
+ 198 5
= 358 525
imp 526 64
all 527
imp 528 64
imp 524 529
imp 519 530
s 297
+ 532 1
= 533 237
imp 534 64
all 535
imp 536 64
+ 297 17
s 538
+ 539 1
= 540 429
imp 541 64
all 542
imp 543 64
imp 83 544
imp 537 545
all 546
s 317
+ 548 1
= 549 87
imp 550 64
all 551
imp 552 64
+ 317 17
s 554
+ 555 1
= 556 110
imp 557 64
all 558
imp 559 64
imp 83 560
imp 553 561
all 562
all 563
spec 196 102 206
spec 564 87 565
spec 547 215 566
spec 531 247 567
mp 513 568 206
= 402 102
imp 570 64
all 571
imp 572 64
= 406 198
imp 574 64
all 575
imp 576 64
= 406 5
imp 578 64
all 579
imp 580 64
* 198 5
= 520 582
imp 583 64
all 584
imp 585 64
imp 581 586
imp 577 587
+ 297 1
= 589 237
imp 590 64
all 591
imp 592 64
* 297 17
+ 594 1
* 237 5
= 595 596
imp 597 64
all 598
imp 599 64
imp 83 600
imp 593 601
all 602
+ 317 1
= 604 87
imp 605 64
all 606
imp 607 64
* 317 17
+ 609 1
= 610 123
imp 611 64
all 612
imp 613 64
imp 83 614
imp 608 615
all 616
all 617
spec 132 102 206
spec 618 87 619
spec 603 102 620
spec 588 87 621
= 402 199
imp 623 64
all 624
imp 625 64
= 406 514
imp 627 64
all 628
imp 629 64
= 515 5
imp 631 64
all 632
imp 633 64
imp 634 581
imp 630 635
= 589 17
imp 637 64
all 638
imp 639 64
= 589 5
imp 641 64
all 642
imp 643 64
imp 83 644
imp 640 645
all 646
spec 100 102 206
spec 647 180 648
spec 636 87 649
spec 77 102 206
mp 626 650 651
mp 513 652 206
mp 573 622 653
mp 573 654 653
mp 509 569 655
mp 477 505 656
= 502 248
= 380 1
imp 659 485
spec 85 502 206
spec 660 248 661
= 1 216
+ 215 1
+ 1 215
= 664 665
spec 15 247 206
spec 666 87 667
refl 248
law 669
subst 663 248 502 668 670
mp 658 662 671
mp 473 657 672
mp 347 468 673
mp 279 340 674
spec 67 17 206
mp 271 675 676
subst 246 249 1 267 677
subst 172 217 5 236 678
intro 679
= 103 237
imp 681 64
all 682
imp 683 64
imp 581 289
imp 684 685
= 402 17
imp 687 64
all 688
imp 689 64
= 402 5
imp 691 64
all 692
imp 693 64
imp 83 694
imp 690 695
all 696
spec 100 17 206
spec 697 102 698
spec 686 87 699
mp 210 700 206
mp 573 701 653
mp 214 680 702
intro 703
imp 634 64
= 8 237
imp 706 64
all 707
imp 708 64
imp 705 709
spec 178 102 206
spec 710 17 711
mp 205 712 206
mp 210 704 713
mp 164 206 714
intro 715
imp 185 64
mp 222 206 206
intro 718
intro 719
mp 226 206 720
intro 721
dne 722
mp 204 723 206
subst 218 5 220 724 235
+ 215 237
s 726
+ 727 1
= 728 5
imp 729 64
all 730
imp 731 64
+ 248 1
+ 216 87
= 733 734
imp 735 64
all 736
imp 737 64
+ 247 198
s 739
+ 740 1
= 741 248
imp 742 64
all 743
imp 744 64
= 728 216
imp 746 64
all 747
imp 748 64
+ 216 1
= 750 5
imp 751 64
all 752
imp 753 64
imp 754 732
imp 749 755
+ 272 297
s 757
+ 758 1
= 759 17
imp 760 64
all 761
imp 762 64
= 759 5
imp 764 64
all 765
imp 766 64
imp 83 767
imp 763 768
all 769
+ 219 17
s 220
spec 100 772 206
spec 770 771 773
spec 756 249 774
+ 198 247
s 776
+ 777 1
= 778 248
imp 779 64
all 780
imp 781 64
= 741 777
imp 783 64
all 784
imp 785 64
+ 237 215
s 787
= 728 788
imp 789 64
all 790
imp 791 64
+ 788 1
= 793 5
imp 794 64
all 795
imp 796 64
imp 797 732
imp 792 798
+ 102 219
s 800
spec 770 801 773
spec 799 771 802
= 772 801
= 740 1
imp 805 732
spec 85 772 206
spec 806 801 807
+ 391 220
= 1 777
= 777 1
+ 220 391
+ 739 391
= 813 1
+ 391 102
+ 219 815
+ 247 400
+ 247 1
+ 391 818
= 817 819
+ 215 8
+ 5 664
= 821 822
all 823
spec 34 219 206
spec 824 391 825
spec 820 102 826
+ 102 391
+ 219 828
+ 198 391
+ 247 830
= 831 818
+ 1 198
= 402 833
spec 15 102 206
spec 834 391 835
refl 829
law 837
subst 832 828 815 836 838
+ 739 1
+ 247 402
= 840 841
+ 215 5
+ 843 1
= 844 821
all 845
spec 23 219 206
spec 846 102 847
spec 842 391 848
subst 814 829 816 839 849
subst 814 816 809 827 850
= 1 813
+ 220 0
s 853
+ 739 0
s 855
= 856 145
add0 220
law 858
refl 854
law 860
subst 857 853 220 859 861
addS 220 0
law 863
subst 814 854 772 862 864
refl 812
law 866
subst 852 812 772 865 867
= 777 145
spec 834 219 835
refl 801
law 871
subst 869 800 220 870 872
subst 811 772 812 868 873
subst 811 812 809 851 874
subst 810 801 809 875 872
subst 805 812 809 851 868
subst 805 809 801 876 877
mp 804 808 878
mp 786 803 879
+ 502 1
= 881 248
imp 882 64
all 883
imp 884 64
= 778 502
imp 886 64
all 887
imp 888 64
= 793 380
imp 890 64
all 891
imp 892 64
= 469 5
imp 894 64
all 895
imp 896 64
imp 897 797
imp 893 898
+ 297 272
s 900
+ 901 1
= 902 17
imp 903 64
all 904
imp 905 64
= 902 5
imp 907 64
all 908
imp 909 64
imp 83 910
imp 906 911
all 912
+ 17 219
spec 100 801 206
spec 913 914 915
spec 899 771 916
= 818 247
imp 918 64
all 919
imp 920 64
= 515 102
imp 922 64
all 923
imp 924 64
= 664 5
imp 926 64
all 927
imp 928 64
+ 102 5
= 793 930
imp 931 64
all 932
imp 933 64
imp 929 934
imp 925 935
= 533 198
imp 937 64
all 938
imp 939 64
= 540 525
imp 941 64
all 942
imp 943 64
imp 83 944
imp 940 945
all 946
spec 564 17 565
spec 947 219 948
spec 936 219 949
mp 204 950 206
spec 67 219 206
mp 921 951 952
mp 889 917 953
= 914 771
= 502 1
imp 956 897
spec 85 914 206
spec 957 771 958
= 1 248
+ 1 247
= 818 961
spec 15 219 206
spec 962 17 963
refl 771
law 965
subst 960 771 914 964 966
mp 955 959 967
mp 885 954 968
mp 782 880 969
mp 745 775 970
= 733 248
imp 972 64
all 973
imp 974 64
= 750 216
imp 976 64
all 977
imp 978 64
imp 754 754
imp 979 980
+ 273 1
= 982 17
imp 983 64
all 984
imp 985 64
= 982 5
imp 987 64
all 988
imp 989 64
imp 83 990
imp 986 991
all 992
spec 100 771 206
spec 993 771 994
spec 981 249 995
= 771 771
= 248 1
imp 998 754
spec 85 771 206
spec 999 771 1000
mp 997 1001 966
mp 975 996 1002
+ 102 87
+ 215 1004
+ 1005 1
= 1006 734
imp 1007 64
all 1008
imp 1009 64
= 733 1005
imp 1011 64
all 1012
imp 1013 64
+ 198 102
+ 272 1015
= 750 1016
imp 1017 64
all 1018
imp 1019 64
+ 1016 1
= 1021 5
imp 1022 64
all 1023
imp 1024 64
imp 1025 754
imp 1020 1026
+ 87 17
+ 247 1028
spec 993 1029 994
spec 1027 249 1030
= 88 1004
imp 1032 64
all 1033
imp 1034 64
= 818 215
imp 1036 64
all 1037
imp 1038 64
= 664 272
imp 1040 64
all 1041
imp 1042 64
+ 272 5
= 750 1044
imp 1045 64
all 1046
imp 1047 64
imp 289 1048
imp 1043 1049
= 418 238
imp 1051 64
all 1052
imp 1053 64
+ 272 17
+ 1055 1
+ 238 5
= 1056 1057
imp 1058 64
all 1059
imp 1060 64
imp 83 1061
imp 1054 1062
all 1063
= 520 87
imp 1065 64
all 1066
imp 1067 64
+ 238 17
+ 1069 1
= 1070 110
imp 1071 64
all 1072
imp 1073 64
imp 83 1074
imp 1068 1075
all 1076
all 1077
spec 119 219 206
spec 1078 247 1079
spec 1064 17 1080
spec 1050 1028 1081
= 103 198
imp 1083 64
all 1084
imp 1085 64
= 664 582
imp 1087 64
all 1088
imp 1089 64
imp 289 1090
imp 1086 1091
= 402 237
imp 1093 64
all 1094
imp 1095 64
* 198 17
+ 1097 1
= 1098 596
imp 1099 64
all 1100
imp 1101 64
imp 83 1102
imp 1096 1103
all 1104
= 406 87
imp 1106 64
all 1107
imp 1108 64
* 237 17
+ 1110 1
= 1111 123
imp 1112 64
all 1113
imp 1114 64
imp 83 1115
imp 1109 1116
all 1117
all 1118
spec 132 17 206
spec 1119 87 1120
spec 1105 17 1121
spec 1092 87 1122
mp 214 1123 206
mp 214 1124 206
mp 1039 1082 1125
+ 17 87
= 1127 1028
spec 1033 87 206
= 1 1004
+ 1 102
= 103 1131
spec 15 87 206
spec 1132 17 1133
refl 1028
law 1135
subst 1130 1028 1127 1134 1136
mp 1128 1129 1137
intro 1138
mp 1035 1126 1139
mp 1014 1031 1140
= 1029 249
= 1005 1
imp 1143 1025
spec 85 1029 206
spec 1144 249 1145
+ 17 502
= 1 734
= 734 1
+ 502 17
+ 380 87
= 1151 1
+ 17 247
+ 87 1153
+ 102 88
+ 87 103
= 1155 1156
+ 198 8
+ 5 402
= 1158 1159
all 1160
spec 34 87 206
spec 1161 17 1162
spec 1157 247 1163
+ 247 17
+ 87 1165
+ 215 87
+ 102 1167
= 1168 103
spec 666 17 667
refl 1166
law 1171
subst 1169 1165 1153 1170 1172
+ 102 664
= 469 1174
+ 525 1
= 1176 1158
all 1177
spec 23 87 206
spec 1178 247 1179
spec 1175 17 1180
subst 1152 1166 1154 1173 1181
subst 1152 1154 1147 1164 1182
+ 1 87
= 734 1184
refl 249
law 1186
subst 1185 248 502 668 1187
subst 1149 1150 1147 1183 1188
subst 1148 249 1147 1189 1187
+ 247 1127
+ 87 102
+ 215 1192
= 1193 1
+ 17 248
+ 87 216
= 1196 88
refl 1195
law 1198
subst 1197 248 502 668 1199
+ 215 88
+ 87 664
= 1201 1202
+ 272 8
+ 5 418
= 1204 1205
all 1206
spec 34 247 206
spec 1207 17 1208
spec 1203 87 1209
subst 1194 1195 1147 1200 1210
= 1005 664
refl 1029
law 1213
subst 1212 1028 1127 1134 1214
subst 1143 1191 1147 1211 1215
subst 1143 1147 249 1190 1216
mp 1142 1146 1217
mp 1010 1141 1218
mp 738 1003 1219
mp 738 971 1220
subst 732 249 1 267 1221
subst 172 220 5 725 1222
intro 1223
= 200 5
imp 1225 64
all 1226
imp 1227 64
imp 1228 64
= 8 198
imp 1230 64
all 1231
imp 1232 64
imp 1229 1233
spec 178 87 206
spec 1234 17 1235
mp 717 1236 206
mp 214 1224 1237
mp 164 206 1238
intro 1239
mp 253 206 206
intro 1241
intro 1242
mp 257 206 1243
intro 1244
dne 1245
mp 185 1246 206
subst 250 1 251 1247 266
+ 247 102
= 778 1249
imp 1250 64
all 1251
imp 1252 64
spec 799 251 802
mp 786 1254 879
+ 102 247
+ 1256 1
= 1257 1249
imp 1258 64
all 1259
imp 1260 64
= 778 1256
imp 1262 64
all 1263
imp 1264 64
+ 198 215
= 793 1266
imp 1267 64
all 1268
imp 1269 64
+ 1266 1
= 1271 5
imp 1272 64
all 1273
imp 1274 64
imp 1275 797
imp 1270 1276
+ 87 219
spec 913 1278 915
spec 1277 251 1279
= 793 525
imp 1281 64
all 1282
imp 1283 64
imp 929 1284
imp 519 1285
spec 547 219 566
spec 1286 219 1287
mp 513 1288 206
mp 921 1289 952
mp 1265 1280 1290
= 1278 251
= 1256 1
imp 1293 1275
spec 85 1278 206
spec 1294 251 1295
spec 1132 219 1133
mp 1292 1296 1297
mp 1261 1291 1298
mp 1253 1255 1299
subst 732 251 1 1248 1300
subst 172 220 5 725 1301
mp 164 206 1302
intro 1303
mp 717 1240 1304
intro 1305
dne 1306
mp 164 206 1307
intro 1308
mp 205 716 1309
intro 1310
dne 1311
intro 1312
intro 1313
intro 1314
gen 1315
gen 1316
gen 1317
gen 1318
gen 1319
intro 1320
+ 180 17
+ 1322 1
= 1323 110
imp 1324 64
all 1325
imp 1326 64
= 187 1322
imp 1328 64
all 1329
imp 1330 64
+ 198 87
s 1332
+ 1333 1
+ 199 87
= 1334 1335
imp 1336 64
all 1337
imp 1338 64
+ 1335 1
= 1340 5
imp 1341 64
all 1342
imp 1343 64
= 1334 5
imp 1345 64
all 1346
imp 1347 64
imp 1344 1348
imp 1339 1349
+ 237 102
s 1351
+ 1352 1
= 1353 17
imp 1354 64
all 1355
imp 1356 64
= 1353 5
imp 1358 64
all 1359
imp 1360 64
imp 83 1361
imp 1357 1362
all 1363
s 87
+ 1365 5
s 110
spec 100 1367 206
spec 1364 1366 1368
spec 1350 25 1369
= 1367 1366
= 186 1
imp 1372 1348
spec 85 1367 206
spec 1373 1366 1374
= 1 1322
s 103
= 181 1377
spec 11 87 206
spec 1378 5 1379
refl 1366
law 1381
subst 1376 1366 1367 1380 1382
mp 1371 1375 1383
mp 1331 1370 1384
= 1340 930
imp 1386 64
all 1387
imp 1388 64
imp 96 1389
imp 513 1390
+ 514 17
+ 1392 1
= 1393 525
imp 1394 64
all 1395
imp 1396 64
imp 83 1397
imp 519 1398
all 1399
= 533 87
imp 1401 64
all 1402
imp 1403 64
+ 532 17
+ 1405 1
= 1406 110
imp 1407 64
all 1408
imp 1409 64
imp 83 1410
imp 1404 1411
all 1412
all 1413
spec 119 1365 206
spec 1414 17 1415
spec 1400 5 1416
spec 1391 1 1417
mp 185 1418 206
mp 83 1419 206
mp 1327 1385 1420
intro 1421
intro 1422
gen 1423
gen 1424
gen 1425
gen 1426
mp 197 1321 1427
intro 1428
imp 156 64
spec 174 1 206
spec 173 5 1431
mp 1430 1432 206
mp 164 206 1433
intro 1434
dne 1435
intro 1436
gen 1437
gen 1438
mp 179 1429 1439
intro 1440
imp 250 64
spec 167 1 206
spec 166 5 1443
imp 96 64
= 8 87
imp 1446 64
all 1447
imp 1448 64
imp 1445 1449
spec 158 5 206
spec 1450 1 1451
mp 152 1452 206
mp 156 1444 1453
= 17 1
imp 1455 96
spec 85 5 206
spec 1456 1 1457
subst 250 1 5 206 266
mp 79 1458 1459
mp 83 206 1460
intro 1461
mp 1442 1454 1462
intro 1463
gen 1464
gen 1465
mp 175 1441 1466
intro 1467
+ 1365 1
= 1469 17
imp 1470 64
all 1471
imp 1472 64
spec 150 1 206
mp 144 1474 206
spec 183 1 206
+ 180 5
= 1477 1
= 1 87
= 1 108
refl 110
law 1481
subst 1480 110 17 206 1482
refl 17
law 1484
subst 1479 17 110 1483 1485
= 1477 103
subst 218 5 145 206 235
+ 391 1184
+ 87 145
+ 102 6
= 1 1491
= 1491 1
+ 87 400
+ 391 5
+ 102 1495
= 1496 1
+ 391 88
+ 391 930
= 1499 400
spec 1132 1 1133
refl 1498
law 1502
subst 1500 88 1184 1501 1503
+ 102 400
+ 391 103
= 1505 1506
spec 1161 391 1162
spec 1507 1 1508
subst 1497 1498 1489 1504 1509
= 1491 103
= 6 1
+ 1 391
spec 15 1 206
spec 14 391 1514
+ 5 391
= 1 1516
= 1516 1
+ 1 0
s 1519
+ 5 0
s 1521
= 1522 145
add0 1
law 1524
refl 1520
law 1526
subst 1523 1519 1 1525 1527
addS 1 0
law 1529
subst 1518 1520 145 1528 1530
refl 1513
law 1532
subst 1517 1513 145 1531 1533
subst 1512 1513 400 1515 1534
refl 1490
law 1536
subst 1511 145 400 1535 1537
subst 1493 1494 1489 1510 1538
subst 1492 1490 1489 1539 1537
+ 391 87
+ 1541 1
+ 815 5
= 1543 1
+ 815 1
= 1545 1506
+ 1495 1
+ 391 8
= 1547 1548
all 1549
spec 23 391 206
spec 1550 87 1551
spec 1546 1 1552
subst 1544 1498 1489 1504 1553
= 1477 13
= 180 1
+ 87 391
spec 1132 391 1133
= 1 828
= 828 1
+ 87 0
s 1561
+ 102 0
s 1563
= 1564 145
add0 87
law 1566
refl 1562
law 1568
subst 1565 1561 87 1567 1569
addS 87 0
law 1571
subst 1560 1562 1365 1570 1572
refl 1557
law 1574
subst 1559 1557 1365 1573 1575
subst 1556 1557 1541 1558 1576
refl 1469
law 1578
subst 1555 1365 1541 1577 1579
subst 1478 1542 1489 1554 1580
subst 1478 1489 1490 1540 1581
subst 1487 145 5 1488 1582
subst 1478 110 17 1486 1583
mp 1470 1476 1584
intro 1585
mp 185 206 1586
intro 1587
gen 1588
mp 148 1475 1589
intro 1590
dne 1591
mp 1473 206 1592
intro 1593
= 17 5
= 87 1
= 87 88
subst 250 1 0 206 266
= 1 1561
+ 17 0
add0 17
law 1601
refl 1600
law 1603
subst 1599 1600 17 1602 1604
subst 1597 0 1 1598 1605
subst 1596 25 5 206 1606
mp 1595 206 1607
intro 1608
dne 1609
mp 1473 206 1610
intro 1611
mp 144 1594 1612
intro 1613
dne 1614
mp 1473 206 1615
intro 1616
gen 1617
mp 82 206 1618
intro 1619
dne 1620
intro 1621
intro 1622
gen 1623
gen 1624
mp 168 1468 1625
intro 1626
= 8 134
imp 1628 64
all 1629
imp 1630 64
imp 176 1631
all 1632
imp 158 1633
all 1634
imp 72 64
= 8 0
imp 1637 64
all 1638
imp 1639 64
imp 1636 1640
all 1641
ind 158
spec 72 1 206
mp 72 206 1644
intro 1645
dne 1646
intro 1647
gen 1648
mp 1642 1643 1649
= 25 1365
imp 1651 64
all 1652
imp 1653 64
= 8 180
imp 1655 64
all 1656
imp 1657 64
spec 141 1 206
spec 140 17 1659
imp 289 64
= 8 102
imp 1662 64
all 1663
imp 1664 64
imp 1661 1665
spec 1666 1 206
= 181 5
imp 1668 64
all 1669
imp 1670 64
= 181 6
imp 1672 64
all 1673
imp 1674 64
imp 289 1675
spec 141 17 206
spec 1676 1 1677
mp 96 1678 206
subst 1671 145 5 1488 1679
mp 1473 206 1680
intro 1681
mp 1445 1667 1682
mp 1449 1660 1683
subst 1658 145 5 1488 1684
mp 1654 206 1685
intro 1686
gen 1687
mp 148 1475 1688
intro 1689
dne 1690
mp 1631 206 1691
intro 1692
= 8 1365
imp 1694 64
all 1695
imp 1696 64
spec 72 6 206
subst 1697 0 1 1598 1698
mp 1631 206 1699
intro 1700
mp 144 1693 1701
intro 1702
dne 1703
intro 1704
gen 1705
intro 1706
gen 1707
mp 1635 1650 1708
mp 159 1627 1709
intro 1710
= 145 0
imp 1712 64
= 6 145
imp 1714 64
all 1715
imp 1716 64
imp 1713 1717
imp 150 1718
all 1719
= 0 0
imp 1721 64
= 0 145
imp 1723 64
all 1724
imp 1725 64
imp 1722 1726
ind 150
refl 0
law 1729
mp 1721 206 1730
intro 1731
dne 1732
intro 1733
mp 1727 1728 1734
= 145 145
spec 1715 1 206
refl 145
law 1738
mp 1736 1737 1739
intro 1740
intro 1741
intro 1742
gen 1743
mp 1720 1735 1744
mp 151 1711 1745
intro 1746
= 1469 134
imp 1748 64
all 1749
imp 1750 64
spec 1749 1 206
= 1366 145
= 1 110
refl 25
law 1755
subst 1754 25 5 206 1756
subst 218 5 25 1757 235
= 1366 1
+ 1 17
+ 391 1760
s 25
= 1 1367
= 1367 1
+ 1760 391
+ 5 87
+ 1766 391
= 1767 1
+ 391 17
+ 1 1769
+ 5 400
= 1771 1548
spec 34 1 206
spec 33 391 1773
spec 1772 17 1774
+ 17 391
+ 1 1776
+ 5 1557
= 1778 8
= 88 1184
spec 15 17 206
spec 1780 391 1781
refl 1777
law 1783
subst 1779 1776 1769 1782 1784
+ 1766 1
+ 5 88
= 1786 1787
spec 23 1 206
spec 22 17 1789
spec 1788 391 1790
subst 1768 1777 1770 1785 1791
subst 1768 1770 1761 1775 1792
s 1760
= 1 1767
+ 1760 0
s 1796
+ 1766 0
s 1798
= 1799 145
add0 1760
law 1801
refl 1797
law 1803
subst 1800 1796 1760 1802 1804
addS 1760 0
law 1806
subst 1768 1797 1794 1805 1807
refl 1765
law 1809
subst 1795 1765 1794 1808 1810
= 1367 145
spec 1780 1 1781
refl 1762
law 1814
subst 1812 25 1760 1813 1815
subst 1764 1794 1765 1811 1816
subst 1764 1765 1761 1793 1817
subst 1763 1762 1761 1818 1815
+ 1769 1
+ 1541 5
= 1821 1
+ 391 25
+ 391 110
= 1824 400
refl 1823
law 1826
subst 1825 25 1760 1813 1827
= 1542 1498
spec 1550 17 1551
spec 1829 1 1830
subst 1822 1823 1761 1828 1831
= 1366 13
= 1365 1
= 1 1557
= 1557 1
s 1600
= 1562 145
refl 1837
law 1839
subst 1838 1600 17 1602 1840
addS 17 0
law 1842
subst 1836 1837 134 1841 1843
refl 1776
law 1845
subst 1835 1776 134 1844 1846
subst 1834 1776 1769 1782 1847
refl 135
law 1849
subst 1833 134 1769 1848 1850
subst 1759 1820 1761 1832 1851
subst 1759 1761 1762 1819 1852
subst 1753 25 5 1758 1853
mp 136 1752 1854
intro 1855
mp 1751 206 1856
intro 1857
gen 1858
mp 82 206 1859
intro 1860
dne 1861
intro 1862
gen 1863
gen 1864
mp 142 1747 1865
intro 1866
* 198 87
+ 1868 1
= 1869 121
imp 1870 64
all 1871
imp 1872 64
* 237 102
+ 1874 1
= 1875 1868
imp 1876 64
all 1877
imp 1878 64
* 5 87
* 102 1
+ 1880 1881
+ 1868 1882
= 1883 121
spec 1877 1882 206
* 17 102
+ 1886 45
+ 1874 1887
* 1 87
= 1888 1889
= 1 198
+ 237 17
= 1 1892
refl 525
law 1894
subst 1893 525 102 206 1895
refl 102
law 1897
subst 1891 102 525 1896 1898
* 1892 5
+ 1886 1900
+ 1874 1901
* 1892 1
= 1902 1903
= 1 930
refl 88
law 1906
subst 1905 88 17 206 1907
subst 1479 17 88 1908 1485
= 1902 1
* 1 198
* 87 198
+ 1880 1912
+ 1911 1913
+ 45 1914
* 525 88
* 1892 930
= 1 1917
= 1917 1
+ 5 198
* 1920 1184
+ 17 237
+ 5 102
* 1922 1923
= 1924 1
+ 45 1880
+ 1911 1912
+ 1926 1927
* 5 17
+ 1929 1886
* 5 237
* 102 237
+ 1931 1932
+ 1930 1933
= 1934 1
+ 1880 1927
+ 45 1936
+ 1886 1933
+ 1929 1938
+ 1929 1
= 1939 1940
+ 1931 1
+ 1886 1942
+ 1886 1
+ 1931 1944
= 1943 1945
+ 1912 8
+ 1912 1
+ 5 1948
= 1947 1949
all 1950
spec 34 1880 206
spec 1951 1911 1952
spec 1946 1912 1953
refl 1937
law 1955
subst 1941 1936 1914 1954 1956
+ 1930 1
+ 1929 1944
= 1958 1959
* 17 87
+ 1961 5
+ 1962 1
+ 1961 8
= 1963 1964
all 1965
spec 23 45 206
spec 1966 1880 1967
spec 1960 1927 1968
subst 1935 1937 1915 1957 1969
* 5 1184
* 198 1184
+ 1971 1972
* 17 1923
* 237 1923
+ 1974 1975
= 1976 1
+ 1926 1972
+ 1930 1975
= 1979 1958
= 1975 1
* 198 1
+ 1982 1868
+ 596 1874
= 1984 1
+ 1911 1868
+ 1931 1874
= 1987 1942
* 237 1
* 1 237
= 1989 1990
spec 47 198 206
spec 1991 87 1992
refl 1986
law 1994
subst 1988 1868 1912 1993 1995
+ 1 1874
= 1984 1997
spec 1991 1 1992
refl 1983
law 2000
subst 1998 1982 1911 1999 2001
subst 1985 1986 1927 1996 2002
* 237 8
+ 596 1989
= 2004 2005
* 297 8
* 297 5
* 297 1
+ 2008 2009
= 2007 2010
all 2011
spec 55 198 206
spec 2012 1 2013
spec 2006 87 2014
subst 1981 1983 1927 2003 2015
refl 1978
law 2017
subst 1980 1972 1927 2016 2018
+ 1 1975
= 1976 2020
= 1974 1
+ 40 1880
+ 50 1886
+ 1 1886
= 2024 2025
* 1 17
= 51 2027
spec 47 5 206
spec 2028 1 2029
refl 2023
law 2031
subst 2026 40 45 2030 2032
* 87 8
* 87 1
+ 123 2035
= 2034 2036
all 2037
spec 55 5 206
spec 2038 1 2039
spec 53 87 2040
subst 2022 2023 1926 2033 2041
refl 1973
law 2043
subst 2021 1971 1926 2042 2044
subst 1977 1978 1928 2019 2045
* 1922 1
+ 51 1989
= 2047 2048
* 110 1
+ 2035 40
= 2050 2051
all 2052
spec 61 5 206
spec 2053 198 2054
spec 2049 1184 2055
subst 1925 1973 1928 2046 2056
subst 1925 1928 1915 1970 2057
* 1920 88
* 1922 930
= 2060 2047
refl 2059
law 2062
subst 2061 88 1184 1501 2063
* 1 930
= 1917 2065
+ 1 237
= 406 2067
spec 15 198 206
spec 2068 5 2069
refl 1916
law 2071
subst 2066 525 1920 2070 2072
subst 1919 2059 1921 2064 2073
subst 1919 1921 1915 2058 2074
subst 1918 1916 1915 2075 2072
+ 1911 1880
+ 45 2077
+ 1912 2078
+ 1931 1886
+ 1929 2080
+ 1932 2081
= 2082 1
+ 1912 2077
+ 45 2084
+ 1932 2080
+ 1929 2086
= 2087 1940
= 2086 1
+ 1912 1880
+ 1911 2090
+ 1932 1886
+ 1931 2092
= 2093 1942
+ 1932 1
+ 1 1932
= 2095 2096
spec 15 1912 206
spec 2097 1880 2098
refl 2091
law 2100
subst 2094 2090 1913 2099 2101
+ 1932 1942
+ 1931 2095
= 2103 2104
* 198 297
+ 2106 8
+ 2106 1
+ 5 2108
= 2107 2109
all 2110
spec 34 1912 206
spec 2111 1911 2112
spec 2105 1880 2113
subst 2089 2091 1914 2102 2114
refl 2085
law 2116
subst 2088 2084 1914 2115 2117
+ 1932 1940
+ 1929 2095
= 2119 2120
spec 2111 45 2112
spec 2121 2077 2122
subst 2083 2085 1915 2118 2123
* 525 1
+ 1880 2125
+ 1912 2126
+ 1932 1901
= 2128 2095
= 1901 1
+ 45 1911
+ 1880 2131
+ 1929 1931
+ 1886 2133
= 2134 1
+ 1880 1911
+ 45 2136
+ 1886 1931
+ 1929 2138
= 2139 1940
= 1944 2025
spec 15 1880 206
spec 2141 1911 2142
refl 2137
law 2144
subst 2140 2136 2077 2143 2145
+ 1886 1940
= 2147 1959
spec 1951 45 1952
spec 2148 1911 2149
subst 2135 2137 2078 2146 2150
= 1901 1944
= 1900 1
* 1920 1
* 1922 5
= 2155 1
+ 40 1982
+ 50 596
= 2158 1
+ 45 1982
+ 1929 596
= 2161 1940
refl 2160
law 2163
subst 2162 1982 1911 1999 2164
+ 1 596
= 2158 2166
refl 2157
law 2168
subst 2167 40 45 2030 2169
subst 2159 2160 2131 2165 2170
spec 2049 1 2055
subst 2156 2157 2131 2171 2172
= 1900 45
refl 2125
law 2175
subst 2174 525 1920 2070 2176
subst 2153 2154 2131 2173 2177
refl 2126
law 2179
subst 2152 2125 2131 2178 2180
subst 2130 2132 2078 2151 2181
refl 2127
law 2183
subst 2129 2126 2078 2182 2184
+ 1 1901
= 1902 2186
+ 1868 2126
refl 2188
law 2189
subst 2187 1868 1912 1993 2190
subst 1910 2127 2079 2185 2191
subst 1910 2079 1915 2124 2192
subst 1910 1915 1916 2076 2193
subst 1904 88 17 1909 2194
subst 1890 525 102 1899 2195
mp 1884 1885 2196
intro 2197
mp 1879 206 2198
intro 2199
gen 2200
mp 91 206 2201
intro 2202
dne 2203
mp 1873 206 2204
intro 2205
gen 2206
mp 106 206 2207
intro 2208
dne 2209
intro 2210
intro 2211
gen 2212
gen 2213
gen 2214
gen 2215
mp 133 1867 2216
intro 2217
+ 1332 1
= 2219 108
imp 2220 64
all 2221
imp 2222 64
+ 1351 1
= 2224 1332
imp 2225 64
all 2226
imp 2227 64
+ 1332 8
= 2229 108
spec 2226 8 206
+ 1351 18
= 2232 1184
+ 1892 1
= 2232 2234
= 2232 1
+ 87 198
+ 5 2237
+ 1 2238
+ 525 88
+ 1892 930
= 1 2241
= 2241 1
+ 1920 1184
+ 1922 1923
= 2245 1
+ 1 2237
+ 5 2247
+ 87 8
= 2249 1787
all 2250
spec 34 5 206
spec 2251 1 2252
spec 32 2237 2253
+ 198 1184
+ 5 2255
+ 237 1923
+ 17 2257
= 2258 25
= 2257 1
+ 1 1332
+ 5 1351
= 2262 8
spec 2068 87 2069
refl 2261
law 2265
subst 2263 1332 2237 2264 2266
+ 297 8
+ 5 589
= 2268 2269
all 2270
spec 34 198 206
spec 2271 1 2272
spec 408 87 2273
subst 2260 2261 2247 2267 2274
refl 2256
law 2276
subst 2259 2255 2247 2275 2277
+ 1922 1
+ 17 406
= 2279 2280
+ 110 1
= 2282 2249
all 2283
spec 23 5 206
spec 2284 198 2285
spec 2281 1184 2286
subst 2246 2256 2248 2278 2287
subst 2246 2248 2239 2254 2288
+ 1920 88
+ 1922 930
= 2291 2279
refl 2290
law 2293
subst 2292 88 1184 1501 2294
+ 1 930
= 2241 2296
refl 2240
law 2298
subst 2297 525 1920 2070 2299
subst 2243 2290 2244 2295 2300
subst 2243 2244 2239 2289 2301
subst 2242 2240 2239 2302 2299
+ 2237 13
+ 102 237
+ 5 17
+ 2305 2306
= 2307 1
+ 1 1920
+ 87 2309
+ 5 1922
+ 102 2311
= 2312 1
+ 87 1920
+ 1 2314
+ 102 1922
+ 5 2316
= 2317 8
+ 102 25
+ 17 103
= 2319 2320
spec 1161 5 1162
spec 2321 198 2322
refl 2315
law 2324
subst 2318 2314 2238 2323 2325
+ 102 8
+ 5 103
= 2327 2328
spec 1161 1 1162
spec 2329 1920 2330
subst 2313 2315 2239 2326 2331
+ 198 13
+ 87 2333
+ 237 2306
+ 102 2335
= 2336 103
= 2335 1
+ 1 525
+ 5 1892
= 2340 8
refl 2339
law 2342
subst 2341 525 1920 2070 2343
spec 408 5 2273
subst 2338 2339 2309 2344 2345
refl 2334
law 2347
subst 2337 2333 2309 2346 2348
+ 2305 1
+ 102 406
= 2350 2351
spec 1178 198 1179
spec 2352 13 2353
subst 2308 2334 2310 2349 2354
subst 2308 2310 2239 2332 2355
+ 2237 8
+ 2305 18
= 2358 2350
= 25 1760
spec 15 5 206
spec 2360 1 2361
refl 2357
law 2363
subst 2359 8 13 2362 2364
+ 1 18
= 2232 2366
refl 2229
law 2368
subst 2367 1332 2237 2264 2369
subst 2236 2357 2304 2365 2370
subst 2236 2304 2239 2356 2371
subst 2236 2239 2240 2303 2372
subst 2235 88 17 1909 2373
subst 2233 525 102 1899 2374
mp 2230 2231 2375
intro 2376
mp 2228 206 2377
intro 2378
gen 2379
mp 91 206 2380
intro 2381
dne 2382
mp 2223 206 2383
intro 2384
gen 2385
mp 106 206 2386
intro 2387
dne 2388
intro 2389
intro 2390
gen 2391
gen 2392
gen 2393
gen 2394
mp 120 2218 2395
intro 2396
= 103 17
imp 2398 64
all 2399
imp 2400 64
= 402 87
imp 2402 64
all 2403
imp 2404 64
= 2327 17
spec 2403 8 206
+ 198 18
= 2408 1
= 2408 13
= 1 102
+ 198 17
= 1 2412
refl 930
law 2414
subst 2413 930 87 206 2415
refl 87
law 2417
subst 2411 87 930 2416 2418
+ 1 1923
+ 930 1
+ 2412 5
= 1 2422
= 2422 1
+ 1923 1
+ 17 198
+ 2426 5
= 2427 1
+ 5 1131
spec 32 102 2253
+ 17 525
= 2431 25
spec 834 1 835
refl 2328
law 2434
subst 2432 103 1131 2433 2435
+ 2426 1
+ 17 402
= 2437 2438
spec 2284 102 2285
spec 2439 1 2440
subst 2428 2328 2429 2436 2441
subst 2428 2429 2420 2430 2442
= 2422 13
spec 834 5 835
refl 2421
law 2446
subst 2444 930 1923 2445 2447
subst 2424 2425 2420 2443 2448
subst 2423 2421 2420 2449 2447
+ 102 13
+ 198 2306
= 2452 1
+ 5 2412
= 2454 8
refl 2296
law 2456
subst 2455 930 1923 2445 2457
spec 409 1 410
spec 1160 5 2459
subst 2453 2296 2420 2458 2460
= 2408 402
refl 2327
law 2463
subst 2462 8 13 2362 2464
subst 2409 2451 2420 2461 2465
subst 2409 2420 2421 2450 2466
subst 2410 930 87 2419 2467
subst 2409 88 17 1909 2468
mp 2406 2407 2469
intro 2470
mp 2405 206 2471
intro 2472
gen 2473
mp 91 206 2474
intro 2475
dne 2476
mp 2401 206 2477
intro 2478
gen 2479
mp 91 206 2480
intro 2481
dne 2482
intro 2483
intro 2484
gen 2485
gen 2486
gen 2487
mp 101 2397 2488
intro 2489
= 1521 1
spec 81 0 206
= 1600 1
add0 5
law 2494
subst 2493 5 1 206 2495
mp 2491 2492 2496
intro 2497
intro 2498
gen 2499
gen 2500
mp 86 2490 2501
intro 2502
= 1513 145
spec 75 391 206
= 1 6
subst 2506 145 400 1535 1739
subst 1518 400 145 2507 1515
mp 2504 2505 2508
intro 2509
gen 2510
mp 78 2503 2511
intro 2512
spec 70 1 206
spec 3 1 206
mp 3 2514 2515
intro 2516
gen 2517
mp 73 2513 2518
intro 2519
= 1519 1
spec 65 0 206
mp 2521 2522 1525
intro 2523
gen 2524
mp 68 2520 2525
intro 2526
* 1028 5
= 2528 1
* 1 18
* 5 1028
= 2531 1
+ 2027 45
+ 1880 1929
= 2534 1
+ 51 45
+ 123 1929
+ 123 1
= 2537 2538
spec 47 1 206
spec 46 5 2540
refl 2536
law 2542
subst 2539 45 40 2541 2543
+ 1 1929
= 2534 2545
spec 46 17 2540
refl 2533
law 2548
subst 2546 2027 51 2547 2549
subst 2535 2536 58 2544 2550
* 5 88
+ 1880 40
= 2552 2553
spec 55 1 206
spec 54 17 2555
spec 2554 5 2556
subst 2532 2533 58 2551 2557
* 1028 1
* 1 1028
= 2559 2560
spec 47 18 206
spec 2561 1 2562
subst 2529 2530 58 2558 2563
gen 2564
gen 2565
gen 2566
mp 62 2527 2567
intro 2568
+ 5 145
* 17 2570
* 17 145
+ 50 2572
= 2571 2573
imp 53 2574
all 2575
* 5 1519
* 5 0
+ 40 2578
= 2577 2579
ind 53
* 17 1521
= 2582 1
= 50 1
+ 40 0
+ 50 0
+ 50 1
= 2586 2587
* 17 0
= 1 2589
mul0 5
law 2591
refl 2578
law 2593
subst 2590 2578 0 2592 2594
refl 2585
law 2596
subst 2588 0 2578 2595 2597
= 1 2586
add0 40
law 2600
subst 2599 2585 40 2601 2597
subst 2584 2585 2579 2598 2602
= 2582 51
refl 2577
law 2605
subst 2604 1519 1 1525 2606
subst 2583 40 2579 2603 2607
mp 2580 2581 2608
+ 17 6
* 87 2610
= 2611 1
* 17 9
s 18
* 87 2614
= 2615 1
+ 49 17
* 87 18
+ 2618 87
= 2619 1
+ 52 17
* 87 17
+ 2622 123
+ 2623 87
= 2624 1
+ 51 17
+ 50 2626
+ 123 87
+ 2622 2628
+ 2622 1
= 2629 2630
* 87 6
= 1 2632
mulS 17 1
law 2634
refl 2572
law 2636
subst 2633 2572 2626 2635 2637
refl 2627
law 2639
subst 2631 2626 2572 2638 2640
+ 2623 1
+ 2622 2538
= 2642 2643
* 102 87
+ 2645 5
+ 2646 1
+ 2645 8
= 2647 2648
all 2649
spec 23 50 206
spec 2650 51 2651
spec 2644 17 2652
subst 2625 2627 2573 2641 2653
= 2619 1184
refl 2617
law 2656
subst 2655 49 52 206 2657
subst 2620 2621 2573 2654 2658
mulS 17 8
law 2660
subst 2616 2617 2573 2659 2661
= 2611 2035
addS 5 1
law 2664
refl 2571
law 2666
subst 2663 2570 9 2665 2667
subst 2612 2613 2573 2662 2668
intro 2669
gen 2670
mp 2576 2609 2671
gen 2672
gen 2673
mp 56 2569 2674
intro 2675
* 5 145
* 145 5
= 2677 2678
imp 46 2679
all 2680
* 1 0
= 2682 36
ind 46
= 2578 1
* 0 5
= 1 2686
spec 37 1 206
refl 36
law 2689
subst 2687 36 0 2688 2690
mul0 1
law 2692
subst 2685 0 36 2691 2693
mp 2683 2684 2694
* 17 6
= 2696 1
+ 40 5
+ 50 17
= 2699 1
+ 45 5
* 6 17
= 1 2702
spec 43 1 206
spec 42 5 2704
refl 2678
law 2706
subst 2703 2678 2701 2705 2707
= 2699 1760
refl 2698
law 2710
subst 2709 40 45 206 2711
subst 2700 2701 2678 2708 2712
mulS 5 1
law 2714
subst 2697 2698 2678 2713 2715
intro 2716
gen 2717
mp 2681 2695 2718
gen 2719
mp 48 2676 2720
intro 2721
* 6 145
+ 2677 145
= 2723 2724
imp 42 2725
all 2726
* 145 0
+ 2682 0
= 2728 2729
ind 42
* 6 0
= 2732 1
= 0 1
+ 2578 0
= 1 2735
add0 2682
law 2737
refl 2729
law 2739
subst 2736 2729 2682 2738 2740
= 1 2578
refl 2682
law 2743
subst 2742 2682 0 2693 2744
subst 2734 2682 2729 2741 2745
mul0 145
law 2747
subst 2733 0 2729 2746 2748
mp 2730 2731 2749
* 134 6
= 2751 1
+ 39 6
* 134 5
+ 2754 134
= 2755 1
+ 41 6
+ 50 5
+ 2758 134
= 2759 1
+ 41 5
s 2761
+ 2758 17
s 2763
= 2764 1
+ 2698 1
s 2766
+ 2699 5
s 2768
= 2769 1
+ 2698 145
+ 2699 6
+ 1 6
= 2772 2773
= 1 2696
refl 2677
law 2776
subst 2775 2677 2698 2715 2777
refl 2771
law 2779
subst 2774 2698 2677 2778 2780
= 1 2772
addS 2698 1
law 2783
subst 2782 2771 2767 2784 2780
subst 2770 2771 2724 2781 2785
= 2764 145
+ 2758 1
+ 2587 5
= 2788 2789
+ 2622 5
+ 2791 1
+ 2630 5
= 2792 2793
all 2794
spec 29 40 206
spec 2795 1 2796
spec 2790 5 2797
refl 2762
law 2799
subst 2787 2761 2766 2798 2800
subst 2765 2767 2724 2786 2801
addS 41 5
law 2803
subst 2760 2762 2724 2802 2804
+ 1 134
= 2755 2806
refl 2753
law 2808
subst 2807 39 41 206 2809
subst 2756 2757 2724 2805 2810
mulS 6 1
law 2812
subst 2752 2753 2724 2811 2813
intro 2814
gen 2815
mp 2727 2750 2816
gen 2817
mp 44 2722 2818
intro 2819
* 0 145
= 2821 0
imp 37 2822
all 2823
* 0 0
= 2825 0
ind 37
mul0 0
law 2828
mp 2826 2827 2829
* 0 6
= 2831 1
+ 36 0
+ 2686 0
= 2834 1
add0 36
law 2836
subst 2835 36 0 206 2837
mulS 0 1
law 2839
subst 2832 2833 0 2838 2840
intro 2841
gen 2842
mp 2824 2830 2843
mp 38 2820 2844
intro 2845
+ 87 18
= 2847 1
+ 1028 5
= 2849 1
+ 2306 1
+ 1127 1
+ 17 88
= 2852 2853
spec 2284 17 2285
spec 2854 1 2855
= 2849 13
spec 1780 5 1781
refl 19
law 2859
subst 2857 18 2306 2858 2860
subst 2850 2851 31 2856 2861
= 1 2849
+ 1028 1
+ 87 25
= 2864 2865
= 2421 2327
all 2867
spec 23 17 206
spec 2868 5 2869
spec 2866 1 2870
subst 2863 19 20 2871 2860
subst 2848 19 31 2862 2872
gen 2873
gen 2874
gen 2875
mp 35 2846 2876
intro 2877
+ 17 13
+ 110 17
= 1 2880
spec 2868 1 2869
spec 2283 5 2882
refl 26
law 2884
subst 2881 26 2879 2883 2885
= 2847 88
refl 20
law 2888
subst 2887 8 13 2362 2889
subst 2848 2879 26 2886 2890
subst 2850 20 26 2891 2871
gen 2892
gen 2893
gen 2894
mp 30 2878 2895
intro 2896
+ 18 145
+ 17 2570
= 2898 2899
imp 21 2900
all 2901
+ 8 0
+ 5 1519
= 2903 2904
ind 21
+ 18 0
= 2907 1
= 18 25
= 1 1521
refl 1519
law 2911
subst 2910 1519 1 1525 2912
refl 8
law 2914
subst 2909 1 1519 2913 2915
add0 8
law 2917
subst 2908 8 2904 2916 2918
mp 2905 2906 2919
+ 1028 6
= 2921 1
s 19
s 2849
= 2924 1
s 20
s 2847
= 2927 1
+ 17 9
+ 87 2614
= 2930 88
= 1 2610
refl 2570
law 2933
subst 2932 2570 9 2665 2934
refl 2929
law 2936
subst 2931 9 2570 2935 2937
= 1 2930
addS 17 8
law 2940
subst 2939 2929 2926 2941 2937
subst 2928 2929 2899 2938 2942
= 2924 145
refl 2923
law 2945
subst 2944 19 20 206 2946
subst 2925 2926 2899 2943 2947
addS 18 1
law 2949
subst 2922 2923 2899 2948 2950
intro 2951
gen 2952
mp 2902 2920 2953
gen 2954
gen 2955
mp 24 2897 2956
intro 2957
+ 145 5
= 2570 2959
imp 14 2960
all 2961
= 1519 2
ind 14
+ 0 5
= 1 2965
refl 2
law 2967
subst 2966 2 1 2515 2968
subst 2491 1 2 2969 1525
mp 2963 2964 2970
= 2610 1
= 2614 1
s 13
+ 6 17
= 1 2975
spec 11 1 206
spec 10 5 2977
refl 2959
law 2979
subst 2976 2959 2974 2978 2980
= 2614 145
refl 9
law 2983
subst 2982 8 13 206 2984
subst 2973 2974 2959 2981 2985
subst 2972 9 2959 2986 2665
intro 2987
gen 2988
mp 2962 2971 2989
gen 2990
mp 16 2958 2991
intro 2992
+ 6 145
s 2570
= 2994 2995
imp 10 2996
all 2997
+ 145 0
= 2999 1520
ind 10
+ 6 0
= 3002 1
subst 1714 1 1519 2913 1739
add0 145
law 3005
subst 3003 145 1520 3004 3006
mp 3000 3001 3007
+ 134 6
= 3009 1
s 7
+ 134 5
s 3012
= 3013 1
s 9
s 2614
= 3016 145
refl 3015
law 3018
subst 3017 9 2570 2935 3019
= 3013 145
refl 3011
law 3022
subst 3021 7 9 206 3023
subst 3014 3015 2995 3020 3024
addS 6 1
law 3026
subst 3010 3011 2995 3025 3027
intro 3028
gen 3029
mp 2998 3008 3030
gen 3031
mp 12 2993 3032
intro 3033
+ 0 145
= 3035 145
imp 3 3036
all 3037
+ 0 0
= 3039 0
ind 3
add0 0
law 3042
mp 3040 3041 3043
+ 0 6
= 3045 1
s 2
s 2965
= 3048 145
refl 3047
law 3050
subst 3049 2 1 206 3051
addS 0 1
law 3053
subst 3046 3047 145 3052 3054
intro 3055
gen 3056
mp 3038 3044 3057
mp 4 3034 3058"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 20
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 5
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 20 result0
    (link Peanis.Theory.pa target part0.rest 5 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ n0) + n5) = n1) → False)) → False) → ((((((∀ n5 : Nat, ((((Nat.succ n0) + n5) = n2) → False)) → False) → (n3 = ((n2 * n2) + n0))) → ((((∀ n5 : Nat, (((n2 + n5) = n0) → False)) → False) → (n3 = (((n0 * n0) + n0) + n2))) → False)) → False) → ((((((∀ n5 : Nat, ((((Nat.succ n1) + n5) = n2) → False)) → False) → (n4 = ((n2 * n2) + n1))) → ((((∀ n5 : Nat, (((n2 + n5) = n1) → False)) → False) → (n4 = (((n1 * n1) + n1) + n2))) → False)) → False) → ((∀ n5 : Nat, ((((Nat.succ n3) + n5) = n4) → False)) → False))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n0) + n5) = n1)) → ((((∃ n5 : Nat, (((Nat.succ n0) + n5) = n2)) → (n3 = ((n2 * n2) + n0))) ∧ ((∃ n5 : Nat, ((n2 + n5) = n0)) → (n3 = (((n0 * n0) + n0) + n2)))) → ((((∃ n5 : Nat, (((Nat.succ n1) + n5) = n2)) → (n4 = ((n2 * n2) + n1))) ∧ ((∃ n5 : Nat, ((n2 + n5) = n1)) → (n4 = (((n1 * n1) + n1) + n2)))) → (∃ n5 : Nat, (((Nat.succ n3) + n5) = n4)))))))))) :=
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
