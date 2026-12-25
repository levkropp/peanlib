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
v n2
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n1
* 10 10
+ 11 4
= 2 12
imp 9 13
+ 4 2
= 15 0
imp 16 6
all 17
imp 18 6
* 4 4
+ 20 4
+ 21 10
= 2 22
imp 19 23
imp 24 6
imp 14 25
imp 26 6
+ 0 2
= 28 10
imp 29 6
all 30
imp 31 6
= 15 10
imp 33 6
all 34
imp 35 6
+ 0 4
+ 37 2
= 38 10
imp 39 6
all 40
imp 41 6
imp 42 6
imp 36 43
imp 44 6
imp 45 6
imp 32 46
imp 47 6
imp 27 48
all 49
all 50
all 51"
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
* 6 1
* 5 1
+ 44 1
= 43 45
all 46
all 47
* 1 5
= 44 49
all 50
all 51
* 17 8
* 17 5
* 17 1
+ 54 55
= 53 56
all 57
all 58
all 59
* 18 1
+ 55 44
= 61 62
all 63
all 64
all 65
= 8 5
bot
imp 67 68
all 69
imp 70 68
all 71
= 2 5
imp 73 68
all 74
imp 75 68
all 76
= 5 1
= 25 5
imp 79 68
all 80
imp 81 68
imp 78 82
all 83
all 84
v n3
+ 86 1
= 87 17
imp 88 68
all 89
imp 90 68
= 87 5
imp 92 68
all 93
imp 94 68
imp 82 95
imp 91 96
all 97
all 98
all 99
v n4
+ 101 1
= 102 86
imp 103 68
all 104
imp 105 68
+ 101 17
+ 107 1
+ 86 5
= 108 109
imp 110 68
all 111
imp 112 68
imp 82 113
imp 106 114
all 115
all 116
all 117
all 118
* 101 17
+ 120 1
* 86 5
= 121 122
imp 123 68
all 124
imp 125 68
imp 82 126
imp 106 127
all 128
all 129
all 130
all 131
s 17
+ 133 1
= 134 6
imp 135 68
all 136
imp 137 68
imp 82 138
all 139
all 140
= 1 0
imp 142 68
s 1
= 5 144
imp 145 68
all 146
imp 147 68
imp 143 148
all 149
imp 82 68
= 8 17
imp 152 68
all 153
imp 154 68
imp 151 155
all 156
all 157
imp 78 68
= 134 5
imp 160 68
all 161
imp 162 68
imp 159 163
imp 82 164
all 165
all 166
= 7 17
imp 168 68
all 169
imp 170 68
imp 151 171
all 172
all 173
imp 163 68
imp 175 155
all 176
all 177
s 86
+ 179 1
= 180 17
imp 181 68
all 182
imp 183 68
* 5 5
+ 185 17
= 1 186
imp 184 187
= 25 86
imp 189 68
all 190
imp 191 68
* 17 17
+ 193 17
+ 194 5
= 1 195
imp 192 196
imp 197 68
imp 188 198
imp 199 68
imp 200 95
all 201
all 202
all 203
= 8 185
imp 205 68
all 206
imp 207 68
all 208
imp 200 82
all 210
all 211
all 212
+ 86 17
+ 214 1
= 215 5
imp 216 68
all 217
imp 218 68
imp 200 219
all 220
all 221
all 222
imp 219 68
imp 82 224
imp 225 68
hyp
s 101
+ 228 1
= 229 86
imp 230 68
all 231
imp 232 68
+ 193 86
= 1 234
imp 233 235
= 87 101
imp 237 68
all 238
imp 239 68
* 86 86
+ 241 86
+ 242 17
= 1 243
imp 240 244
imp 245 68
imp 236 246
imp 247 68
= 102 5
imp 249 68
all 250
imp 251 68
imp 248 252
v n5
s 254
+ 255 1
= 256 17
imp 257 68
all 258
imp 259 68
+ 185 101
= 1 261
imp 260 262
= 25 254
imp 264 68
all 265
imp 266 68
* 101 101
+ 268 101
+ 269 5
= 1 270
imp 267 271
imp 272 68
imp 263 273
imp 274 68
+ 254 1
= 276 5
imp 277 68
all 278
imp 279 68
imp 275 280
all 281
spec 203 17 227
spec 282 5 283
spec 253 1 284
mp 200 285 227
mp 95 227 286
imp 248 95
imp 275 82
all 289
spec 212 17 227
spec 290 5 291
spec 288 1 292
mp 200 293 227
mp 82 227 294
+ 101 86
+ 296 1
= 297 5
imp 298 68
all 299
imp 300 68
imp 248 301
+ 254 17
+ 303 1
= 304 5
imp 305 68
all 306
imp 307 68
imp 275 308
all 309
spec 222 17 227
spec 310 5 311
spec 302 1 312
mp 200 313 227
mp 219 295 314
intro 315
mp 226 287 316
intro 317
intro 318
gen 319
gen 320
gen 321
intro 322
imp 184 68
= 1 5
mp 197 227 227
intro 326
intro 327
mp 199 227 328
intro 329
dne 330
mp 192 331 227
refl 1
law 333
subst 325 1 195 332 334
= 215 243
imp 336 68
all 337
imp 338 68
= 215 214
imp 340 68
all 341
imp 342 68
= 297 296
imp 344 68
all 345
imp 346 68
imp 301 301
imp 347 348
+ 254 101
+ 350 1
= 351 17
imp 352 68
all 353
imp 354 68
= 351 5
imp 356 68
all 357
imp 358 68
imp 82 359
imp 355 360
all 361
spec 99 18 227
spec 362 18 363
spec 349 195 364
= 18 18
= 214 1
imp 367 301
spec 84 18 227
spec 368 18 369
refl 18
law 371
mp 366 370 372
mp 343 365 373
+ 241 214
+ 375 1
= 376 243
imp 377 68
all 378
imp 379 68
= 215 375
imp 381 68
all 382
imp 383 68
+ 268 296
= 297 385
imp 386 68
all 387
imp 388 68
+ 385 1
= 390 5
imp 391 68
all 392
imp 393 68
imp 394 301
imp 389 395
+ 193 18
spec 362 397 363
spec 396 195 398
+ 18 193
= 400 397
spec 382 193 227
+ 214 241
= 403 1
+ 17 193
+ 5 405
= 1 375
= 375 1
+ 5 17
+ 193 409
+ 17 86
+ 241 411
= 412 1
+ 5 194
+ 17 242
= 415 25
+ 241 1
+ 1 241
= 417 418
spec 15 193 227
spec 419 17 420
refl 414
law 422
subst 416 194 405 421 423
+ 241 25
+ 17 417
= 425 426
+ 268 8
+ 268 1
+ 5 429
= 428 430
all 431
spec 34 193 227
spec 432 5 433
spec 427 17 434
subst 413 414 406 424 435
= 375 417
+ 1 86
= 87 438
spec 15 17 227
spec 439 5 440
refl 397
law 442
subst 437 18 409 441 443
subst 408 410 406 436 444
subst 407 397 406 445 443
+ 409 193
+ 411 1
+ 17 87
= 448 449
+ 109 1
+ 86 8
= 451 452
all 453
spec 23 5 227
spec 454 17 455
spec 450 193 456
= 403 418
refl 400
law 459
subst 458 18 409 441 460
subst 404 447 406 457 461
subst 404 406 397 446 462
mp 401 402 463
intro 464
mp 384 399 465
= 397 195
imp 408 394
spec 84 397 227
spec 468 195 469
= 243 1
+ 405 5
+ 86 241
+ 473 17
= 474 1
+ 5 193
+ 17 476
+ 86 25
= 478 449
+ 101 8
+ 5 102
= 480 481
all 482
spec 34 17 227
spec 483 5 484
spec 479 193 485
+ 193 5
+ 17 487
+ 241 17
+ 86 489
= 490 87
spec 419 5 420
refl 488
law 493
subst 491 487 476 492 494
+ 473 1
+ 86 417
= 496 497
+ 101 5
+ 499 1
= 500 480
all 501
spec 23 17 227
spec 502 193 503
spec 498 5 504
subst 475 488 477 495 505
subst 475 477 406 486 506
+ 1 17
= 243 508
refl 195
law 510
subst 509 194 405 421 511
subst 471 472 406 507 512
subst 244 195 406 513 511
subst 408 406 195 514 445
mp 467 470 515
mp 380 466 516
mp 339 374 517
subst 301 195 1 335 518
intro 519
= 229 5
imp 521 68
all 522
imp 523 68
imp 524 68
= 8 101
imp 526 68
all 527
imp 528 68
imp 525 529
spec 177 17 227
spec 530 5 531
mp 324 532 227
mp 192 520 533
mp 219 227 534
intro 535
mp 188 227 227
intro 537
intro 538
mp 199 227 539
intro 540
dne 541
mp 184 542 227
subst 325 1 186 543 334
= 448 234
imp 545 68
all 546
imp 547 68
= 215 411
imp 549 68
all 550
imp 551 68
+ 86 101
= 297 553
imp 554 68
all 555
imp 556 68
+ 553 1
= 558 5
imp 559 68
all 560
imp 561 68
imp 562 301
imp 557 563
spec 362 409 363
spec 564 186 565
= 18 409
spec 368 409 369
mp 567 568 441
mp 552 566 569
+ 234 1
= 571 234
imp 572 68
all 573
imp 574 68
+ 241 101
= 558 576
imp 577 68
all 578
imp 579 68
+ 576 1
= 581 5
imp 582 68
all 583
imp 584 68
imp 585 562
imp 580 586
+ 101 254
+ 588 1
= 589 17
imp 590 68
all 591
imp 592 68
= 589 5
imp 594 68
all 595
imp 596 68
imp 82 597
imp 593 598
all 599
spec 99 409 227
spec 600 186 601
spec 587 186 602
= 87 86
imp 604 68
all 605
imp 606 68
= 25 193
imp 608 68
all 609
imp 610 68
= 87 241
imp 612 68
all 613
imp 614 68
+ 241 5
= 558 616
imp 617 68
all 618
imp 619 68
imp 252 620
imp 615 621
= 102 268
imp 623 68
all 624
imp 625 68
+ 268 5
= 108 627
imp 628 68
all 629
imp 630 68
imp 82 631
imp 626 632
all 633
= 276 86
imp 635 68
all 636
imp 637 68
= 304 109
imp 639 68
all 640
imp 641 68
imp 82 642
imp 638 643
all 644
all 645
spec 118 5 227
spec 646 185 647
spec 634 17 648
spec 622 17 649
spec 208 5 227
mp 611 650 651
spec 71 17 227
mp 607 652 653
mp 548 603 654
= 186 186
= 234 1
imp 657 585
spec 84 186 227
spec 658 186 659
refl 186
law 661
mp 656 660 662
mp 575 655 663
mp 548 570 664
subst 301 186 1 544 665
mp 219 227 666
intro 667
mp 324 536 668
intro 669
dne 670
intro 671
gen 672
gen 673
gen 674
mp 223 323 675
intro 676
= 414 195
= 25 243
imp 679 68
spec 680 194 227
= 415 1
subst 682 406 195 514 424
mp 678 681 683
intro 684
subst 95 195 1 335 685
intro 686
mp 192 687 533
mp 82 227 688
intro 689
+ 193 1
= 691 234
imp 692 68
all 693
imp 694 68
= 417 5
imp 696 68
all 697
imp 698 68
imp 699 95
imp 615 700
= 102 17
imp 702 68
all 703
imp 704 68
imp 82 252
imp 705 706
all 707
spec 99 5 227
spec 708 185 709
spec 701 186 710
mp 611 711 651
spec 693 17 227
mp 656 713 662
intro 714
mp 695 712 715
subst 95 186 1 544 716
mp 82 227 717
intro 718
mp 324 690 719
intro 720
dne 721
intro 722
gen 723
gen 724
gen 725
mp 213 677 726
intro 727
* 5 39
+ 729 1
= 730 185
imp 731 68
all 732
imp 733 68
= 8 729
imp 735 68
all 736
imp 737 68
* 17 39
= 25 739
imp 740 68
all 741
imp 742 68
+ 739 1
= 744 5
imp 745 68
all 746
imp 747 68
imp 748 82
imp 743 749
* 1 1
spec 99 1 227
spec 98 40 752
spec 750 751 753
= 1 40
spec 84 1 227
spec 83 40 756
= 1 729
spec 41 1 227
refl 40
law 760
subst 758 40 1 759 761
mp 755 757 762
mp 738 754 763
+ 185 1
= 765 185
imp 766 68
all 767
imp 768 68
= 744 193
imp 770 68
all 771
imp 772 68
= 691 5
imp 774 68
all 775
imp 776 68
imp 777 748
imp 773 778
* 86 39
+ 780 1
= 781 17
imp 782 68
all 783
imp 784 68
= 781 5
imp 786 68
all 787
imp 788 68
imp 82 789
imp 785 790
all 791
spec 99 40 227
spec 792 751 793
spec 779 751 794
+ 39 1
= 796 5
imp 797 68
all 798
imp 799 68
= 25 17
imp 801 68
all 802
imp 803 68
= 744 54
imp 805 68
all 806
imp 807 68
imp 800 808
imp 804 809
* 86 17
+ 811 1
= 812 122
imp 813 68
all 814
imp 815 68
imp 82 816
imp 607 817
all 818
spec 131 1 227
spec 130 1 820
spec 819 39 821
spec 810 1 822
spec 71 1 227
mp 71 823 824
= 0 1
imp 826 68
imp 827 800
imp 76 828
spec 166 0 227
spec 829 1 830
spec 76 1 227
mp 76 831 832
refl 0
law 834
subst 142 0 1 227 835
mp 142 227 836
intro 837
mp 827 833 838
mp 800 825 839
mp 734 795 840
= 751 751
= 185 1
imp 843 777
spec 84 751 227
spec 844 751 845
refl 751
law 847
mp 842 846 848
mp 769 841 849
mp 734 764 850
mp 208 227 851
intro 852
= 1 751
spec 83 751 756
subst 325 1 0 227 334
* 0 0
= 1 857
mul0 0
law 859
refl 857
law 861
subst 858 857 0 860 862
subst 854 0 1 856 863
mp 854 855 864
mp 208 227 865
intro 866
mp 143 853 867
intro 868
dne 869
gen 870
mp 209 728 871
intro 872
+ 242 1
= 874 243
imp 875 68
all 876
imp 877 68
= 87 242
imp 879 68
all 880
imp 881 68
= 102 269
imp 883 68
all 884
imp 885 68
+ 269 1
= 887 5
imp 888 68
all 889
imp 890 68
imp 891 252
imp 886 892
= 276 17
imp 894 68
all 895
imp 896 68
imp 82 280
imp 897 898
all 899
spec 99 17 227
spec 900 194 901
spec 893 195 902
= 405 194
spec 880 193 227
= 1 242
refl 194
law 907
subst 906 194 405 421 908
mp 904 905 909
intro 910
mp 882 903 911
= 195 195
spec 876 5 227
mp 913 914 511
intro 915
mp 878 912 916
subst 252 195 1 335 917
intro 918
mp 192 919 533
mp 95 227 920
intro 921
+ 17 185
= 923 186
= 87 234
imp 925 68
spec 926 185 227
spec 439 185 440
mp 924 927 928
intro 929
subst 252 186 1 544 930
mp 95 227 931
intro 932
mp 324 922 933
intro 934
dne 935
intro 936
gen 937
gen 938
gen 939
mp 204 873 940
intro 941
imp 155 68
spec 173 1 227
spec 172 5 944
mp 943 945 227
mp 163 227 946
intro 947
dne 948
intro 949
gen 950
gen 951
mp 178 942 952
intro 953
imp 325 68
spec 166 1 227
spec 165 5 956
imp 95 68
= 8 86
imp 959 68
all 960
imp 961 68
imp 958 962
spec 157 5 227
spec 963 1 964
mp 151 965 227
mp 155 957 966
= 17 1
imp 968 95
spec 84 5 227
spec 969 1 970
subst 325 1 5 227 334
mp 78 971 972
mp 82 227 973
intro 974
mp 955 967 975
intro 976
gen 977
gen 978
mp 174 954 979
intro 980
spec 149 1 227
mp 143 982 227
spec 231 1 227
+ 228 5
= 985 1
= 1 86
= 1 107
refl 109
law 989
subst 988 109 17 227 990
refl 17
law 992
subst 987 17 109 991 993
= 985 102
= 1 17
refl 5
law 997
subst 996 5 144 227 998
+ 39 438
+ 86 144
+ 101 6
= 1 1002
= 1002 1
+ 86 796
+ 39 5
+ 101 1006
= 1007 1
+ 39 87
+ 39 499
= 1010 796
+ 1 101
= 102 1012
spec 15 86 227
spec 1013 1 1014
refl 1009
law 1016
subst 1011 87 438 1015 1017
+ 101 796
+ 39 102
= 1019 1020
+ 254 8
+ 5 276
= 1022 1023
all 1024
spec 34 86 227
spec 1025 39 1026
spec 1021 1 1027
subst 1008 1009 1000 1018 1028
= 1002 102
= 6 1
+ 1 39
spec 15 1 227
spec 14 39 1033
+ 5 39
= 1 1035
= 1035 1
+ 1 0
s 1038
+ 5 0
s 1040
= 1041 144
add0 1
law 1043
refl 1039
law 1045
subst 1042 1038 1 1044 1046
addS 1 0
law 1048
subst 1037 1039 144 1047 1049
refl 1032
law 1051
subst 1036 1032 144 1050 1052
subst 1031 1032 796 1034 1053
refl 1001
law 1055
subst 1030 144 796 1054 1056
subst 1004 1005 1000 1029 1057
subst 1003 1001 1000 1058 1056
+ 39 86
+ 1060 1
+ 39 101
+ 1062 5
= 1063 1
+ 1062 1
= 1065 1020
+ 1006 1
+ 39 8
= 1067 1068
all 1069
spec 23 39 227
spec 1070 86 1071
spec 1066 1 1072
subst 1064 1009 1000 1018 1073
= 985 13
= 228 1
+ 86 39
spec 1013 39 1014
+ 101 39
= 1 1079
= 1079 1
+ 86 0
s 1082
+ 101 0
s 1084
= 1085 144
add0 86
law 1087
refl 1083
law 1089
subst 1086 1082 86 1088 1090
addS 86 0
law 1092
subst 1081 1083 179 1091 1093
refl 1077
law 1095
subst 1080 1077 179 1094 1096
subst 1076 1077 1060 1078 1097
refl 180
law 1099
subst 1075 179 1060 1098 1100
subst 986 1061 1000 1074 1101
subst 986 1000 1001 1059 1102
subst 995 144 5 999 1103
subst 986 109 17 994 1104
mp 181 984 1105
intro 1106
mp 233 227 1107
intro 1108
gen 1109
mp 147 983 1110
intro 1111
dne 1112
mp 184 227 1113
intro 1114
= 17 5
= 86 1
= 86 87
= 1 1082
+ 17 0
add0 17
law 1121
refl 1120
law 1123
subst 1119 1120 17 1122 1124
subst 1118 0 1 856 1125
subst 1117 25 5 227 1126
mp 1116 227 1127
intro 1128
dne 1129
mp 184 227 1130
intro 1131
mp 143 1115 1132
intro 1133
dne 1134
mp 184 227 1135
intro 1136
gen 1137
mp 81 227 1138
intro 1139
dne 1140
intro 1141
intro 1142
gen 1143
gen 1144
mp 167 981 1145
intro 1146
= 8 133
imp 1148 68
all 1149
imp 1150 68
imp 175 1151
all 1152
imp 157 1153
all 1154
imp 76 68
= 8 0
imp 1157 68
all 1158
imp 1159 68
imp 1156 1160
all 1161
ind 157
mp 76 227 832
intro 1164
dne 1165
intro 1166
gen 1167
mp 1162 1163 1168
= 25 179
imp 1170 68
all 1171
imp 1172 68
= 8 228
imp 1174 68
all 1175
imp 1176 68
spec 140 1 227
spec 139 17 1178
imp 252 68
imp 1180 529
spec 1181 1 227
= 229 6
imp 1183 68
all 1184
imp 1185 68
imp 252 1186
spec 140 17 227
spec 1187 1 1188
mp 95 1189 227
subst 524 144 5 999 1190
mp 184 227 1191
intro 1192
mp 958 1182 1193
mp 962 1179 1194
subst 1177 144 5 999 1195
mp 1173 227 1196
intro 1197
gen 1198
mp 147 983 1199
intro 1200
dne 1201
mp 1151 227 1202
intro 1203
= 8 179
imp 1205 68
all 1206
imp 1207 68
spec 76 6 227
subst 1208 0 1 856 1209
mp 1151 227 1210
intro 1211
mp 143 1204 1212
intro 1213
dne 1214
intro 1215
gen 1216
intro 1217
gen 1218
mp 1155 1169 1219
mp 158 1147 1220
intro 1221
= 144 0
imp 1223 68
= 6 144
imp 1225 68
all 1226
imp 1227 68
imp 1224 1228
imp 149 1229
all 1230
= 0 0
imp 1232 68
= 0 144
imp 1234 68
all 1235
imp 1236 68
imp 1233 1237
ind 149
mp 1232 227 835
intro 1240
dne 1241
intro 1242
mp 1238 1239 1243
= 144 144
spec 1226 1 227
refl 144
law 1247
mp 1245 1246 1248
intro 1249
intro 1250
intro 1251
gen 1252
mp 1231 1244 1253
mp 150 1222 1254
intro 1255
= 180 133
imp 1257 68
all 1258
imp 1259 68
spec 1258 1 227
+ 179 5
= 1262 144
= 1 109
refl 25
law 1265
subst 1264 25 5 227 1266
subst 996 5 25 1267 998
= 1262 1
+ 39 508
s 25
s 109
= 1 1272
= 1272 1
+ 508 39
+ 5 86
+ 1276 39
= 1277 1
+ 39 17
+ 1 1279
+ 5 796
= 1281 1068
spec 34 1 227
spec 33 39 1283
spec 1282 17 1284
+ 17 39
+ 1 1286
+ 5 1077
= 1288 8
spec 439 39 440
refl 1287
law 1291
subst 1289 1286 1279 1290 1292
+ 1276 1
+ 5 87
= 1294 1295
spec 23 1 227
spec 22 17 1297
spec 1296 39 1298
subst 1278 1287 1280 1293 1299
subst 1278 1280 1270 1285 1300
s 508
= 1 1277
+ 508 0
s 1304
+ 1276 0
s 1306
= 1307 144
add0 508
law 1309
refl 1305
law 1311
subst 1308 1304 508 1310 1312
addS 508 0
law 1314
subst 1278 1305 1302 1313 1315
refl 1275
law 1317
subst 1303 1275 1302 1316 1318
= 1272 144
spec 439 1 440
refl 1271
law 1322
subst 1320 25 508 1321 1323
subst 1274 1302 1275 1319 1324
subst 1274 1275 1270 1301 1325
subst 1273 1271 1270 1326 1323
+ 1279 1
+ 1060 5
= 1329 1
+ 39 25
+ 39 109
= 1332 796
refl 1331
law 1334
subst 1333 25 508 1321 1335
= 1061 1009
spec 1070 17 1071
spec 1337 1 1338
subst 1330 1331 1270 1336 1339
= 1262 13
= 179 1
= 1 1077
= 1077 1
s 1120
= 1083 144
refl 1345
law 1347
subst 1346 1120 17 1122 1348
addS 17 0
law 1350
subst 1344 1345 133 1349 1351
refl 1286
law 1353
subst 1343 1286 133 1352 1354
subst 1342 1286 1279 1290 1355
refl 134
law 1357
subst 1341 133 1279 1356 1358
subst 1269 1328 1270 1340 1359
subst 1269 1270 1271 1327 1360
subst 1263 25 5 1268 1361
mp 135 1261 1362
intro 1363
mp 1260 227 1364
intro 1365
gen 1366
mp 81 227 1367
intro 1368
dne 1369
intro 1370
gen 1371
gen 1372
mp 141 1256 1373
intro 1374
* 254 86
+ 1376 1
= 1377 120
imp 1378 68
all 1379
imp 1380 68
v n6
* 1382 101
+ 1383 1
= 1384 1376
imp 1385 68
all 1386
imp 1387 68
* 5 86
* 101 1
+ 1389 1390
+ 1376 1391
= 1392 120
spec 1386 1391 227
* 17 101
+ 1395 49
+ 1383 1396
* 1 86
= 1397 1398
+ 254 5
= 1 254
+ 1382 17
= 1 1402
refl 1400
law 1404
subst 1403 1400 101 227 1405
refl 101
law 1407
subst 1401 101 1400 1406 1408
* 1402 5
+ 1395 1410
+ 1383 1411
* 1402 1
= 1412 1413
= 1 499
refl 87
law 1416
subst 1415 87 17 227 1417
subst 987 17 87 1418 993
= 1412 1
* 1 254
* 86 254
+ 1389 1422
+ 1421 1423
+ 49 1424
* 1400 87
* 1402 499
= 1 1427
= 1427 1
+ 5 254
* 1430 438
+ 17 1382
+ 5 101
* 1432 1433
= 1434 1
+ 49 1389
+ 1421 1422
+ 1436 1437
* 5 17
+ 1439 1395
* 5 1382
* 101 1382
+ 1441 1442
+ 1440 1443
= 1444 1
+ 1389 1437
+ 49 1446
+ 1395 1443
+ 1439 1448
+ 1439 1
= 1449 1450
+ 1441 1
+ 1395 1452
+ 1395 1
+ 1441 1454
= 1453 1455
+ 1422 8
+ 1422 1
+ 5 1458
= 1457 1459
all 1460
spec 34 1389 227
spec 1461 1421 1462
spec 1456 1422 1463
refl 1447
law 1465
subst 1451 1446 1424 1464 1466
+ 1440 1
+ 1439 1454
= 1468 1469
* 17 86
+ 1471 5
+ 1472 1
+ 1471 8
= 1473 1474
all 1475
spec 23 49 227
spec 1476 1389 1477
spec 1470 1437 1478
subst 1445 1447 1425 1467 1479
* 5 438
* 254 438
+ 1481 1482
* 17 1433
* 1382 1433
+ 1484 1485
= 1486 1
+ 1436 1482
+ 1440 1485
= 1489 1468
= 1485 1
* 254 1
+ 1492 1376
* 1382 5
+ 1494 1383
= 1495 1
+ 1421 1376
+ 1441 1383
= 1498 1452
* 1382 1
* 1 1382
= 1500 1501
spec 51 254 227
spec 1502 86 1503
refl 1497
law 1505
subst 1499 1376 1422 1504 1506
+ 1 1383
= 1495 1508
spec 1502 1 1503
refl 1493
law 1511
subst 1509 1492 1421 1510 1512
subst 1496 1497 1437 1507 1513
* 1382 8
+ 1494 1500
= 1515 1516
v n7
* 1518 8
* 1518 5
* 1518 1
+ 1520 1521
= 1519 1522
all 1523
spec 59 254 227
spec 1524 1 1525
spec 1517 86 1526
subst 1491 1493 1437 1514 1527
refl 1488
law 1529
subst 1490 1482 1437 1528 1530
+ 1 1485
= 1486 1532
= 1484 1
+ 44 1389
+ 54 1395
+ 1 1395
= 1536 1537
* 1 17
= 55 1539
spec 51 5 227
spec 1540 1 1541
refl 1535
law 1543
subst 1538 44 49 1542 1544
* 86 8
* 86 1
+ 122 1547
= 1546 1548
all 1549
spec 59 5 227
spec 1550 1 1551
spec 57 86 1552
subst 1534 1535 1436 1545 1553
refl 1483
law 1555
subst 1533 1481 1436 1554 1556
subst 1487 1488 1438 1531 1557
* 1432 1
+ 55 1500
= 1559 1560
* 109 1
+ 1547 44
= 1562 1563
all 1564
spec 65 5 227
spec 1565 254 1566
spec 1561 438 1567
subst 1435 1483 1438 1558 1568
subst 1435 1438 1425 1480 1569
* 1430 87
* 1432 499
= 1572 1559
refl 1571
law 1574
subst 1573 87 438 1015 1575
* 1 499
= 1427 1577
+ 1382 1
+ 1 1382
= 1579 1580
spec 15 254 227
spec 1581 5 1582
refl 1426
law 1584
subst 1578 1400 1430 1583 1585
subst 1429 1571 1431 1576 1586
subst 1429 1431 1425 1570 1587
subst 1428 1426 1425 1588 1585
+ 1421 1389
+ 49 1590
+ 1422 1591
+ 1441 1395
+ 1439 1593
+ 1442 1594
= 1595 1
+ 1422 1590
+ 49 1597
+ 1442 1593
+ 1439 1599
= 1600 1450
= 1599 1
+ 1422 1389
+ 1421 1603
+ 1442 1395
+ 1441 1605
= 1606 1452
+ 1442 1
+ 1 1442
= 1608 1609
spec 15 1422 227
spec 1610 1389 1611
refl 1604
law 1613
subst 1607 1603 1423 1612 1614
+ 1442 1452
+ 1441 1608
= 1616 1617
* 254 1518
+ 1619 8
+ 1619 1
+ 5 1621
= 1620 1622
all 1623
spec 34 1422 227
spec 1624 1421 1625
spec 1618 1389 1626
subst 1602 1604 1424 1615 1627
refl 1598
law 1629
subst 1601 1597 1424 1628 1630
+ 1442 1450
+ 1439 1608
= 1632 1633
spec 1624 49 1625
spec 1634 1590 1635
subst 1596 1598 1425 1631 1636
* 1400 1
+ 1389 1638
+ 1422 1639
+ 1442 1411
= 1641 1608
= 1411 1
+ 49 1421
+ 1389 1644
+ 1439 1441
+ 1395 1646
= 1647 1
+ 1389 1421
+ 49 1649
+ 1395 1441
+ 1439 1651
= 1652 1450
= 1454 1537
spec 15 1389 227
spec 1654 1421 1655
refl 1650
law 1657
subst 1653 1649 1590 1656 1658
+ 1395 1450
= 1660 1469
spec 1461 49 1462
spec 1661 1421 1662
subst 1648 1650 1591 1659 1663
= 1411 1454
= 1410 1
* 1430 1
* 1432 5
= 1668 1
+ 44 1492
+ 54 1494
= 1671 1
+ 49 1492
+ 1439 1494
= 1674 1450
refl 1673
law 1676
subst 1675 1492 1421 1510 1677
+ 1 1494
= 1671 1679
refl 1670
law 1681
subst 1680 44 49 1542 1682
subst 1672 1673 1644 1678 1683
spec 1561 1 1567
subst 1669 1670 1644 1684 1685
= 1410 49
refl 1638
law 1688
subst 1687 1400 1430 1583 1689
subst 1666 1667 1644 1686 1690
refl 1639
law 1692
subst 1665 1638 1644 1691 1693
subst 1643 1645 1591 1664 1694
refl 1640
law 1696
subst 1642 1639 1591 1695 1697
+ 1 1411
= 1412 1699
+ 1376 1639
refl 1701
law 1702
subst 1700 1376 1422 1504 1703
subst 1420 1640 1592 1698 1704
subst 1420 1592 1425 1637 1705
subst 1420 1425 1426 1589 1706
subst 1414 87 17 1419 1707
subst 1399 1400 101 1409 1708
mp 1393 1394 1709
intro 1710
mp 1388 227 1711
intro 1712
gen 1713
mp 90 227 1714
intro 1715
dne 1716
mp 1381 227 1717
intro 1718
gen 1719
mp 105 227 1720
intro 1721
dne 1722
intro 1723
intro 1724
gen 1725
gen 1726
gen 1727
gen 1728
mp 132 1375 1729
intro 1730
+ 254 86
+ 1732 1
= 1733 107
imp 1734 68
all 1735
imp 1736 68
+ 1382 101
+ 1738 1
= 1739 1732
imp 1740 68
all 1741
imp 1742 68
+ 1732 8
= 1744 107
spec 1741 8 227
+ 1738 18
= 1747 438
+ 1402 1
= 1747 1749
= 1747 1
+ 86 254
+ 5 1752
+ 1 1753
+ 1400 87
+ 1402 499
= 1 1756
= 1756 1
+ 1430 438
+ 1432 1433
= 1760 1
+ 1 1752
+ 5 1762
= 452 1295
all 1764
spec 34 5 227
spec 1765 1 1766
spec 32 1752 1767
+ 254 438
+ 5 1769
+ 1382 1433
+ 17 1771
= 1772 25
= 1771 1
+ 1 1732
+ 5 1738
= 1776 8
spec 1581 86 1582
refl 1775
law 1779
subst 1777 1732 1752 1778 1780
+ 1382 8
+ 5 1579
= 1782 1783
+ 1518 8
+ 1518 1
+ 5 1786
= 1785 1787
all 1788
spec 34 254 227
spec 1789 1 1790
spec 1784 86 1791
subst 1774 1775 1762 1781 1792
refl 1770
law 1794
subst 1773 1769 1762 1793 1795
+ 1432 1
+ 17 1579
= 1797 1798
spec 454 254 455
spec 1799 438 1800
subst 1761 1770 1763 1796 1801
subst 1761 1763 1754 1768 1802
+ 1430 87
+ 1432 499
= 1805 1797
refl 1804
law 1807
subst 1806 87 438 1015 1808
+ 1 499
= 1756 1810
refl 1755
law 1812
subst 1811 1400 1430 1583 1813
subst 1758 1804 1759 1809 1814
subst 1758 1759 1754 1803 1815
subst 1757 1755 1754 1816 1813
+ 1752 13
+ 101 1382
+ 1819 409
= 1820 1
+ 1 1430
+ 86 1822
+ 5 1432
+ 101 1824
= 1825 1
+ 86 1430
+ 1 1827
+ 101 1432
+ 5 1829
= 1830 8
+ 101 25
+ 17 102
= 1832 1833
spec 1025 5 1026
spec 1834 254 1835
refl 1828
law 1837
subst 1831 1827 1753 1836 1838
spec 1025 1 1026
spec 482 1430 1840
subst 1826 1828 1754 1839 1841
+ 254 13
+ 86 1843
+ 1382 409
+ 101 1845
= 1846 102
= 1845 1
+ 1 1400
+ 5 1402
= 1850 8
refl 1849
law 1852
subst 1851 1400 1430 1583 1853
spec 1784 5 1791
subst 1848 1849 1822 1854 1855
refl 1844
law 1857
subst 1847 1843 1822 1856 1858
+ 1819 1
+ 101 1579
= 1860 1861
+ 1400 1
= 1863 1022
all 1864
spec 23 86 227
spec 1865 254 1866
spec 1862 13 1867
subst 1821 1844 1823 1859 1868
subst 1821 1823 1754 1842 1869
+ 1752 8
+ 1819 18
= 1872 1860
= 25 508
spec 15 5 227
spec 1874 1 1875
refl 1871
law 1877
subst 1873 8 13 1876 1878
+ 1 18
= 1747 1880
refl 1744
law 1882
subst 1881 1732 1752 1778 1883
subst 1751 1871 1818 1879 1884
subst 1751 1818 1754 1870 1885
subst 1751 1754 1755 1817 1886
subst 1750 87 17 1419 1887
subst 1748 1400 101 1409 1888
mp 1745 1746 1889
intro 1890
mp 1743 227 1891
intro 1892
gen 1893
mp 90 227 1894
intro 1895
dne 1896
mp 1737 227 1897
intro 1898
gen 1899
mp 105 227 1900
intro 1901
dne 1902
intro 1903
intro 1904
gen 1905
gen 1906
gen 1907
gen 1908
mp 119 1731 1909
intro 1910
= 480 17
spec 636 8 227
+ 254 18
= 1914 1
= 1914 13
= 1 101
= 1 303
refl 499
law 1919
subst 1918 499 86 227 1920
refl 86
law 1922
subst 1917 86 499 1921 1923
+ 1 1433
+ 303 5
= 1 1926
= 1926 1
+ 1433 1
+ 17 254
+ 1930 5
= 1931 1
+ 5 1012
spec 32 101 1767
+ 17 1400
= 1935 25
+ 1 254
= 276 1937
spec 15 101 227
spec 1938 1 1939
refl 481
law 1941
subst 1936 102 1012 1940 1942
+ 1930 1
+ 17 276
= 1944 1945
spec 454 101 455
spec 1946 1 1947
subst 1932 481 1933 1943 1948
subst 1932 1933 1925 1934 1949
= 1926 13
spec 1938 5 1939
refl 500
law 1953
subst 1951 499 1433 1952 1954
subst 1928 1929 1925 1950 1955
subst 1927 500 1925 1956 1954
+ 101 13
+ 254 409
= 1959 1
+ 5 303
= 1961 8
refl 1810
law 1963
subst 1962 499 1433 1952 1964
all 1784
spec 34 101 227
spec 1966 1 1967
spec 1024 5 1968
subst 1960 1810 1925 1965 1969
= 1914 276
refl 480
law 1972
subst 1971 8 13 1876 1973
subst 1915 1958 1925 1970 1974
subst 1915 1925 500 1957 1975
subst 1916 499 86 1924 1976
subst 1915 87 17 1419 1977
mp 1912 1913 1978
intro 1979
mp 638 227 1980
intro 1981
gen 1982
mp 90 227 1983
intro 1984
dne 1985
mp 705 227 1986
intro 1987
gen 1988
mp 90 227 1989
intro 1990
dne 1991
intro 1992
intro 1993
gen 1994
gen 1995
gen 1996
mp 100 1911 1997
intro 1998
= 1040 1
spec 80 0 227
= 1120 1
add0 5
law 2003
subst 2002 5 1 227 2004
mp 2000 2001 2005
intro 2006
intro 2007
gen 2008
gen 2009
mp 85 1999 2010
intro 2011
spec 74 1 227
spec 3 1 227
mp 3 2013 2014
intro 2015
gen 2016
mp 77 2012 2017
intro 2018
= 1038 1
spec 69 0 227
mp 2020 2021 1044
intro 2022
gen 2023
mp 72 2019 2024
intro 2025
* 214 5
= 2027 1
* 1 18
* 5 214
= 2030 1
+ 1539 49
+ 1389 1439
= 2033 1
+ 55 49
+ 122 1439
+ 122 1
= 2036 2037
spec 51 1 227
spec 50 5 2039
refl 2035
law 2041
subst 2038 49 44 2040 2042
+ 1 1439
= 2033 2044
spec 50 17 2039
refl 2032
law 2047
subst 2045 1539 55 2046 2048
subst 2034 2035 62 2043 2049
* 5 87
+ 1389 44
= 2051 2052
spec 59 1 227
spec 58 17 2054
spec 2053 5 2055
subst 2031 2032 62 2050 2056
* 214 1
* 1 214
= 2058 2059
spec 51 18 227
spec 2060 1 2061
subst 2028 2029 62 2057 2062
gen 2063
gen 2064
gen 2065
mp 66 2026 2066
intro 2067
+ 5 144
* 17 2069
* 17 144
+ 54 2071
= 2070 2072
imp 57 2073
all 2074
* 5 1038
* 5 0
+ 44 2077
= 2076 2078
ind 57
* 17 1040
= 2081 1
= 54 1
+ 44 0
+ 54 0
+ 54 1
= 2085 2086
* 17 0
= 1 2088
mul0 5
law 2090
refl 2077
law 2092
subst 2089 2077 0 2091 2093
refl 2084
law 2095
subst 2087 0 2077 2094 2096
= 1 2085
add0 44
law 2099
subst 2098 2084 44 2100 2096
subst 2083 2084 2078 2097 2101
= 2081 55
refl 2076
law 2104
subst 2103 1038 1 1044 2105
subst 2082 44 2078 2102 2106
mp 2079 2080 2107
+ 17 6
* 86 2109
= 2110 1
* 17 9
s 18
* 86 2113
= 2114 1
+ 53 17
* 86 18
+ 2117 86
= 2118 1
+ 56 17
+ 811 122
+ 2121 86
= 2122 1
+ 55 17
+ 54 2124
+ 122 86
+ 811 2126
= 2127 812
* 86 6
= 1 2129
mulS 17 1
law 2131
refl 2071
law 2133
subst 2130 2071 2124 2132 2134
refl 2125
law 2136
subst 2128 2124 2071 2135 2137
+ 2121 1
+ 811 2037
= 2139 2140
* 101 86
+ 2142 5
+ 2143 1
+ 2142 8
= 2144 2145
all 2146
spec 23 54 227
spec 2147 55 2148
spec 2141 17 2149
subst 2123 2125 2072 2138 2150
= 2118 438
refl 2116
law 2153
subst 2152 53 56 227 2154
subst 2119 2120 2072 2151 2155
mulS 17 8
law 2157
subst 2115 2116 2072 2156 2158
= 2110 1547
addS 5 1
law 2161
refl 2070
law 2163
subst 2160 2069 9 2162 2164
subst 2111 2112 2072 2159 2165
intro 2166
gen 2167
mp 2075 2108 2168
gen 2169
gen 2170
mp 60 2068 2171
intro 2172
* 5 144
* 144 5
= 2174 2175
imp 50 2176
all 2177
* 1 0
= 2179 36
ind 50
= 2077 1
* 0 5
= 1 2183
spec 37 1 227
refl 36
law 2186
subst 2184 36 0 2185 2187
mul0 1
law 2189
subst 2182 0 36 2188 2190
mp 2180 2181 2191
* 17 6
= 2193 1
+ 44 5
+ 54 17
= 2196 1
+ 49 5
* 6 17
= 1 2199
spec 47 1 227
spec 46 5 2201
refl 2175
law 2203
subst 2200 2175 2198 2202 2204
= 2196 508
refl 2195
law 2207
subst 2206 44 49 227 2208
subst 2197 2198 2175 2205 2209
mulS 5 1
law 2211
subst 2194 2195 2175 2210 2212
intro 2213
gen 2214
mp 2178 2192 2215
gen 2216
mp 52 2173 2217
intro 2218
* 6 144
+ 2174 144
= 2220 2221
imp 46 2222
all 2223
* 144 0
+ 2179 0
= 2225 2226
ind 46
* 6 0
= 2229 1
+ 2077 0
= 1 2231
add0 2179
law 2233
refl 2226
law 2235
subst 2232 2226 2179 2234 2236
= 1 2077
refl 2179
law 2239
subst 2238 2179 0 2190 2240
subst 826 2179 2226 2237 2241
mul0 144
law 2243
subst 2230 0 2226 2242 2244
mp 2227 2228 2245
* 133 6
= 2247 1
+ 43 6
* 133 5
+ 2250 133
= 2251 1
+ 45 6
+ 54 5
+ 2254 133
= 2255 1
+ 45 5
s 2257
+ 2254 17
s 2259
= 2260 1
+ 2195 1
s 2262
+ 2196 5
s 2264
= 2265 1
+ 2195 144
+ 2196 6
+ 1 6
= 2268 2269
= 1 2193
refl 2174
law 2272
subst 2271 2174 2195 2212 2273
refl 2267
law 2275
subst 2270 2195 2174 2274 2276
= 1 2268
addS 2195 1
law 2279
subst 2278 2267 2263 2280 2276
subst 2266 2267 2221 2277 2281
= 2260 144
+ 2254 1
+ 2086 5
= 2284 2285
+ 811 5
+ 2287 1
+ 812 5
= 2288 2289
all 2290
spec 29 44 227
spec 2291 1 2292
spec 2286 5 2293
refl 2258
law 2295
subst 2283 2257 2262 2294 2296
subst 2261 2263 2221 2282 2297
addS 45 5
law 2299
subst 2256 2258 2221 2298 2300
+ 1 133
= 2251 2302
refl 2249
law 2304
subst 2303 43 45 227 2305
subst 2252 2253 2221 2301 2306
mulS 6 1
law 2308
subst 2248 2249 2221 2307 2309
intro 2310
gen 2311
mp 2224 2246 2312
gen 2313
mp 48 2219 2314
intro 2315
= 729 1
+ 2179 1
+ 2077 5
= 2319 1
= 2319 13
refl 2318
law 2322
subst 2321 2179 0 2190 2323
subst 2320 2 1 2014 2324
mulS 1 0
law 2326
subst 2317 2318 1 2325 2327
gen 2328
mp 42 2316 2329
intro 2330
* 0 144
= 2332 0
imp 37 2333
all 2334
= 857 0
ind 37
mp 2336 2337 860
* 0 6
= 2339 1
+ 36 0
+ 2183 0
= 2342 1
add0 36
law 2344
subst 2343 36 0 227 2345
mulS 0 1
law 2347
subst 2340 2341 0 2346 2348
intro 2349
gen 2350
mp 2335 2338 2351
mp 38 2331 2352
intro 2353
+ 86 18
= 2355 1
+ 214 5
= 2357 1
+ 409 1
spec 450 1 456
= 2357 13
refl 19
law 2362
subst 2361 18 409 441 2363
subst 2358 2359 31 2360 2364
= 1 2357
= 215 478
spec 502 5 503
spec 2367 1 2368
subst 2366 19 20 2369 2363
subst 2356 19 31 2365 2370
gen 2371
gen 2372
gen 2373
mp 35 2354 2374
intro 2375
+ 17 13
+ 109 17
= 1 2378
spec 502 1 503
spec 453 5 2380
refl 26
law 2382
subst 2379 26 2377 2381 2383
= 2355 87
refl 20
law 2386
subst 2385 8 13 1876 2387
subst 2356 2377 26 2384 2388
subst 2358 20 26 2389 2369
gen 2390
gen 2391
gen 2392
mp 30 2376 2393
intro 2394
+ 18 144
+ 17 2069
= 2396 2397
imp 21 2398
all 2399
+ 8 0
+ 5 1038
= 2401 2402
ind 21
+ 18 0
= 2405 1
= 18 25
= 1 1040
refl 1038
law 2409
subst 2408 1038 1 1044 2410
refl 8
law 2412
subst 2407 1 1038 2411 2413
add0 8
law 2415
subst 2406 8 2402 2414 2416
mp 2403 2404 2417
+ 214 6
= 2419 1
s 19
s 2357
= 2422 1
s 20
s 2355
= 2425 1
+ 17 9
+ 86 2113
= 2428 87
= 1 2109
refl 2069
law 2431
subst 2430 2069 9 2162 2432
refl 2427
law 2434
subst 2429 9 2069 2433 2435
= 1 2428
addS 17 8
law 2438
subst 2437 2427 2424 2439 2435
subst 2426 2427 2397 2436 2440
= 2422 144
refl 2421
law 2443
subst 2442 19 20 227 2444
subst 2423 2424 2397 2441 2445
addS 18 1
law 2447
subst 2420 2421 2397 2446 2448
intro 2449
gen 2450
mp 2400 2418 2451
gen 2452
gen 2453
mp 24 2395 2454
intro 2455
+ 144 5
= 2069 2457
imp 14 2458
all 2459
= 1038 2
ind 14
+ 0 5
= 1 2463
refl 2
law 2465
subst 2464 2 1 2014 2466
subst 2000 1 2 2467 1044
mp 2461 2462 2468
= 2109 1
= 2113 1
s 13
+ 6 17
= 1 2473
spec 11 1 227
spec 10 5 2475
refl 2457
law 2477
subst 2474 2457 2472 2476 2478
= 2113 144
refl 9
law 2481
subst 2480 8 13 227 2482
subst 2471 2472 2457 2479 2483
subst 2470 9 2457 2484 2162
intro 2485
gen 2486
mp 2460 2469 2487
gen 2488
mp 16 2456 2489
intro 2490
+ 6 144
s 2069
= 2492 2493
imp 10 2494
all 2495
+ 144 0
= 2497 1039
ind 10
+ 6 0
= 2500 1
subst 1225 1 1038 2411 1248
add0 144
law 2503
subst 2501 144 1039 2502 2504
mp 2498 2499 2505
+ 133 6
= 2507 1
s 7
+ 133 5
s 2510
= 2511 1
s 9
s 2113
= 2514 144
refl 2513
law 2516
subst 2515 9 2069 2433 2517
= 2511 144
refl 2509
law 2520
subst 2519 7 9 227 2521
subst 2512 2513 2493 2518 2522
addS 6 1
law 2524
subst 2508 2509 2493 2523 2525
intro 2526
gen 2527
mp 2496 2506 2528
gen 2529
mp 12 2491 2530
intro 2531
+ 0 144
= 2533 144
imp 3 2534
all 2535
+ 0 0
= 2537 0
ind 3
add0 0
law 2540
mp 2538 2539 2541
+ 0 6
= 2543 1
s 2
s 2463
= 2546 144
refl 2545
law 2548
subst 2547 2 1 227 2549
addS 0 1
law 2551
subst 2544 2545 144 2550 2552
intro 2553
gen 2554
mp 2536 2542 2555
mp 4 2532 2556"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 20
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 8
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 20 result0
    (link Peanis.Theory.pa target part0.rest 8 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((((∀ n3 : Nat, ((((Nat.succ n0) + n3) = n1) → False)) → False) → (n2 = ((n1 * n1) + n0))) → ((((∀ n3 : Nat, (((n1 + n3) = n0) → False)) → False) → (n2 = (((n0 * n0) + n0) + n1))) → False)) → False) → ((((∀ n3 : Nat, (((n0 + n3) = n2) → False)) → False) → (((((∀ n3 : Nat, (((n1 + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((n0 + n1) + n3) = n2) → False)) → False) → False)) → False) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((∃ n3 : Nat, (((Nat.succ n0) + n3) = n1)) → (n2 = ((n1 * n1) + n0))) ∧ ((∃ n3 : Nat, ((n1 + n3) = n0)) → (n2 = (((n0 * n0) + n0) + n1)))) → ((∃ n3 : Nat, ((n0 + n3) = n2)) ∧ ((∃ n3 : Nat, ((n1 + n3) = n2)) ∧ (∃ n3 : Nat, (((n0 + n1) + n3) = n2)))))))) :=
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
