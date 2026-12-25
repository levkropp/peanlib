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
  peanis_table% "v n2
* 0 0
v n0
+ 1 2
v n5
= 3 4
bot
imp 5 6
all 7
imp 8 6
s 4
+ 10 2
s 0
* 12 12
= 11 13
imp 14 6
all 15
imp 16 6
imp 17 6
imp 9 18
imp 19 6
v n1
* 21 21
+ 22 2
v n4
= 23 24
s 21
+ 26 2
= 27 0
imp 28 6
all 29
imp 30 6
v n3
= 32 2
= 0 21
imp 34 6
imp 33 35
imp 36 6
imp 31 37
+ 0 2
= 39 21
imp 40 6
all 41
imp 42 6
= 32 21
+ 21 0
= 45 2
imp 46 6
imp 44 47
imp 48 6
imp 43 49
imp 50 6
imp 38 51
imp 52 6
imp 53 6
imp 25 54
imp 55 6
imp 56 6
imp 20 57
imp 58 6
+ 24 2
= 60 4
imp 61 6
all 62
imp 63 6
+ 32 2
= 65 4
imp 66 6
all 67
imp 68 6
+ 24 32
+ 70 2
= 71 4
imp 72 6
all 73
imp 74 6
z
= 24 76
imp 77 6
s 24
+ 79 2
= 80 4
imp 81 6
all 82
imp 83 6
imp 78 84
= 32 76
= 0 76
imp 87 6
imp 86 88
imp 89 6
imp 77 90
imp 91 6
imp 85 92
imp 93 6
imp 94 6
imp 75 95
imp 96 6
imp 97 6
imp 69 98
imp 99 6
imp 100 6
imp 64 101
imp 102 6
imp 59 103
all 104
all 105
all 106
all 107
all 108"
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
= 8 5
bot
imp 82 83
all 84
imp 85 83
all 86
= 2 5
imp 88 83
all 89
imp 90 83
all 91
= 5 1
= 25 5
imp 94 83
all 95
imp 96 83
imp 93 97
all 98
all 99
v n3
+ 101 1
= 102 17
imp 103 83
all 104
imp 105 83
= 102 5
imp 107 83
all 108
imp 109 83
imp 97 110
imp 106 111
all 112
all 113
all 114
v n4
+ 116 1
= 117 101
imp 118 83
all 119
imp 120 83
+ 116 17
+ 122 1
+ 101 5
= 123 124
imp 125 83
all 126
imp 127 83
imp 97 128
imp 121 129
all 130
all 131
all 132
all 133
* 116 17
+ 135 1
* 101 5
= 136 137
imp 138 83
all 139
imp 140 83
imp 97 141
imp 121 142
all 143
all 144
all 145
all 146
+ 124 1
= 148 18
imp 149 83
all 150
imp 151 83
imp 152 106
all 153
all 154
all 155
s 17
+ 157 1
= 158 6
imp 159 83
all 160
imp 161 83
imp 97 162
all 163
all 164
= 7 5
imp 166 83
all 167
imp 168 83
imp 169 83
all 170
= 1 0
imp 172 83
s 1
= 5 174
imp 175 83
all 176
imp 177 83
imp 173 178
all 179
imp 97 83
= 8 17
imp 182 83
all 183
imp 184 83
imp 181 185
all 186
all 187
imp 93 83
= 158 5
imp 190 83
all 191
imp 192 83
imp 189 193
imp 97 194
all 195
all 196
imp 185 93
imp 97 198
all 199
all 200
= 7 17
imp 202 83
all 203
imp 204 83
imp 181 205
all 206
all 207
imp 193 83
imp 209 185
all 210
all 211
imp 162 97
all 213
all 214
* 17 17
+ 216 1
v n5
= 217 218
imp 219 83
all 220
imp 221 83
s 218
+ 223 1
* 157 157
= 224 225
imp 226 83
all 227
imp 228 83
imp 229 83
imp 222 230
imp 231 83
* 5 5
+ 233 1
= 234 116
= 101 1
imp 37 83
imp 236 237
imp 238 83
imp 205 239
= 101 5
+ 5 17
= 242 1
imp 243 83
imp 241 244
imp 245 83
imp 97 246
imp 247 83
imp 240 248
imp 249 83
imp 250 83
imp 235 251
imp 252 83
imp 253 83
imp 232 254
imp 255 83
s 116
+ 257 1
= 258 101
imp 259 83
all 260
imp 261 83
+ 216 101
= 116 263
imp 262 264
= 102 116
imp 266 83
all 267
imp 268 83
* 101 101
+ 270 101
+ 271 17
= 116 272
imp 269 273
imp 274 83
imp 265 275
imp 276 83
imp 256 277
all 278
all 279
all 280
all 281
all 282
s 101
+ 284 1
= 285 17
imp 286 83
all 287
imp 288 83
+ 233 17
= 1 290
imp 289 291
= 25 101
imp 293 83
all 294
imp 295 83
+ 216 17
+ 297 5
= 1 298
imp 296 299
imp 300 83
imp 292 301
imp 302 83
imp 303 110
all 304
all 305
all 306
= 8 233
imp 308 83
all 309
imp 310 83
all 311
imp 303 97
all 313
all 314
all 315
+ 101 17
+ 317 1
= 318 5
imp 319 83
all 320
imp 321 83
imp 303 322
all 323
all 324
all 325
= 8 0
imp 327 83
all 328
imp 329 83
imp 330 172
all 331
= 285 5
imp 333 83
all 334
imp 335 83
imp 173 336
imp 303 337
all 338
all 339
all 340
* 1 1
+ 342 5
= 0 343
imp 193 344
+ 233 5
+ 346 1
= 0 347
imp 185 348
imp 349 83
imp 345 350
imp 351 83
= 5 0
imp 353 173
imp 354 83
imp 352 355
all 356
all 357
= 102 218
imp 359 83
all 360
imp 361 83
+ 116 101
+ 363 1
= 364 218
imp 365 83
all 366
imp 367 83
= 116 0
imp 369 83
= 258 218
imp 371 83
all 372
imp 373 83
imp 370 374
= 101 0
= 17 0
imp 377 83
imp 376 378
imp 379 83
imp 369 380
imp 381 83
imp 375 382
imp 383 83
imp 384 83
imp 368 385
imp 386 83
imp 387 83
imp 362 388
imp 389 83
= 117 218
imp 391 83
all 392
imp 393 83
hyp
= 224 116
imp 396 83
all 397
imp 398 83
+ 270 116
= 1 400
imp 399 401
* 116 116
+ 403 116
+ 404 101
= 1 405
imp 394 406
imp 407 83
imp 402 408
imp 409 83
+ 218 1
= 411 5
imp 412 83
all 413
imp 414 83
imp 410 415
v n6
s 417
+ 418 1
= 419 17
imp 420 83
all 421
imp 422 83
+ 233 218
= 1 424
imp 423 425
= 25 417
imp 427 83
all 428
imp 429 83
* 218 218
+ 431 218
+ 432 5
= 1 433
imp 430 434
imp 435 83
imp 426 436
imp 437 83
+ 417 1
= 439 5
imp 440 83
all 441
imp 442 83
imp 438 443
all 444
spec 306 101 395
spec 445 17 446
spec 416 116 447
mp 277 448 395
mp 394 395 449
= 117 5
imp 451 83
all 452
imp 453 83
imp 410 454
imp 438 97
all 456
spec 315 101 395
spec 457 17 458
spec 455 116 459
mp 277 460 395
mp 362 395 461
+ 218 116
+ 463 1
= 464 5
imp 465 83
all 466
imp 467 83
imp 410 468
+ 417 17
+ 470 1
= 471 5
imp 472 83
all 473
imp 474 83
imp 438 475
all 476
spec 325 101 395
spec 477 17 478
spec 469 116 479
mp 277 480 395
mp 368 395 481
= 224 5
imp 483 83
all 484
imp 485 83
imp 173 486
imp 410 487
= 419 5
imp 489 83
all 490
imp 491 83
imp 173 492
imp 438 493
all 494
spec 340 101 395
spec 495 17 496
spec 488 116 497
mp 277 498 395
mp 370 499 395
intro 500
mp 375 395 501
= 0 263
imp 262 503
= 0 272
imp 269 505
imp 506 83
imp 504 507
imp 508 83
+ 342 116
= 0 510
imp 486 511
= 8 218
imp 513 83
all 514
imp 515 83
+ 404 1
= 0 517
imp 516 518
imp 519 83
imp 512 520
imp 521 83
imp 369 173
imp 523 83
imp 522 524
spec 357 101 395
spec 525 17 526
subst 410 116 0 395 395
mp 509 527 528
intro 529
mp 381 502 530
intro 531
mp 384 482 532
intro 533
mp 387 462 534
intro 535
mp 390 450 536
intro 537
intro 538
+ 270 1
= 540 417
imp 541 83
all 542
imp 543 83
* 284 284
= 419 545
imp 546 83
all 547
imp 548 83
imp 549 83
imp 544 550
imp 551 83
= 7 101
imp 553 83
all 554
imp 555 83
= 116 1
= 101 17
imp 558 83
imp 557 559
imp 560 83
imp 556 561
= 116 17
+ 17 101
= 564 1
imp 565 83
imp 563 566
imp 567 83
imp 110 568
imp 569 83
imp 562 570
imp 571 83
imp 572 83
imp 219 573
imp 574 83
imp 575 83
imp 552 576
imp 577 83
= 218 400
imp 399 579
= 218 405
imp 394 581
imp 582 83
imp 580 583
imp 584 83
imp 578 585
v n7
= 217 587
imp 588 83
all 589
imp 590 83
s 587
+ 592 1
= 593 225
imp 594 83
all 595
imp 596 83
imp 597 83
imp 591 598
imp 599 83
= 234 417
= 218 1
= 116 5
imp 603 83
imp 602 604
imp 605 83
imp 205 606
= 218 5
+ 5 116
= 609 1
imp 610 83
imp 608 611
imp 612 83
imp 97 613
imp 614 83
imp 607 615
imp 616 83
imp 617 83
imp 601 618
imp 619 83
imp 620 83
imp 600 621
imp 622 83
= 419 218
imp 624 83
all 625
imp 626 83
+ 403 218
= 417 628
imp 627 629
= 411 417
imp 631 83
all 632
imp 633 83
+ 432 116
= 417 635
imp 634 636
imp 637 83
imp 630 638
imp 639 83
imp 623 640
all 641
v n8
= 217 643
imp 644 83
all 645
imp 646 83
s 643
+ 648 1
= 649 225
imp 650 83
all 651
imp 652 83
imp 653 83
imp 647 654
imp 655 83
= 234 587
= 417 1
imp 658 237
imp 659 83
imp 205 660
= 417 5
imp 662 244
imp 663 83
imp 97 664
imp 665 83
imp 661 666
imp 667 83
imp 668 83
imp 657 669
imp 670 83
imp 671 83
imp 656 672
imp 673 83
= 593 101
imp 675 83
all 676
imp 677 83
+ 216 417
= 587 679
imp 678 680
= 102 587
imp 682 83
all 683
imp 684 83
* 417 417
+ 686 417
+ 687 17
= 587 688
imp 685 689
imp 690 83
imp 681 691
imp 692 83
imp 674 693
all 694
all 695
v n9
= 217 697
imp 698 83
all 699
imp 700 83
s 697
+ 702 1
= 703 225
imp 704 83
all 705
imp 706 83
imp 707 83
imp 701 708
imp 709 83
= 234 643
imp 711 251
imp 712 83
imp 713 83
imp 710 714
imp 715 83
= 643 263
imp 262 717
= 643 272
imp 269 719
imp 720 83
imp 718 721
imp 722 83
imp 716 723
all 724
all 725
all 726
spec 282 116 395
spec 727 101 728
spec 696 17 729
spec 642 5 730
spec 586 1 731
mp 256 732 395
mp 277 539 733
intro 734
gen 735
gen 736
gen 737
gen 738
gen 739
intro 740
= 25 0
imp 742 83
all 743
imp 744 83
spec 331 5 395
= 258 17
imp 747 83
all 748
imp 749 83
+ 233 101
= 1 751
imp 750 752
= 25 116
imp 754 83
all 755
imp 756 83
+ 271 5
= 1 758
imp 757 759
imp 760 83
imp 753 761
imp 762 83
imp 763 454
all 764
spec 306 5 395
spec 765 1 766
spec 304 0 767
mp 352 768 395
mp 745 746 769
mp 353 395 770
spec 331 1 395
imp 763 97
all 773
spec 315 5 395
spec 774 1 775
spec 313 0 776
mp 352 777 395
mp 330 772 778
mp 172 771 779
intro 780
intro 781
gen 782
gen 783
mp 358 741 784
intro 785
imp 289 83
= 258 5
imp 788 83
all 789
imp 790 83
= 1 5
mp 300 395 395
intro 793
intro 794
mp 302 395 795
intro 796
dne 797
mp 296 798 395
refl 1
law 800
subst 792 1 298 799 801
+ 51 101
+ 803 1
= 804 272
imp 805 83
all 806
imp 807 83
= 285 803
imp 809 83
all 810
imp 811 83
+ 51 116
= 258 813
imp 814 83
all 815
imp 816 83
+ 813 1
= 818 5
imp 819 83
all 820
imp 821 83
imp 822 791
imp 817 823
= 224 17
imp 825 83
all 826
imp 827 83
imp 97 486
imp 828 829
all 830
+ 51 17
spec 114 157 395
spec 831 832 833
spec 824 298 834
= 157 832
= 284 1
imp 837 791
spec 99 157 395
spec 838 832 839
+ 17 51
+ 1 101
= 102 842
spec 15 17 395
spec 843 51 844
+ 101 51
= 1 846
= 846 1
+ 17 0
s 849
+ 101 0
s 851
= 852 174
add0 17
law 854
refl 850
law 856
subst 853 849 17 855 857
addS 17 0
law 859
subst 848 850 157 858 860
refl 841
law 862
subst 847 841 157 861 863
subst 837 841 832 845 864
mp 836 840 865
mp 812 835 866
+ 270 317
+ 868 1
= 869 272
imp 870 83
all 871
imp 872 83
= 804 868
imp 874 83
all 875
imp 876 83
+ 403 363
= 818 878
imp 879 83
all 880
imp 881 83
+ 878 1
= 883 5
imp 884 83
all 885
imp 886 83
imp 887 822
imp 882 888
+ 51 218
+ 890 1
= 891 17
imp 892 83
all 893
imp 894 83
= 891 5
imp 896 83
all 897
imp 898 83
imp 97 899
imp 895 900
all 901
+ 216 18
spec 114 832 395
spec 902 903 904
spec 889 298 905
= 102 317
imp 907 83
all 908
imp 909 83
+ 51 1
= 911 270
imp 912 83
all 913
imp 914 83
= 911 403
imp 916 83
all 917
imp 918 83
+ 403 5
= 818 920
imp 921 83
all 922
imp 923 83
imp 454 924
imp 919 925
= 911 431
imp 927 83
all 928
imp 929 83
+ 832 1
+ 431 5
= 931 932
imp 933 83
all 934
imp 935 83
imp 97 936
imp 930 937
all 938
= 911 101
imp 940 83
all 941
imp 942 83
= 931 124
imp 944 83
all 945
imp 946 83
imp 97 947
imp 943 948
all 949
all 950
spec 133 51 395
spec 951 216 952
spec 939 17 953
spec 926 18 954
= 102 270
imp 956 83
all 957
imp 958 83
= 911 116
imp 960 83
all 961
imp 962 83
= 911 5
imp 964 83
all 965
imp 966 83
imp 454 967
imp 963 968
= 911 17
imp 970 83
all 971
imp 972 83
imp 97 967
imp 973 974
all 975
spec 114 51 395
spec 976 17 977
spec 969 216 978
= 0 17
imp 980 83
= 2 101
imp 982 83
all 983
imp 984 83
= 0 1
imp 986 83
imp 987 967
imp 91 988
spec 196 0 395
spec 989 17 990
spec 91 17 395
mp 985 991 992
+ 342 1
+ 994 17
= 995 0
= 1 101
refl 17
law 998
subst 997 17 0 395 999
* 0 0
+ 1001 0
+ 1002 1
= 1003 0
= 1 17
subst 110 17 0 395 395
mp 745 746 1006
refl 5
law 1008
subst 1005 5 0 1007 1009
+ 1002 0
= 1011 1
+ 0 0
add0 0
law 1014
+ 1 0
= 1011 1016
= 1002 1
= 1002 1016
mul0 0
law 1020
refl 1002
law 1022
subst 1019 1001 0 1021 1023
subst 1018 1013 0 1015 1024
refl 1011
law 1026
subst 1017 1002 0 1025 1027
subst 1012 1013 0 1015 1028
subst 1004 0 5 1010 1029
subst 996 0 17 1000 1030
subst 93 298 0 1031 799
mp 172 395 1032
intro 1033
refl 0
law 1035
subst 172 0 17 395 1036
mp 377 1034 1037
intro 1038
mp 981 993 1039
mp 943 979 1040
spec 311 17 395
mp 959 1041 1042
mp 915 955 1043
= 18 18
spec 908 5 395
refl 18
law 1047
mp 1045 1046 1048
intro 1049
mp 910 1044 1050
mp 877 906 1051
= 903 298
= 868 1
imp 1054 887
spec 99 903 395
spec 1055 298 1056
+ 17 216
+ 5 1058
= 1 272
= 272 1
+ 1058 5
+ 101 270
+ 1063 17
= 1064 1
+ 5 216
+ 17 1066
+ 101 25
+ 17 102
= 1068 1069
+ 116 8
+ 5 117
= 1071 1072
all 1073
spec 34 17 395
spec 1074 5 1075
spec 1070 216 1076
+ 216 5
+ 17 1078
+ 270 17
+ 101 1080
= 1081 102
+ 1 270
= 540 1083
spec 15 216 395
spec 1084 5 1085
refl 1079
law 1087
subst 1082 1078 1066 1086 1088
+ 1063 1
+ 101 540
= 1090 1091
+ 116 5
+ 1093 1
= 1094 1071
all 1095
spec 23 17 395
spec 1096 216 1097
spec 1092 5 1098
subst 1065 1079 1067 1089 1099
subst 1065 1067 1059 1077 1100
= 272 42
spec 1084 17 1085
refl 298
law 1104
subst 1102 297 1058 1103 1105
subst 1061 1062 1059 1101 1106
subst 1060 298 1059 1107 1105
+ 216 242
+ 270 564
= 1110 1
+ 5 297
+ 17 271
= 1113 25
refl 1112
law 1115
subst 1114 297 1058 1103 1116
+ 270 25
+ 17 540
= 1118 1119
+ 403 8
+ 403 1
+ 5 1122
= 1121 1123
all 1124
spec 34 216 395
spec 1125 5 1126
spec 1120 17 1127
subst 1111 1112 1059 1117 1128
= 868 540
spec 843 5 844
refl 903
law 1132
subst 1130 18 242 1131 1133
subst 1054 1109 1059 1129 1134
subst 1054 1059 298 1108 1135
mp 1053 1057 1136
mp 873 1052 1137
mp 808 867 1138
subst 791 298 1 802 1139
intro 1140
imp 791 83
= 8 116
imp 1143 83
all 1144
imp 1145 83
imp 1142 1146
spec 211 17 395
spec 1147 5 1148
mp 787 1149 395
mp 296 1141 1150
mp 336 395 1151
intro 1152
mp 292 395 395
intro 1154
intro 1155
mp 302 395 1156
intro 1157
dne 1158
mp 289 1159 395
subst 792 1 290 1160 801
= 804 263
imp 1162 83
all 1163
imp 1164 83
spec 824 290 834
mp 812 1166 866
+ 263 1
= 1168 263
imp 1169 83
all 1170
imp 1171 83
= 818 400
imp 1173 83
all 1174
imp 1175 83
+ 400 1
= 1177 5
imp 1178 83
all 1179
imp 1180 83
imp 1181 822
imp 1176 1182
spec 902 290 904
spec 1183 290 1184
= 102 101
imp 1186 83
all 1187
imp 1188 83
= 911 216
imp 1190 83
all 1191
imp 1192 83
+ 270 5
= 818 1194
imp 1195 83
all 1196
imp 1197 83
imp 454 1198
imp 915 1199
= 931 920
imp 1201 83
all 1202
imp 1203 83
imp 97 1204
imp 919 1205
all 1206
spec 951 233 952
spec 1207 17 1208
spec 1200 17 1209
= 25 216
imp 1211 83
all 1212
imp 1213 83
imp 110 967
imp 943 1215
spec 976 5 977
spec 1216 233 1217
= 0 5
imp 1219 83
= 2 17
imp 1221 83
all 1222
imp 1223 83
spec 989 5 990
spec 91 5 395
mp 1224 1225 1226
= 285 101
imp 1228 83
all 1229
imp 1230 83
spec 170 17 395
imp 110 791
imp 262 1233
spec 831 5 833
spec 1234 17 1235
mp 289 1236 395
subst 1005 5 0 395 1009
subst 1146 0 5 1238 992
mp 296 1237 1239
mp 1231 1232 1240
intro 1241
subst 172 0 5 395 1036
mp 353 1242 1243
intro 1244
mp 1220 1227 1245
mp 973 1218 1246
spec 311 5 395
mp 1214 1247 1248
mp 1193 1210 1249
spec 86 17 395
mp 1189 1250 1251
mp 1165 1185 1252
= 290 290
= 263 1
imp 1255 1181
spec 99 290 395
spec 1256 290 1257
refl 290
law 1259
mp 1254 1258 1260
mp 1172 1253 1261
mp 1165 1167 1262
subst 791 290 1 1161 1263
mp 336 395 1264
intro 1265
mp 787 1153 1266
intro 1267
dne 1268
intro 1269
intro 1270
gen 1271
gen 1272
gen 1273
mp 341 786 1274
intro 1275
spec 200 1 395
spec 199 0 1277
mp 330 1278 395
spec 91 1 395
mp 91 1279 1280
intro 1281
gen 1282
mp 332 1276 1283
intro 1284
= 364 5
imp 1286 83
all 1287
imp 1288 83
= 318 272
imp 1290 83
all 1291
imp 1292 83
= 318 317
imp 1294 83
all 1295
imp 1296 83
= 364 363
imp 1298 83
all 1299
imp 1300 83
imp 1289 1289
imp 1301 1302
= 464 17
imp 1304 83
all 1305
imp 1306 83
imp 97 468
imp 1307 1308
all 1309
spec 114 18 395
spec 1310 18 1311
spec 1303 298 1312
= 317 1
imp 1314 1289
spec 99 18 395
spec 1315 18 1316
mp 1045 1317 1048
mp 1297 1313 1318
= 318 868
imp 1320 83
all 1321
imp 1322 83
= 364 878
imp 1324 83
all 1325
imp 1326 83
imp 887 1289
imp 1327 1328
spec 1310 903 1311
spec 1329 298 1330
+ 18 216
= 1332 903
spec 1321 216 395
+ 317 270
= 1335 1
= 1 868
subst 1337 903 1059 1135 1133
+ 242 216
+ 564 1
= 1340 1069
+ 101 8
= 148 1342
all 1343
spec 23 5 395
spec 1344 17 1345
spec 1341 216 1346
= 1335 1083
refl 1332
law 1349
subst 1348 18 242 1131 1350
subst 1336 1339 1059 1347 1351
subst 1336 1059 903 1338 1352
mp 1333 1334 1353
intro 1354
mp 1323 1331 1355
mp 873 1356 1137
mp 1293 1319 1357
subst 1289 298 1 802 1358
intro 1359
mp 296 1360 1150
mp 322 395 1361
intro 1362
= 1340 263
imp 1364 83
all 1365
imp 1366 83
= 318 564
imp 1368 83
all 1369
imp 1370 83
+ 101 116
= 364 1372
imp 1373 83
all 1374
imp 1375 83
+ 1372 1
= 1377 5
imp 1378 83
all 1379
imp 1380 83
imp 1381 1289
imp 1376 1382
spec 1310 242 1311
spec 1383 290 1384
= 18 242
spec 1315 242 1316
mp 1386 1387 1131
mp 1371 1385 1388
= 1377 400
imp 1390 83
all 1391
imp 1392 83
imp 1181 1381
imp 1393 1394
+ 116 218
+ 1396 1
= 1397 17
imp 1398 83
all 1399
imp 1400 83
= 1397 5
imp 1402 83
all 1403
imp 1404 83
imp 97 1405
imp 1401 1406
all 1407
spec 114 242 395
spec 1408 290 1409
spec 1395 290 1410
= 1377 1194
imp 1412 83
all 1413
imp 1414 83
imp 454 1415
imp 959 1416
= 117 403
imp 1418 83
all 1419
imp 1420 83
= 123 920
imp 1422 83
all 1423
imp 1424 83
imp 97 1425
imp 1421 1426
all 1427
= 411 101
imp 1429 83
all 1430
imp 1431 83
+ 218 17
+ 1433 1
= 1434 124
imp 1435 83
all 1436
imp 1437 83
imp 97 1438
imp 1432 1439
all 1440
all 1441
spec 133 5 395
spec 1442 233 1443
spec 1428 17 1444
spec 1417 17 1445
mp 1214 1446 1248
mp 1189 1447 1251
mp 1367 1411 1448
mp 1172 1449 1261
mp 1367 1389 1450
subst 1289 290 1 1161 1451
mp 322 395 1452
intro 1453
mp 787 1363 1454
intro 1455
dne 1456
intro 1457
gen 1458
gen 1459
gen 1460
mp 326 1285 1461
intro 1462
= 1112 298
= 25 272
imp 1465 83
spec 1466 297 395
= 1113 1
subst 1468 1059 298 1108 1117
mp 1464 1467 1469
intro 1470
subst 110 298 1 802 1471
intro 1472
mp 296 1473 1150
mp 97 395 1474
intro 1475
= 217 263
imp 1477 83
all 1478
imp 1479 83
= 540 5
imp 1481 83
all 1482
imp 1483 83
imp 1484 110
imp 959 1485
= 117 17
imp 1487 83
all 1488
imp 1489 83
imp 97 454
imp 1490 1491
all 1492
spec 114 5 395
spec 1493 233 1494
spec 1486 290 1495
mp 1214 1496 1248
spec 1478 17 395
mp 1254 1498 1260
intro 1499
mp 1480 1497 1500
subst 110 290 1 1161 1501
mp 97 395 1502
intro 1503
mp 787 1476 1504
intro 1505
dne 1506
intro 1507
gen 1508
gen 1509
gen 1510
mp 316 1463 1511
intro 1512
* 5 51
+ 1514 1
= 1515 233
imp 1516 83
all 1517
imp 1518 83
= 8 1514
imp 1520 83
all 1521
imp 1522 83
* 17 51
= 25 1524
imp 1525 83
all 1526
imp 1527 83
+ 1524 1
= 1529 5
imp 1530 83
all 1531
imp 1532 83
imp 1533 97
imp 1528 1534
spec 114 1 395
spec 113 52 1536
spec 1535 342 1537
= 1 52
spec 99 1 395
spec 98 52 1540
= 1 1514
spec 53 1 395
refl 52
law 1544
subst 1542 52 1 1543 1545
mp 1539 1541 1546
mp 1523 1538 1547
= 234 233
imp 1549 83
all 1550
imp 1551 83
= 1529 216
imp 1553 83
all 1554
imp 1555 83
= 217 5
imp 1557 83
all 1558
imp 1559 83
imp 1560 1533
imp 1556 1561
* 101 51
+ 1563 1
= 1564 17
imp 1565 83
all 1566
imp 1567 83
= 1564 5
imp 1569 83
all 1570
imp 1571 83
imp 97 1572
imp 1568 1573
all 1574
spec 114 52 395
spec 1575 342 1576
spec 1562 342 1577
= 25 17
imp 1579 83
all 1580
imp 1581 83
= 1529 69
imp 1583 83
all 1584
imp 1585 83
imp 967 1586
imp 1582 1587
* 101 17
+ 1589 1
= 1590 137
imp 1591 83
all 1592
imp 1593 83
imp 97 1594
imp 1189 1595
all 1596
spec 146 1 395
spec 145 1 1598
spec 1597 51 1599
spec 1588 1 1600
spec 86 1 395
mp 86 1601 1602
spec 989 1 990
mp 91 1604 1280
subst 172 0 1 395 1036
mp 172 395 1606
intro 1607
mp 987 1605 1608
mp 967 1603 1609
mp 1519 1578 1610
= 342 342
= 233 1
imp 1613 1560
spec 99 342 395
spec 1614 342 1615
refl 342
law 1617
mp 1612 1616 1618
mp 1552 1611 1619
mp 1519 1548 1620
mp 311 395 1621
intro 1622
= 1 342
spec 98 342 1540
subst 792 1 0 395 801
= 1 1001
refl 1001
law 1628
subst 1627 1001 0 1021 1629
subst 1624 0 1 1626 1630
mp 1624 1625 1631
mp 311 395 1632
intro 1633
mp 173 1623 1634
intro 1635
dne 1636
gen 1637
mp 312 1513 1638
intro 1639
+ 271 1
= 1641 272
imp 1642 83
all 1643
imp 1644 83
= 102 271
imp 1646 83
all 1647
imp 1648 83
= 117 404
imp 1650 83
all 1651
imp 1652 83
= 517 5
imp 1654 83
all 1655
imp 1656 83
imp 1657 454
imp 1653 1658
= 411 17
imp 1660 83
all 1661
imp 1662 83
imp 97 415
imp 1663 1664
all 1665
spec 114 17 395
spec 1666 297 1667
spec 1659 298 1668
= 1058 297
spec 1647 216 395
= 1 271
refl 297
law 1673
subst 1672 297 1058 1103 1674
mp 1670 1671 1675
intro 1676
mp 1649 1669 1677
= 298 298
spec 1643 5 395
mp 1679 1680 1105
intro 1681
mp 1645 1678 1682
subst 454 298 1 802 1683
intro 1684
mp 296 1685 1150
mp 110 395 1686
intro 1687
+ 17 233
= 1689 290
= 102 263
imp 1691 83
spec 1692 233 395
spec 843 233 844
mp 1690 1693 1694
intro 1695
subst 454 290 1 1161 1696
mp 110 395 1697
intro 1698
mp 787 1688 1699
intro 1700
dne 1701
intro 1702
gen 1703
gen 1704
gen 1705
mp 307 1640 1706
intro 1707
imp 205 83
= 258 116
imp 1710 83
all 1711
imp 1712 83
spec 170 101 395
imp 454 486
imp 399 1715
imp 97 492
imp 423 1717
all 1718
spec 114 284 395
spec 1719 17 1720
spec 1716 101 1721
mp 262 1722 395
mp 269 1723 395
mp 1713 1714 1724
intro 1725
dne 1726
intro 1727
mp 265 395 1728
= 1078 1
+ 233 242
+ 342 842
= 1732 405
= 1 116
refl 101
law 1735
subst 1734 101 5 395 1736
subst 1005 5 101 1737 1009
= 878 1
+ 17 1063
= 405 1
+ 116 403
+ 1742 101
= 1743 1
+ 17 270
+ 101 1745
+ 116 102
+ 101 117
= 1747 1748
+ 218 8
+ 5 411
= 1750 1751
all 1752
spec 34 101 395
spec 1753 17 1754
spec 1749 270 1755
+ 403 101
+ 116 1757
= 1758 117
+ 1 403
= 1122 1760
spec 15 270 395
spec 1761 17 1762
refl 1081
law 1764
subst 1759 1080 1745 1763 1765
+ 1742 1
+ 116 1122
= 1767 1768
+ 218 5
+ 1770 1
= 1771 1750
all 1772
spec 23 101 395
spec 1773 270 1774
spec 1769 17 1775
subst 1744 1081 1746 1766 1776
subst 1744 1746 1740 1756 1777
= 405 842
spec 1761 101 1762
refl 272
law 1781
subst 1779 271 1063 1780 1782
subst 1741 1064 1740 1778 1783
subst 406 272 1740 1784 1782
+ 403 1372
= 1786 1
+ 101 404
= 1788 102
refl 1113
law 1790
subst 1789 271 1063 1780 1791
+ 403 102
+ 101 1122
= 1793 1794
+ 431 8
+ 431 1
+ 5 1797
= 1796 1798
all 1799
spec 34 270 395
spec 1800 17 1801
spec 1795 101 1802
subst 1787 1113 1740 1792 1803
= 878 1122
+ 1 116
= 117 1806
spec 15 101 395
spec 1807 17 1808
refl 868
law 1810
subst 1805 317 564 1809 1811
subst 1739 1110 1740 1804 1812
subst 1739 1740 272 1785 1813
subst 1733 101 5 1738 1814
= 1078 217
= 1 564
refl 242
law 1818
subst 1817 242 1 395 1819
refl 234
law 1821
subst 1816 1 242 1820 1822
subst 1730 1731 272 1815 1823
= 1 1078
subst 1825 234 116 395 1822
subst 602 234 272 1824 1826
intro 1827
mp 274 1729 1828
intro 1829
intro 1830
+ 17 17
= 318 1832
imp 1833 83
all 1834
imp 1835 83
= 1094 124
imp 1837 83
all 1838
imp 1839 83
imp 1840 121
= 1771 18
imp 1842 83
all 1843
imp 1844 83
imp 1845 1663
all 1846
spec 155 17 395
spec 1847 5 1848
spec 1841 5 1849
= 8 1832
imp 1851 83
all 1852
imp 1853 83
= 364 17
imp 1855 83
all 1856
imp 1857 83
imp 97 1289
imp 1858 1859
+ 5 5
spec 1310 1 1311
spec 1860 1861 1862
= 18 1
spec 1315 1 1316
subst 1314 242 1 395 1131
mp 1864 1865 1866
mp 322 1863 1867
+ 1832 1
= 1869 1832
imp 1870 83
all 1871
imp 1872 83
+ 101 101
= 25 1874
imp 1875 83
all 1876
imp 1877 83
+ 1874 1
= 1879 5
imp 1880 83
all 1881
imp 1882 83
imp 1883 97
imp 1878 1884
spec 113 1861 1536
spec 1885 1861 1886
+ 1066 1
+ 1832 216
= 1888 1889
imp 1890 83
all 1891
imp 1892 83
+ 1874 5
= 19 1894
imp 1895 83
all 1896
imp 1897 83
imp 1898 1878
spec 155 1 395
spec 154 1861 1900
spec 1899 233 1901
= 411 1889
imp 1903 83
all 1904
imp 1905 83
= 1888 218
imp 1907 83
all 1908
imp 1909 83
+ 1745 1
= 1911 417
imp 1912 83
all 1913
imp 1914 83
= 1911 5
imp 1916 83
all 1917
imp 1918 83
imp 443 1919
imp 1915 1920
+ 1861 233
+ 101 403
+ 1923 1
= 1924 17
imp 1925 83
all 1926
imp 1927 83
= 1924 5
imp 1929 83
all 1930
imp 1931 83
imp 97 1932
imp 1928 1933
all 1934
+ 1 233
spec 114 1936 395
spec 1935 116 1937
spec 1921 1922 1938
= 1936 116
= 1066 1
imp 1941 1919
spec 99 1936 395
spec 1942 116 1943
+ 1 216
= 217 1945
spec 15 233 395
spec 1946 1 1947
subst 1825 234 1936 1948 1822
subst 1941 234 116 395 1949
mp 1940 1944 1950
mp 1910 1939 1951
+ 1889 1
= 1953 1889
imp 1954 83
all 1955
imp 1956 83
+ 1874 270
= 439 1958
imp 1959 83
all 1960
imp 1961 83
+ 1958 1
= 1963 5
imp 1964 83
all 1965
imp 1966 83
imp 1967 443
imp 1962 1968
+ 587 1
= 1970 17
imp 1971 83
all 1972
imp 1973 83
= 1970 5
imp 1975 83
all 1976
imp 1977 83
imp 97 1978
imp 1974 1979
all 1980
spec 114 116 395
spec 1981 1922 1982
spec 1969 1922 1983
s 1889
= 224 1985
imp 1986 83
all 1987
imp 1988 83
= 419 6
imp 1990 83
all 1991
imp 1992 83
imp 1993 443
spec 214 116 395
spec 1994 1922 1995
= 224 223
imp 1997 83
all 1998
imp 1999 83
= 419 418
imp 2001 83
all 2002
imp 2003 83
imp 492 492
imp 2004 2005
s 1922
= 593 17
imp 2008 83
all 2009
imp 2010 83
= 593 5
imp 2012 83
all 2013
imp 2014 83
imp 97 2015
imp 2011 2016
all 2017
spec 114 257 395
spec 2018 257 2019
spec 2006 2007 2020
= 257 257
= 223 1
imp 2023 492
spec 99 257 395
spec 2024 257 2025
refl 257
law 2027
mp 2022 2026 2028
mp 2000 2021 2029
+ 225 1
= 2031 1985
imp 2032 83
all 2033
imp 2034 83
+ 545 1
= 2036 5
imp 2037 83
all 2038
imp 2039 83
imp 2040 492
imp 549 2041
* 6 6
spec 2018 2043 2019
spec 2042 2007 2044
mp 229 395 395
intro 2046
intro 2047
mp 231 395 2048
intro 2049
dne 2050
mp 229 2045 2051
= 2043 2007
= 225 1
imp 2054 2040
spec 99 2043 395
spec 2055 2007 2056
+ 5 233
+ 5 2058
+ 51 2059
= 1 1985
= 1985 1
+ 2059 51
+ 17 1058
+ 2064 51
= 2065 1
+ 51 2058
+ 5 2067
+ 17 911
+ 51 25
= 2069 2070
+ 5 102
= 1342 2072
all 2073
spec 34 5 395
spec 2074 51 2075
spec 2071 2058 2076
+ 2058 51
+ 5 2078
+ 1058 51
+ 17 2080
= 2081 25
= 2080 1
+ 51 233
+ 5 2084
spec 2071 233 2076
+ 233 51
+ 5 2087
+ 216 51
+ 17 2089
= 2090 25
spec 1946 51 1947
refl 2088
law 2093
subst 2091 2087 2084 2092 2094
+ 1058 1
+ 17 217
= 2096 2097
spec 1344 233 1345
spec 2098 51 2099
subst 2083 2088 2085 2095 2100
subst 2083 2085 2067 2086 2101
refl 2079
law 2103
subst 2082 2078 2067 2102 2104
+ 2064 1
+ 17 2096
= 2106 2107
spec 1344 2058 1345
spec 2108 51 2109
subst 2066 2079 2068 2105 2110
subst 2066 2068 2060 2077 2111
s 2059
= 1 2065
+ 2059 0
s 2115
+ 2064 0
s 2117
= 2118 174
add0 2059
law 2120
refl 2116
law 2122
subst 2119 2115 2059 2121 2123
addS 2059 0
law 2125
subst 2066 2116 2113 2124 2126
refl 2063
law 2128
subst 2114 2063 2113 2127 2129
= 1985 174
+ 17 25
= 1869 2132
spec 1344 5 1345
spec 2133 233 2134
refl 2007
law 2136
subst 2131 1922 2059 2135 2137
subst 2062 2113 2063 2130 2138
subst 2062 2063 2060 2112 2139
subst 2061 2007 2060 2140 2137
+ 51 5
* 2142 2142
* 832 832
= 2144 1
+ 2142 2058
= 931 2070
+ 2142 1
+ 51 8
= 2148 2149
all 2150
spec 23 51 395
spec 2151 5 2152
spec 2147 2058 2153
* 51 2142
* 5 2142
+ 2155 2156
* 51 832
* 17 832
+ 2158 2159
= 2160 1
+ 2142 2156
+ 832 2159
= 2163 931
= 2159 1
+ 1514 233
+ 1524 216
= 2167 1945
spec 53 5 395
refl 2166
law 2170
subst 2168 1514 5 2169 2171
* 17 911
+ 1524 70
= 2173 2174
* 101 8
* 101 1
+ 137 2177
= 2176 2178
all 2179
spec 74 5 395
spec 2180 51 2181
spec 2175 5 2182
subst 2165 2166 2058 2172 2183
refl 2162
law 2185
subst 2164 2156 2058 2184 2186
+ 1 2159
= 2160 2188
= 2158 1
* 51 51
* 51 5
+ 2191 2192
* 51 17
+ 2191 2194
= 2195 1
+ 51 2192
+ 51 2194
= 2198 911
spec 56 5 395
refl 2197
law 2201
subst 2199 2192 5 2200 2202
+ 1 2194
= 2195 2204
spec 56 51 395
refl 2193
law 2207
subst 2205 2191 51 2206 2208
subst 2196 2197 2142 2203 2209
* 51 911
+ 2191 55
= 2211 2212
* 51 8
+ 2192 55
= 2214 2215
all 2216
spec 74 51 395
spec 2217 51 2218
spec 2213 5 2219
subst 2190 2193 2142 2210 2220
refl 2157
law 2222
subst 2189 2155 2142 2221 2223
subst 2161 2162 2146 2187 2224
* 832 1
+ 55 70
= 2226 2227
* 2142 1
+ 55 59
= 2229 2230
all 2231
spec 80 51 395
spec 2232 5 2233
spec 2228 2142 2234
subst 2145 2157 2146 2225 2235
subst 2145 2146 2060 2154 2236
* 2142 6
* 832 157
= 2239 2226
= 157 1
+ 5 51
= 25 42
spec 15 5 395
spec 2243 51 2244
= 1 841
= 841 1
+ 5 0
s 2248
= 850 174
add0 5
law 2251
refl 2249
law 2253
subst 2250 2248 5 2252 2254
addS 5 0
law 2256
subst 2247 2249 6 2255 2257
refl 2242
law 2259
subst 2246 2242 6 2258 2260
subst 2241 2242 2142 2245 2261
refl 2238
law 2263
subst 2240 6 2142 2262 2264
* 1 157
= 225 2266
refl 2043
law 2268
subst 2267 6 2142 2262 2269
subst 2054 2238 2143 2265 2270
subst 2054 2143 2060 2237 2271
subst 2054 2060 2007 2141 2272
mp 2053 2057 2273
mp 2035 2052 2274
mp 1989 2030 2275
mp 1989 1996 2276
mp 1906 1984 2277
= 1922 1922
= 1889 1
imp 2280 1967
spec 99 1922 395
spec 2281 1922 2282
refl 1922
law 2284
mp 2279 2283 2285
mp 1957 2278 2286
mp 1906 1952 2287
mp 1893 1902 2288
mp 1854 1887 2289
= 1861 1861
= 1832 1
imp 2292 1883
spec 99 1861 395
spec 2293 1861 2294
refl 1861
law 2296
mp 2291 2295 2297
mp 1873 2290 2298
mp 1854 1868 2299
mp 1836 1850 2300
subst 454 5 101 1737 2301
mp 269 1831 2302
intro 2303
mp 243 395 395
intro 2305
intro 2306
mp 245 395 2307
intro 2308
dne 2309
mp 243 2304 2310
intro 2311
mp 241 395 395
intro 2313
intro 2314
mp 245 395 2315
intro 2316
dne 2317
mp 241 2312 2318
intro 2319
mp 97 395 395
mp 246 2320 2321
intro 2322
spec 211 1 395
spec 210 5 2324
mp 1709 2325 395
mp 97 2323 2326
mp 277 395 2327
intro 2328
= 343 400
subst 997 17 5 395 999
subst 1005 5 17 2331 1009
= 540 400
subst 1734 101 1 395 1736
subst 792 1 101 2334 801
refl 263
law 2336
subst 2333 101 1 2335 2337
subst 2330 17 5 2332 2338
subst 602 234 263 2339 1826
intro 2340
mp 265 395 2341
mp 274 2342 1728
intro 2343
intro 2344
subst 556 1 101 2334 395
subst 486 5 17 2331 2346
mp 262 2345 2347
intro 2348
mp 37 395 395
intro 2350
intro 2351
mp 238 395 2352
intro 2353
dne 2354
mp 37 2349 2355
intro 2356
mp 236 395 395
intro 2358
intro 2359
mp 238 395 2360
intro 2361
dne 2362
mp 236 2357 2363
intro 2364
mp 205 395 395
mp 239 2365 2366
mp 277 395 2367
intro 2368
mp 1709 2329 2369
intro 2370
dne 2371
intro 2372
mp 247 395 395
intro 2374
intro 2375
mp 249 395 2376
intro 2377
dne 2378
mp 247 2373 2379
intro 2380
mp 240 395 395
intro 2382
intro 2383
mp 249 395 2384
intro 2385
dne 2386
mp 240 2381 2387
intro 2388
mp 250 395 395
intro 2390
intro 2391
mp 252 395 2392
intro 2393
dne 2394
mp 250 2389 2395
intro 2396
mp 235 395 395
intro 2398
intro 2399
mp 252 395 2400
intro 2401
dne 2402
mp 235 2397 2403
intro 2404
mp 253 395 395
intro 2406
intro 2407
mp 255 395 2408
intro 2409
dne 2410
mp 253 2405 2411
intro 2412
mp 232 395 395
intro 2414
intro 2415
mp 255 395 2416
intro 2417
dne 2418
mp 232 2413 2419
intro 2420
mp 256 2421 395
intro 2422
gen 2423
gen 2424
gen 2425
gen 2426
gen 2427
mp 283 1708 2428
intro 2429
+ 841 1
= 2431 2242
imp 2432 83
all 2433
imp 2434 83
= 1094 18
imp 2436 83
all 2437
imp 2438 83
imp 2439 1490
all 2440
spec 155 5 395
spec 2441 1 2442
spec 153 51 2443
= 158 2242
imp 2445 83
all 2446
imp 2447 83
= 2431 157
imp 2449 83
all 2450
imp 2451 83
+ 846 1
= 2453 284
imp 2454 83
all 2455
imp 2456 83
= 2453 5
imp 2458 83
all 2459
imp 2460 83
imp 336 2461
imp 2457 2462
+ 1 51
+ 116 51
+ 2465 1
= 2466 17
imp 2467 83
all 2468
imp 2469 83
= 2466 5
imp 2471 83
all 2472
imp 2473 83
imp 97 2474
imp 2470 2475
all 2476
spec 114 2242 395
spec 2477 6 2478
spec 2463 2464 2479
= 2242 6
imp 2247 2461
spec 99 2242 395
spec 2482 6 2483
= 1 157
refl 6
law 2486
subst 2485 6 2142 2262 2487
subst 2247 2142 6 2488 2245
mp 2481 2484 2489
mp 2452 2480 2490
= 7 2242
imp 2492 83
all 2493
imp 2494 83
= 285 157
imp 2496 83
all 2497
imp 2498 83
imp 193 336
imp 2499 2500
imp 97 791
imp 750 2502
all 2503
spec 114 6 395
spec 2504 174 2505
spec 2501 2464 2506
mp 162 2507 395
= 174 2464
= 6 1
imp 2510 193
spec 99 174 395
spec 2511 2464 2512
= 1 2242
spec 15 1 395
spec 14 51 2515
refl 2464
law 2517
subst 2514 2464 911 2516 2518
= 2242 1
s 1016
= 2249 174
add0 1
law 2523
refl 2521
law 2525
subst 2522 1016 1 2524 2526
addS 1 0
law 2528
subst 2520 2521 174 2527 2529
subst 2514 2464 174 2530 2518
subst 2510 2464 911 2516 2531
subst 2510 911 2464 2519 2532
mp 2509 2513 2533
mp 2495 2508 2534
mp 2448 2491 2535
mp 2435 2444 2536
intro 2537
gen 2538
gen 2539
mp 215 2430 2540
intro 2541
imp 185 83
spec 207 1 395
spec 206 5 2544
mp 2543 2545 395
mp 193 395 2546
intro 2547
dne 2548
intro 2549
gen 2550
gen 2551
mp 212 2542 2552
intro 2553
imp 792 83
spec 196 1 395
spec 195 5 2556
imp 110 83
= 8 101
imp 2559 83
all 2560
imp 2561 83
imp 2558 2562
spec 187 5 395
spec 2563 1 2564
mp 181 2565 395
mp 185 2557 2566
= 17 1
imp 2568 110
spec 99 5 395
spec 2569 1 2570
subst 792 1 5 395 801
mp 93 2571 2572
mp 97 395 2573
intro 2574
mp 2555 2567 2575
intro 2576
gen 2577
gen 2578
mp 208 2554 2579
intro 2580
= 158 17
imp 2582 83
all 2583
imp 2584 83
spec 170 5 395
imp 97 336
imp 289 2587
spec 2504 1 2505
spec 2588 5 2589
imp 2568 83
imp 2591 336
imp 110 2592
spec 196 5 395
spec 2593 1 2594
mp 97 2595 395
mp 189 2596 395
mp 193 2590 2597
mp 185 2598 395
mp 2585 2586 2599
intro 2600
dne 2601
intro 2602
intro 2603
gen 2604
gen 2605
mp 201 2581 2606
intro 2607
spec 179 1 395
mp 173 2609 395
spec 260 1 395
+ 257 5
= 2612 1
= 1 122
refl 124
law 2615
subst 2614 124 17 395 2616
subst 997 17 124 2617 999
= 2612 117
subst 1005 5 174 395 1009
+ 51 842
+ 101 174
+ 116 6
= 1 2623
= 2623 1
+ 101 911
+ 116 2142
= 2627 1
+ 51 102
+ 51 1093
= 2630 911
spec 1807 1 1808
refl 2629
law 2633
subst 2631 102 842 2632 2634
+ 116 911
+ 51 117
= 2636 2637
spec 1753 51 1754
spec 2638 1 2639
subst 2628 2629 2621 2635 2640
= 2623 117
refl 2622
law 2643
subst 2642 174 911 2532 2644
subst 2625 2626 2621 2641 2645
subst 2624 2622 2621 2646 2644
+ 813 5
= 2648 1
= 818 2637
spec 2151 101 2152
spec 2650 1 2651
subst 2649 2629 2621 2635 2652
= 2612 13
= 257 1
spec 1807 51 1808
= 1 2465
= 2465 1
+ 116 0
s 2659
= 2660 174
add0 101
law 2662
refl 852
law 2664
subst 2661 851 101 2663 2665
addS 101 0
law 2667
subst 2658 852 284 2666 2668
refl 846
law 2670
subst 2657 846 284 2669 2671
subst 2655 846 803 2656 2672
refl 285
law 2674
subst 2654 284 803 2673 2675
subst 2613 804 2621 2653 2676
subst 2613 2621 2622 2647 2677
subst 2619 174 5 2620 2678
subst 2613 124 17 2618 2679
mp 286 2611 2680
intro 2681
mp 262 395 2682
intro 2683
gen 2684
mp 177 2610 2685
intro 2686
dne 2687
mp 289 395 2688
intro 2689
= 101 102
= 1 851
refl 849
law 2693
subst 2692 849 17 855 2694
subst 2691 0 1 1626 2695
subst 236 25 5 395 2696
mp 37 395 2697
intro 2698
dne 2699
mp 289 395 2700
intro 2701
mp 173 2690 2702
intro 2703
dne 2704
mp 289 395 2705
intro 2706
gen 2707
mp 96 395 2708
intro 2709
dne 2710
intro 2711
intro 2712
gen 2713
gen 2714
mp 197 2608 2715
intro 2716
= 8 157
imp 2718 83
all 2719
imp 2720 83
imp 209 2721
all 2722
imp 187 2723
all 2724
imp 91 83
imp 2726 330
all 2727
ind 187
mp 91 395 1280
intro 2730
dne 2731
intro 2732
gen 2733
mp 2728 2729 2734
= 25 284
imp 2736 83
all 2737
imp 2738 83
= 8 257
imp 2740 83
all 2741
imp 2742 83
spec 164 1 395
spec 163 17 2744
imp 454 83
imp 2746 1146
spec 2747 1 395
= 258 6
imp 2749 83
all 2750
imp 2751 83
imp 454 2752
spec 164 17 395
spec 2753 1 2754
mp 110 2755 395
subst 791 174 5 2620 2756
mp 289 395 2757
intro 2758
mp 2558 2748 2759
mp 2562 2745 2760
subst 2743 174 5 2620 2761
mp 2739 395 2762
intro 2763
gen 2764
mp 177 2610 2765
intro 2766
dne 2767
mp 2721 395 2768
intro 2769
= 8 284
imp 2771 83
all 2772
imp 2773 83
spec 91 6 395
subst 2774 0 1 1626 2775
mp 2721 395 2776
intro 2777
mp 173 2770 2778
intro 2779
dne 2780
intro 2781
gen 2782
intro 2783
gen 2784
mp 2725 2735 2785
mp 188 2717 2786
intro 2787
= 174 0
imp 2789 83
= 6 174
imp 2791 83
all 2792
imp 2793 83
imp 2790 2794
imp 179 2795
all 2796
= 0 0
imp 2798 83
= 0 174
imp 2800 83
all 2801
imp 2802 83
imp 2799 2803
ind 179
mp 2798 395 1036
intro 2806
dne 2807
intro 2808
mp 2804 2805 2809
= 174 174
spec 2792 1 395
refl 174
law 2813
mp 2811 2812 2814
intro 2815
intro 2816
intro 2817
gen 2818
mp 2797 2810 2819
mp 180 2788 2820
intro 2821
nz 1
law 2823
+ 5 174
= 2825 2248
+ 1 6
= 2827 1016
= 6 0
imp 2828 2829
+ 1 157
= 2831 13
= 157 5
imp 2832 2833
all 2834
spec 46 174 395
spec 2835 0 2836
spec 2830 5 2837
+ 17 6
= 2839 1
+ 157 5
= 2841 1
= 1 849
refl 2248
law 2844
subst 2843 2248 5 2252 2845
subst 2842 5 2248 2846 395
+ 51 13
= 1 2841
+ 832 5
= 2850 1
+ 51 18
= 2852 911
spec 2243 1 2244
refl 2149
law 2855
subst 2853 8 13 2854 2856
spec 2147 1 2153
subst 2851 2149 2848 2857 2858
= 2841 13
refl 7
law 2861
subst 2860 6 2142 2262 2862
subst 2842 2148 2848 2859 2863
subst 2849 7 2848 2864 2862
+ 5 911
+ 17 2142
= 2867 1
spec 2071 1 2076
subst 2868 2149 2848 2857 2869
= 2839 25
refl 2825
law 2872
subst 2871 174 911 2532 2873
subst 2840 2866 2848 2870 2874
subst 2840 2848 7 2865 2875
subst 2840 7 2248 2847 2876
mp 2826 2838 2877
mp 2789 2824 2878
mp 83 395 2879
intro 2880
gen 2881
mp 168 395 2882
intro 2883
dne 2884
intro 2885
gen 2886
mp 171 2822 2887
intro 2888
spec 2497 1 395
+ 284 5
= 2891 174
= 1 124
refl 25
law 2894
subst 2893 25 5 395 2895
subst 1005 5 25 2896 1009
= 2891 1
+ 51 42
s 25
s 124
= 1 2901
= 2901 1
+ 42 51
+ 5 101
+ 2905 51
= 2906 1
+ 1 832
= 2866 2149
spec 34 1 395
spec 33 51 2910
spec 2909 17 2911
+ 1 841
+ 5 846
= 2914 8
refl 2913
law 2916
subst 2915 841 832 845 2917
+ 2905 1
= 2919 2072
spec 23 1 395
spec 22 17 2921
spec 2920 51 2922
subst 2907 2913 2908 2918 2923
subst 2907 2908 2899 2912 2924
s 42
= 1 2906
+ 42 0
s 2928
+ 2905 0
s 2930
= 2931 174
add0 42
law 2933
refl 2929
law 2935
subst 2932 2928 42 2934 2936
addS 42 0
law 2938
subst 2907 2929 2926 2937 2939
refl 2904
law 2941
subst 2927 2904 2926 2940 2942
= 2901 174
spec 843 1 844
refl 2900
law 2946
subst 2944 25 42 2945 2947
subst 2903 2926 2904 2943 2948
subst 2903 2904 2899 2925 2949
subst 2902 2900 2899 2950 2947
+ 803 5
= 2952 1
+ 51 124
= 2954 911
refl 2070
law 2956
subst 2955 25 42 2945 2957
= 804 2629
spec 2151 17 2152
spec 2959 1 2960
subst 2953 2070 2899 2958 2961
= 2891 13
refl 158
law 2964
subst 2963 157 832 865 2965
subst 2898 931 2899 2962 2966
subst 2898 2899 2900 2951 2967
subst 2892 25 5 2897 2968
mp 159 2890 2969
intro 2970
mp 2499 395 2971
intro 2972
gen 2973
mp 96 395 2974
intro 2975
dne 2976
intro 2977
gen 2978
gen 2979
mp 165 2889 2980
intro 2981
spec 119 1 395
+ 102 5
= 2984 18
= 1094 102
= 1093 101
imp 2986 2987
= 1434 8
= 1433 5
imp 2989 2990
all 2991
spec 40 102 395
spec 2992 17 2993
spec 2988 5 2994
+ 1093 17
= 2996 1
+ 1 2905
+ 122 5
= 1 2999
= 2999 1
+ 17 116
+ 3002 5
= 3003 1
+ 5 842
spec 2074 1 2075
spec 32 101 3006
+ 17 1093
= 3008 25
refl 2072
law 3010
subst 3009 102 842 2632 3011
+ 3002 1
+ 17 117
= 3013 3014
spec 1344 101 1345
spec 3015 1 3016
subst 3004 2072 3005 3012 3017
subst 3004 3005 2998 3007 3018
= 2999 13
spec 1807 5 1808
refl 148
law 3022
subst 3020 124 2905 3021 3023
subst 3001 2919 2998 3019 3024
subst 3000 148 2998 3025 3023
+ 842 5
+ 609 17
= 3028 1
+ 1 124
+ 5 122
= 3031 8
refl 3030
law 3033
subst 3032 124 2905 3021 3034
+ 609 1
= 3036 1072
spec 22 101 2921
spec 3037 5 3038
subst 3029 3030 2998 3035 3039
= 2996 42
refl 2984
law 3042
subst 3041 102 842 2632 3043
subst 2997 3027 2998 3040 3044
subst 2997 2998 148 3026 3045
subst 2997 148 18 395 3046
mp 2985 2995 3047
mp 103 2983 3048
intro 3049
mp 121 395 3050
intro 3051
gen 3052
mp 151 395 3053
intro 3054
dne 3055
intro 3056
gen 3057
gen 3058
gen 3059
mp 156 2982 3060
intro 3061
* 218 101
+ 3063 1
= 3064 135
imp 3065 83
all 3066
imp 3067 83
* 417 116
+ 3069 1
= 3070 3063
imp 3071 83
all 3072
imp 3073 83
* 5 101
* 116 1
+ 3075 3076
+ 3063 3077
= 3078 135
spec 3072 3077 395
* 17 116
+ 3081 64
+ 3069 3082
* 1 101
= 3083 3084
= 1 218
= 1 470
refl 1770
law 3088
subst 3087 1770 116 395 3089
refl 116
law 3091
subst 3086 116 1770 3090 3092
* 470 5
+ 3081 3094
+ 3069 3095
* 470 1
= 3096 3097
= 1 1093
refl 102
law 3100
subst 3099 102 17 395 3101
subst 997 17 102 3102 999
= 3096 1
* 1 218
* 101 218
+ 3075 3106
+ 3105 3107
+ 64 3108
* 1770 102
* 470 1093
= 1 3111
= 3111 1
+ 5 218
* 3114 842
+ 17 417
* 3116 609
= 3117 1
+ 64 3075
+ 3105 3106
+ 3119 3120
* 5 17
+ 3122 3081
* 5 417
* 116 417
+ 3124 3125
+ 3123 3126
= 3127 1
+ 3075 3120
+ 64 3129
+ 3081 3126
+ 3122 3131
+ 3122 1
= 3132 3133
+ 3124 1
+ 3081 3135
+ 3081 1
+ 3124 3137
= 3136 3138
+ 3106 8
+ 3106 1
+ 5 3141
= 3140 3142
all 3143
spec 34 3075 395
spec 3144 3105 3145
spec 3139 3106 3146
refl 3130
law 3148
subst 3134 3129 3108 3147 3149
+ 3123 1
+ 3122 3137
= 3151 3152
* 17 101
+ 3154 5
+ 3155 1
+ 3154 8
= 3156 3157
all 3158
spec 23 64 395
spec 3159 3075 3160
spec 3153 3120 3161
subst 3128 3130 3109 3150 3162
* 5 842
* 218 842
+ 3164 3165
* 17 609
* 417 609
+ 3167 3168
= 3169 1
+ 3119 3165
+ 3123 3168
= 3172 3151
= 3168 1
* 218 1
+ 3175 3063
* 417 5
+ 3177 3069
= 3178 1
+ 3105 3063
+ 3124 3069
= 3181 3135
* 417 1
* 1 417
= 3183 3184
spec 66 218 395
spec 3185 101 3186
refl 3180
law 3188
subst 3182 3063 3106 3187 3189
+ 1 3069
= 3178 3191
spec 3185 1 3186
refl 3176
law 3194
subst 3192 3175 3105 3193 3195
subst 3179 3180 3120 3190 3196
* 417 8
+ 3177 3183
= 3198 3199
* 587 8
* 587 5
* 587 1
+ 3202 3203
= 3201 3204
all 3205
spec 74 218 395
spec 3206 1 3207
spec 3200 101 3208
subst 3174 3176 3120 3197 3209
refl 3171
law 3211
subst 3173 3165 3120 3210 3212
+ 1 3168
= 3169 3214
= 3167 1
+ 59 3075
+ 69 3081
+ 1 3081
= 3218 3219
* 1 17
= 70 3221
spec 66 5 395
spec 3222 1 3223
refl 3217
law 3225
subst 3220 59 64 3224 3226
spec 2180 1 2181
spec 72 101 3228
subst 3216 3217 3119 3227 3229
refl 3166
law 3231
subst 3215 3164 3119 3230 3232
subst 3170 3171 3121 3213 3233
* 3116 1
+ 70 3183
= 3235 3236
* 124 1
+ 2177 59
= 3238 3239
all 3240
spec 80 5 395
spec 3241 218 3242
spec 3237 842 3243
subst 3118 3166 3121 3234 3244
subst 3118 3121 3109 3163 3245
* 3114 102
* 3116 1093
= 3248 3235
refl 3247
law 3250
subst 3249 102 842 2632 3251
* 1 1093
= 3111 3253
+ 1 417
= 439 3255
spec 15 218 395
spec 3256 5 3257
refl 3110
law 3259
subst 3254 1770 3114 3258 3260
subst 3113 3247 3115 3252 3261
subst 3113 3115 3109 3246 3262
subst 3112 3110 3109 3263 3260
+ 3105 3075
+ 64 3265
+ 3106 3266
+ 3124 3081
+ 3122 3268
+ 3125 3269
= 3270 1
+ 3106 3265
+ 64 3272
+ 3125 3268
+ 3122 3274
= 3275 3133
= 3274 1
+ 3106 3075
+ 3105 3278
+ 3125 3081
+ 3124 3280
= 3281 3135
+ 3125 1
+ 1 3125
= 3283 3284
spec 15 3106 395
spec 3285 3075 3286
refl 3279
law 3288
subst 3282 3278 3107 3287 3289
+ 3125 3135
+ 3124 3283
= 3291 3292
* 218 587
+ 3294 8
+ 3294 1
+ 5 3296
= 3295 3297
all 3298
spec 34 3106 395
spec 3299 3105 3300
spec 3293 3075 3301
subst 3277 3279 3108 3290 3302
refl 3273
law 3304
subst 3276 3272 3108 3303 3305
+ 3125 3133
+ 3122 3283
= 3307 3308
spec 3299 64 3300
spec 3309 3265 3310
subst 3271 3273 3109 3306 3311
* 1770 1
+ 3075 3313
+ 3106 3314
+ 3125 3095
= 3316 3283
= 3095 1
+ 64 3105
+ 3075 3319
+ 3122 3124
+ 3081 3321
= 3322 1
+ 3075 3105
+ 64 3324
+ 3081 3124
+ 3122 3326
= 3327 3133
= 3137 3219
spec 15 3075 395
spec 3329 3105 3330
refl 3325
law 3332
subst 3328 3324 3265 3331 3333
+ 3081 3133
= 3335 3152
spec 3144 64 3145
spec 3336 3105 3337
subst 3323 3325 3266 3334 3338
= 3095 3137
= 3094 1
* 3114 1
* 3116 5
= 3343 1
+ 59 3175
+ 69 3177
= 3346 1
+ 64 3175
+ 3122 3177
= 3349 3133
refl 3348
law 3351
subst 3350 3175 3105 3193 3352
+ 1 3177
= 3346 3354
refl 3345
law 3356
subst 3355 59 64 3224 3357
subst 3347 3348 3319 3353 3358
spec 3237 1 3243
subst 3344 3345 3319 3359 3360
= 3094 64
refl 3313
law 3363
subst 3362 1770 3114 3258 3364
subst 3341 3342 3319 3361 3365
refl 3314
law 3367
subst 3340 3313 3319 3366 3368
subst 3318 3320 3266 3339 3369
refl 3315
law 3371
subst 3317 3314 3266 3370 3372
+ 1 3095
= 3096 3374
+ 3063 3314
refl 3376
law 3377
subst 3375 3063 3106 3187 3378
subst 3104 3315 3267 3373 3379
subst 3104 3267 3109 3312 3380
subst 3104 3109 3110 3264 3381
subst 3098 102 17 3103 3382
subst 3085 1770 116 3093 3383
mp 3079 3080 3384
intro 3385
mp 3074 395 3386
intro 3387
gen 3388
mp 105 395 3389
intro 3390
dne 3391
mp 3068 395 3392
intro 3393
gen 3394
mp 120 395 3395
intro 3396
dne 3397
intro 3398
intro 3399
gen 3400
gen 3401
gen 3402
gen 3403
mp 147 3062 3404
intro 3405
+ 218 101
+ 3407 1
= 3408 122
imp 3409 83
all 3410
imp 3411 83
+ 417 116
+ 3413 1
= 3414 3407
imp 3415 83
all 3416
imp 3417 83
+ 3407 8
= 3419 122
spec 3416 8 395
+ 3413 18
= 3422 842
= 3422 471
= 3422 1
+ 101 218
+ 5 3426
+ 1 3427
+ 1770 102
+ 470 1093
= 1 3430
= 3430 1
+ 3114 842
+ 3116 609
= 3434 1
+ 1 3426
+ 5 3436
spec 32 3426 3006
+ 218 842
+ 5 3439
+ 417 609
+ 17 3441
= 3442 25
= 3441 1
+ 1 3407
+ 5 3413
= 3446 8
spec 3256 101 3257
refl 3445
law 3449
subst 3447 3407 3426 3448 3450
+ 417 8
+ 5 439
= 3452 3453
+ 587 8
+ 5 1970
= 3455 3456
all 3457
spec 34 218 395
spec 3458 1 3459
spec 3454 101 3460
subst 3444 3445 3436 3451 3461
refl 3440
law 3463
subst 3443 3439 3436 3462 3464
+ 3116 1
+ 17 439
= 3466 3467
spec 1344 218 1345
spec 3468 842 3469
subst 3435 3440 3437 3465 3470
subst 3435 3437 3428 3438 3471
+ 3114 102
+ 3116 1093
= 3474 3466
refl 3473
law 3476
subst 3475 102 842 2632 3477
+ 1 1093
= 3430 3479
refl 3429
law 3481
subst 3480 1770 3114 3258 3482
subst 3432 3473 3433 3478 3483
subst 3432 3433 3428 3472 3484
subst 3431 3429 3428 3485 3482
+ 3426 13
+ 116 417
+ 3488 242
= 3489 1
+ 1 3114
+ 101 3491
+ 5 3116
+ 116 3493
= 3494 1
+ 101 3114
+ 1 3496
+ 116 3116
+ 5 3498
= 3499 8
+ 116 25
= 3501 3014
spec 1753 5 1754
spec 3502 218 3503
refl 3497
law 3505
subst 3500 3496 3427 3504 3506
spec 1753 1 1754
spec 1073 3114 3508
subst 3495 3497 3428 3507 3509
+ 218 13
+ 101 3511
+ 417 242
+ 116 3513
= 3514 117
= 3513 1
+ 1 1770
+ 5 470
= 3518 8
refl 3517
law 3520
subst 3519 1770 3114 3258 3521
spec 3454 5 3460
subst 3516 3517 3491 3522 3523
refl 3512
law 3525
subst 3515 3511 3491 3524 3526
+ 3488 1
+ 116 439
= 3528 3529
spec 1773 218 1774
spec 3530 13 3531
subst 3490 3512 3492 3527 3532
subst 3490 3492 3428 3510 3533
+ 3426 8
+ 3488 18
= 3536 3528
refl 3535
law 3538
subst 3537 8 13 2854 3539
+ 1 18
= 3422 3541
refl 3419
law 3543
subst 3542 3407 3426 3448 3544
subst 3425 3535 3487 3540 3545
subst 3425 3487 3428 3534 3546
subst 3425 3428 3429 3486 3547
subst 3424 102 17 3103 3548
subst 3423 1770 116 3093 3549
mp 3420 3421 3550
intro 3551
mp 3418 395 3552
intro 3553
gen 3554
mp 105 395 3555
intro 3556
dne 3557
mp 3412 395 3558
intro 3559
gen 3560
mp 120 395 3561
intro 3562
dne 3563
intro 3564
intro 3565
gen 3566
gen 3567
gen 3568
gen 3569
mp 134 3406 3570
intro 3571
= 1071 17
spec 1430 8 395
+ 218 18
= 3575 1
= 3575 13
= 1 1433
refl 1093
law 3579
subst 3578 1093 101 395 3580
subst 1734 101 1093 3581 1736
+ 1 609
+ 1433 5
= 1 3584
= 3584 1
+ 17 218
+ 3587 5
= 3588 1
+ 5 1806
spec 32 116 3006
+ 17 1770
= 3592 25
+ 1 218
= 411 3594
spec 15 116 395
spec 3595 1 3596
refl 1072
law 3598
subst 3593 117 1806 3597 3599
+ 3587 1
+ 17 411
= 3601 3602
spec 1344 116 1345
spec 3603 1 3604
subst 3589 1072 3590 3600 3605
subst 3589 3590 3583 3591 3606
= 3584 13
spec 3595 5 3596
refl 1094
law 3610
subst 3608 1093 609 3609 3611
subst 3586 3036 3583 3607 3612
subst 3585 1094 3583 3613 3611
+ 116 13
+ 218 242
= 3616 1
+ 5 1433
= 3618 8
refl 3479
law 3620
subst 3619 1093 609 3609 3621
all 3454
spec 34 116 395
spec 3623 1 3624
spec 1752 5 3625
subst 3617 3479 3583 3622 3626
= 3575 411
refl 1071
law 3629
subst 3628 8 13 2854 3630
subst 3576 3615 3583 3627 3631
subst 3576 3583 1094 3614 3632
subst 3577 1093 101 3582 3633
subst 3576 102 17 3103 3634
mp 3573 3574 3635
intro 3636
mp 1432 395 3637
intro 3638
gen 3639
mp 105 395 3640
intro 3641
dne 3642
mp 1490 395 3643
intro 3644
gen 3645
mp 105 395 3646
intro 3647
dne 3648
intro 3649
intro 3650
gen 3651
gen 3652
gen 3653
mp 115 3572 3654
intro 3655
= 2248 1
spec 95 0 395
= 849 1
subst 3659 5 1 395 2252
mp 3657 3658 3660
intro 3661
intro 3662
gen 3663
gen 3664
mp 100 3656 3665
intro 3666
spec 89 1 395
spec 3 1 395
mp 3 3668 3669
intro 3670
gen 3671
mp 92 3667 3672
intro 3673
= 1016 1
spec 84 0 395
mp 3675 3676 2524
intro 3677
gen 3678
mp 87 3674 3679
intro 3680
* 317 5
= 3682 1
* 1 18
* 5 317
= 3685 1
+ 3221 64
+ 3075 3122
= 3688 1
+ 70 64
+ 137 3122
+ 137 1
= 3691 3692
spec 66 1 395
spec 65 5 3694
refl 3690
law 3696
subst 3693 64 59 3695 3697
+ 1 3122
= 3688 3699
spec 65 17 3694
refl 3687
law 3702
subst 3700 3221 70 3701 3703
subst 3689 3690 77 3698 3704
* 5 102
+ 3075 59
= 3706 3707
spec 74 1 395
spec 73 17 3709
spec 3708 5 3710
subst 3686 3687 77 3705 3711
* 317 1
* 1 317
= 3713 3714
spec 66 18 395
spec 3715 1 3716
subst 3683 3684 77 3712 3717
gen 3718
gen 3719
gen 3720
mp 81 3681 3721
intro 3722
* 17 2825
* 17 174
+ 69 3725
= 3724 3726
imp 72 3727
all 3728
* 5 1016
* 5 0
+ 59 3731
= 3730 3732
ind 72
* 17 2248
= 3735 1
= 69 1
+ 59 0
+ 69 0
+ 69 1
= 3739 3740
* 17 0
= 1 3742
mul0 5
law 3744
refl 3731
law 3746
subst 3743 3731 0 3745 3747
refl 3738
law 3749
subst 3741 0 3731 3748 3750
= 1 3739
add0 59
law 3753
subst 3752 3738 59 3754 3750
subst 3737 3738 3732 3751 3755
= 3735 70
refl 3730
law 3758
subst 3757 1016 1 2524 3759
subst 3736 59 3732 3756 3760
mp 3733 3734 3761
* 101 2839
= 3763 1
* 17 9
s 18
* 101 3766
= 3767 1
+ 68 17
* 101 18
+ 3770 101
= 3771 1
+ 71 17
+ 1589 137
+ 3774 101
= 3775 1
+ 70 17
+ 69 3777
+ 137 101
+ 1589 3779
= 3780 1590
* 101 6
= 1 3782
mulS 17 1
law 3784
refl 3725
law 3786
subst 3783 3725 3777 3785 3787
refl 3778
law 3789
subst 3781 3777 3725 3788 3790
+ 3774 1
+ 1589 3692
= 3792 3793
* 116 101
+ 3795 5
+ 3796 1
+ 3795 8
= 3797 3798
all 3799
spec 23 69 395
spec 3800 70 3801
spec 3794 17 3802
subst 3776 3778 3726 3791 3803
= 3771 842
refl 3769
law 3806
subst 3805 68 71 395 3807
subst 3772 3773 3726 3804 3808
mulS 17 8
law 3810
subst 3768 3769 3726 3809 3811
= 3763 2177
addS 5 1
law 3814
refl 3724
law 3816
subst 3813 2825 9 3815 3817
subst 3764 3765 3726 3812 3818
intro 3819
gen 3820
mp 3729 3762 3821
gen 3822
gen 3823
mp 75 3723 3824
intro 3825
* 5 174
* 174 5
= 3827 3828
imp 65 3829
all 3830
* 1 0
= 3832 48
ind 65
= 3731 1
* 0 5
= 1 3836
spec 49 1 395
refl 48
law 3839
subst 3837 48 0 3838 3840
mul0 1
law 3842
subst 3835 0 48 3841 3843
mp 3833 3834 3844
* 17 6
= 3846 1
+ 59 5
+ 69 17
= 3849 1
+ 64 5
* 6 17
= 1 3852
spec 62 1 395
spec 61 5 3854
refl 3828
law 3856
subst 3853 3828 3851 3855 3857
= 3849 42
refl 3848
law 3860
subst 3859 59 64 395 3861
subst 3850 3851 3828 3858 3862
mulS 5 1
law 3864
subst 3847 3848 3828 3863 3865
intro 3866
gen 3867
mp 3831 3845 3868
gen 3869
mp 67 3826 3870
intro 3871
* 6 174
+ 3827 174
= 3873 3874
imp 61 3875
all 3876
* 174 0
+ 3832 0
= 3878 3879
ind 61
* 6 0
= 3882 1
+ 3731 0
= 1 3884
add0 3832
law 3886
refl 3879
law 3888
subst 3885 3879 3832 3887 3889
= 1 3731
refl 3832
law 3892
subst 3891 3832 0 3843 3893
subst 986 3832 3879 3890 3894
mul0 174
law 3896
subst 3883 0 3879 3895 3897
mp 3880 3881 3898
* 157 6
= 3900 1
+ 58 6
* 157 5
+ 3903 157
= 3904 1
+ 60 6
+ 69 5
+ 3907 157
= 3908 1
+ 60 5
s 3910
+ 3907 17
s 3912
= 3913 1
+ 3848 1
s 3915
+ 3849 5
s 3917
= 3918 1
+ 3848 174
+ 3849 6
= 3921 2827
= 1 3846
refl 3827
law 3924
subst 3923 3827 3848 3865 3925
refl 3920
law 3927
subst 3922 3848 3827 3926 3928
= 1 3921
addS 3848 1
law 3931
subst 3930 3920 3916 3932 3928
subst 3919 3920 3874 3929 3933
= 3913 174
+ 3907 1
+ 3740 5
= 3936 3937
+ 1589 5
+ 3939 1
+ 1590 5
= 3940 3941
all 3942
spec 29 59 395
spec 3943 1 3944
spec 3938 5 3945
refl 3911
law 3947
subst 3935 3910 3915 3946 3948
subst 3914 3916 3874 3934 3949
addS 60 5
law 3951
subst 3909 3911 3874 3950 3952
= 3904 2831
refl 3902
law 3955
subst 3954 58 60 395 3956
subst 3905 3906 3874 3953 3957
mulS 6 1
law 3959
subst 3901 3902 3874 3958 3960
intro 3961
gen 3962
mp 3877 3899 3963
gen 3964
mp 63 3872 3965
intro 3966
* 51 174
= 3968 174
imp 56 3969
all 3970
* 51 0
= 3972 0
ind 56
mul0 51
law 3975
mp 3973 3974 3976
* 51 6
= 3978 1
+ 55 51
+ 2192 51
= 3981 1
+ 55 0
s 3983
+ 2192 0
s 3985
= 3986 1
s 55
s 2192
= 3989 174
refl 3988
law 3991
subst 3990 55 1 395 3992
= 3986 174
add0 55
law 3995
refl 3984
law 3997
subst 3994 3983 55 3996 3998
subst 3987 3988 174 3993 3999
addS 55 0
law 4001
subst 3982 3984 174 4000 4002
mulS 51 1
law 4004
subst 3979 3980 174 4003 4005
intro 4006
gen 4007
mp 3971 3977 4008
mp 57 3967 4009
intro 4010
= 1514 1
+ 3832 1
+ 3731 5
= 4014 1
= 4014 13
refl 4013
law 4017
subst 4016 3832 0 3843 4018
subst 4015 2 1 3669 4019
mulS 1 0
law 4021
subst 4012 4013 1 4020 4022
gen 4023
mp 54 4011 4024
intro 4025
* 0 174
= 4027 0
imp 49 4028
all 4029
= 1001 0
ind 49
mp 4031 4032 1021
* 0 6
= 4034 1
+ 48 0
+ 3836 0
= 4037 1
add0 48
law 4039
subst 4038 48 0 395 4040
mulS 0 1
law 4042
subst 4035 4036 0 4041 4043
intro 4044
gen 4045
mp 4030 4033 4046
mp 50 4026 4047
intro 4048
= 102 25
imp 4050 558
= 117 8
imp 4052 603
all 4053
spec 40 17 395
spec 4054 5 4055
spec 4051 1 4056
= 124 1
= 2905 1
spec 14 5 2515
subst 4059 13 8 4060 395
subst 4058 42 8 4061 2945
mp 36 4057 4062
intro 4063
gen 4064
gen 4065
gen 4066
mp 47 4049 4067
intro 4068
+ 17 174
= 4070 2825
imp 4071 37
imp 38 4072
all 4073
= 2248 1016
imp 4075 93
ind 38
subst 3659 1016 1 2524 395
subst 2568 2248 1 4078 2846
intro 4079
mp 4076 4077 4080
= 2900 9
inj 25 8
law 4083
+ 101 6
= 4085 1
subst 4086 2825 9 3815 395
= 1 4085
addS 17 1
law 4089
refl 4070
law 4091
subst 4088 4070 2900 4090 4092
subst 2903 4070 9 4087 4093
mp 4082 4084 4094
mp 36 395 4095
intro 4096
intro 4097
gen 4098
mp 4074 4081 4099
gen 4100
gen 4101
mp 41 4069 4102
intro 4103
+ 101 18
= 4105 1
+ 317 5
= 4107 1
+ 242 1
spec 1341 1 1346
= 4107 13
refl 19
law 4112
subst 4111 18 242 1131 4113
subst 4108 4109 31 4110 4114
= 1 4107
= 318 1068
spec 1096 5 1097
spec 4117 1 4118
subst 4116 19 20 4119 4113
subst 4106 19 31 4115 4120
gen 4121
gen 4122
gen 4123
mp 35 4104 4124
intro 4125
+ 17 13
+ 124 17
= 1 4128
spec 1096 1 1097
spec 1343 5 4130
refl 26
law 4132
subst 4129 26 4127 4131 4133
= 4105 102
refl 20
law 4136
subst 4135 8 13 2854 4137
subst 4106 4127 26 4134 4138
subst 4108 20 26 4139 4119
gen 4140
gen 4141
gen 4142
mp 30 4126 4143
intro 4144
+ 18 174
+ 17 2825
= 4146 4147
imp 21 4148
all 4149
+ 8 0
+ 5 1016
= 4151 4152
ind 21
+ 18 0
= 4155 1
= 18 25
= 1 2248
refl 1016
law 4159
subst 4158 1016 1 2524 4160
refl 8
law 4162
subst 4157 1 1016 4161 4163
add0 8
law 4165
subst 4156 8 4152 4164 4166
mp 4153 4154 4167
+ 317 6
= 4169 1
s 19
s 4107
= 4172 1
s 20
s 4105
= 4175 1
+ 17 9
+ 101 3766
= 4178 102
= 1 2839
subst 4180 2825 9 3815 2873
refl 4177
law 4182
subst 4179 9 2825 4181 4183
= 1 4178
addS 17 8
law 4186
subst 4185 4177 4174 4187 4183
subst 4176 4177 4147 4184 4188
= 4172 174
refl 4171
law 4191
subst 4190 19 20 395 4192
subst 4173 4174 4147 4189 4193
addS 18 1
law 4195
subst 4170 4171 4147 4194 4196
intro 4197
gen 4198
mp 4150 4168 4199
gen 4200
gen 4201
mp 24 4145 4202
intro 4203
+ 174 5
= 2825 4205
imp 14 4206
all 4207
= 1016 2
ind 14
+ 0 5
= 1 4211
refl 2
law 4213
subst 4212 2 1 3669 4214
subst 3657 1 2 4215 2524
mp 4209 4210 4216
= 3766 1
s 13
+ 6 17
= 1 4220
spec 11 1 395
spec 10 5 4222
refl 4205
law 4224
subst 4221 4205 4219 4223 4225
= 3766 174
refl 9
law 4228
subst 4227 8 13 395 4229
subst 4218 4219 4205 4226 4230
subst 2840 9 4205 4231 3815
intro 4232
gen 4233
mp 4208 4217 4234
gen 4235
mp 16 4204 4236
intro 4237
+ 6 174
s 2825
= 4239 4240
imp 10 4241
all 4242
+ 174 0
= 4244 2521
ind 10
+ 6 0
= 4247 1
subst 2791 1 1016 4161 2814
add0 174
law 4250
subst 4248 174 2521 4249 4251
mp 4245 4246 4252
+ 157 6
= 4254 1
s 7
s 2841
= 4257 1
s 9
s 3766
= 4260 174
refl 4259
law 4262
subst 4261 9 2825 4181 4263
= 4257 174
refl 4256
law 4266
subst 4265 7 9 395 4267
subst 4258 4259 4240 4264 4268
addS 6 1
law 4270
subst 4255 4256 4240 4269 4271
intro 4272
gen 4273
mp 4243 4253 4274
gen 4275
mp 12 4238 4276
intro 4277
+ 0 174
= 4279 174
imp 3 4280
all 4281
= 1013 0
ind 3
mp 4283 4284 1015
+ 0 6
= 4286 1
s 2
s 4211
= 4289 174
refl 4288
law 4291
subst 4290 2 1 395 4292
addS 0 1
law 4294
subst 4287 4288 174 4293 4295
intro 4296
gen 4297
mp 4282 4285 4298
mp 4 4278 4299"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 22
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 9
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 4
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 4
theorem result3 : part3.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part3.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 22 result0
    (link Peanis.Theory.pa target part0.rest 9 result1
    (link Peanis.Theory.pa target part1.rest 4 result2
    (link Peanis.Theory.pa target part2.rest 4 result3 bodyOk))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((((∀ n5 : Nat, ((((n3 * n3) + n5) = n0) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n0) + n5) = ((Nat.succ n3) * (Nat.succ n3))) → False)) → False) → False)) → False) → ((((((n3 * n3) + n4) = n0) → ((((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n3) → False)) → False) → (((n1 = n4) → ((n2 = n3) → False)) → False)) → ((((∀ n5 : Nat, (((n3 + n5) = n4) → False)) → False) → (((n1 = n3) → (((n3 + n2) = n4) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (((n1 + n5) = n0) → False)) → False) → (((((∀ n5 : Nat, (((n2 + n5) = n0) → False)) → False) → (((((∀ n5 : Nat, ((((n1 + n2) + n5) = n0) → False)) → False) → ((((((n0 = 0) → False) → ((∀ n5 : Nat, ((((Nat.succ n1) + n5) = n0) → False)) → False)) → (((n0 = 0) → (((n1 = 0) → ((n2 = 0) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((∃ n5 : Nat, (((n3 * n3) + n5) = n0)) ∧ (∃ n5 : Nat, (((Nat.succ n0) + n5) = ((Nat.succ n3) * (Nat.succ n3))))) ∧ ((((n3 * n3) + n4) = n0) ∧ (((∃ n5 : Nat, (((Nat.succ n4) + n5) = n3)) → ((n1 = n4) ∧ (n2 = n3))) ∧ ((∃ n5 : Nat, ((n3 + n5) = n4)) → ((n1 = n3) ∧ ((n3 + n2) = n4)))))) → ((∃ n5 : Nat, ((n1 + n5) = n0)) ∧ ((∃ n5 : Nat, ((n2 + n5) = n0)) ∧ ((∃ n5 : Nat, (((n1 + n2) + n5) = n0)) ∧ ((((n0 = 0) → False) → (∃ n5 : Nat, (((Nat.succ n1) + n5) = n0))) ∧ ((n0 = 0) → ((n1 = 0) ∧ (n2 = 0))))))))))))) :=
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
