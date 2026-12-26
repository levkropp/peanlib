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
* 83 0
s 86
= 85 87
imp 88 10
all 89
imp 90 10
* 2 87
+ 92 83
= 4 93
imp 94 10
all 95
imp 96 10
imp 97 10
imp 91 98
imp 99 10
v n5
= 3 101
imp 102 10
all 103
imp 104 10
* 1 26
s 106
= 25 107
imp 108 10
all 109
imp 110 10
* 2 107
+ 112 14
= 33 113
imp 114 10
all 115
imp 116 10
imp 117 10
imp 111 118
imp 119 10
s 1
* 121 26
s 122
= 32 123
imp 124 10
all 125
imp 126 10
* 2 123
+ 128 6
= 33 129
imp 130 10
all 131
imp 132 10
imp 133 10
imp 127 134
imp 135 10
= 85 1
imp 137 10
all 138
imp 139 10
* 6 2
= 141 5
imp 142 10
all 143
imp 144 10
= 2 83
imp 146 10
= 2 1
imp 147 148
imp 145 149
all 150
imp 151 10
imp 140 152
imp 153 10
* 6 24
= 2 155
imp 154 156
imp 154 10
= 2 6
imp 158 159
imp 160 10
imp 157 161
imp 162 10
imp 136 163
imp 120 164
imp 105 165
all 166
all 167
all 168
+ 83 2
= 170 6
imp 171 10
all 172
imp 173 10
imp 169 174
imp 64 175
imp 100 176
all 177
all 178
all 179
all 180
* 24 101
s 182
= 32 183
imp 184 10
all 185
imp 186 10
* 2 183
+ 188 6
= 26 189
imp 190 10
all 191
imp 192 10
imp 193 10
imp 187 194
imp 195 10
* 5 101
s 197
= 3 198
imp 199 10
all 200
imp 201 10
* 2 198
+ 203 0
= 26 204
imp 205 10
all 206
imp 207 10
imp 208 10
imp 202 209
imp 210 10
+ 14 2
= 212 4
imp 213 10
all 214
imp 215 10
= 3 33
imp 217 10
all 218
imp 219 10
* 1 40
s 221
= 25 222
imp 223 10
all 224
imp 225 10
v n9
* 2 222
+ 228 14
= 227 229
imp 230 10
all 231
imp 232 10
imp 233 10
imp 226 234
imp 235 10
* 121 40
s 237
= 32 238
imp 239 10
all 240
imp 241 10
* 2 238
+ 243 6
= 227 244
imp 245 10
all 246
imp 247 10
imp 248 10
imp 242 249
imp 250 10
imp 251 163
imp 236 252
imp 220 253
all 254
all 255
all 256
= 141 0
imp 258 10
all 259
imp 260 10
imp 257 261
imp 216 262
imp 211 263
imp 196 264
all 265
all 266
all 267
all 268
all 269
all 270
= 85 6
imp 272 10
all 273
imp 274 10
= 141 14
imp 276 10
all 277
imp 278 10
imp 147 159
imp 279 280
all 281
imp 282 10
imp 275 283
imp 284 10
* 83 4
s 286
= 85 287
imp 288 10
all 289
imp 290 10
* 2 287
+ 292 83
= 101 293
imp 294 10
all 295
imp 296 10
imp 297 10
imp 291 298
imp 299 10
* 1 4
s 301
= 25 302
imp 303 10
all 304
imp 305 10
* 2 302
+ 307 14
= 101 308
imp 309 10
all 310
imp 311 10
imp 312 10
imp 306 313
imp 314 10
= 3 26
imp 316 10
all 317
imp 318 10
* 1 33
s 320
= 25 321
imp 322 10
all 323
imp 324 10
* 2 321
+ 326 14
= 40 327
imp 328 10
all 329
imp 330 10
imp 331 10
imp 325 332
imp 333 10
* 121 33
s 335
= 32 336
imp 337 10
all 338
imp 339 10
* 2 336
+ 341 6
= 40 342
imp 343 10
all 344
imp 345 10
imp 346 10
imp 340 347
imp 348 10
imp 349 163
imp 334 350
imp 319 351
all 352
all 353
all 354
+ 6 2
= 356 0
imp 357 10
all 358
imp 359 10
imp 279 360
imp 360 279
imp 362 10
imp 361 363
imp 364 10
imp 355 365
imp 315 366
imp 300 367
imp 285 368
all 369
all 370
all 371
all 372
all 373
= 14 83
imp 375 10
* 84 2
+ 377 83
= 0 378
imp 379 10
all 380
imp 381 10
imp 163 159
imp 382 383
imp 376 384
all 385
all 386
all 387
s 84
+ 389 2
= 390 14
imp 391 10
all 392
imp 393 10
imp 285 365
all 395
= 25 6
imp 397 10
all 398
imp 399 10
imp 396 400
imp 174 401
imp 394 402
all 403
all 404
imp 405 10
imp 388 406
imp 407 10
imp 408 10
imp 374 409
imp 410 10
imp 411 10
imp 271 412
imp 413 10
imp 414 10
imp 181 415
imp 416 10
imp 417 10
imp 81 418
imp 419 10
* 6 6
* 421 2
= 422 14
imp 423 10
all 424
imp 425 10
imp 426 10
imp 285 427
all 428
imp 169 429
imp 64 430
imp 100 431
all 432
all 433
all 434
all 435
imp 426 146
all 437
imp 429 438
imp 438 429
imp 440 10
imp 439 441
imp 442 10
all 443
imp 285 362
all 445
imp 429 279
imp 360 447
imp 174 448
all 449
imp 446 450
all 451
all 452
imp 453 10
imp 444 454
imp 455 10
imp 456 10
imp 436 457
imp 458 10
imp 459 10
imp 420 460
imp 461 10
* 83 40
s 463
= 32 464
imp 465 10
all 466
imp 467 10
* 2 464
+ 469 6
= 227 470
imp 471 10
all 472
imp 473 10
imp 474 10
imp 468 475
imp 476 10
* 83 26
s 478
= 85 479
imp 480 10
all 481
imp 482 10
* 2 479
+ 484 83
= 33 485
imp 486 10
all 487
imp 488 10
imp 489 10
imp 483 490
imp 491 10
+ 5 2
s 101
* 494 40
s 495
= 493 496
imp 497 10
all 498
imp 499 10
* 2 496
+ 501 4
= 227 502
imp 503 10
all 504
imp 505 10
imp 506 10
imp 500 507
imp 508 10
* 494 26
s 510
= 3 511
imp 512 10
all 513
imp 514 10
* 2 511
+ 516 0
= 33 517
imp 518 10
all 519
imp 520 10
imp 521 10
imp 515 522
imp 523 10
= 3 40
imp 525 10
all 526
imp 527 10
v n11
* 1 529
s 530
= 25 531
imp 532 10
all 533
imp 534 10
v n12
* 2 531
+ 537 14
= 536 538
imp 539 10
all 540
imp 541 10
imp 542 10
imp 535 543
imp 544 10
* 121 529
s 546
= 32 547
imp 548 10
all 549
imp 550 10
* 2 547
+ 552 6
= 536 553
imp 554 10
all 555
imp 556 10
imp 557 10
imp 551 558
imp 559 10
+ 101 0
s 561
= 85 562
imp 563 10
all 564
imp 565 10
+ 26 4
s 567
= 141 568
imp 569 10
all 570
imp 571 10
= 2 562
imp 147 573
imp 572 574
all 575
imp 576 10
imp 566 577
imp 578 10
+ 4 14
s 580
* 6 581
= 2 582
imp 579 583
imp 579 10
imp 585 159
imp 586 10
imp 584 587
imp 588 10
imp 560 589
imp 545 590
imp 528 591
all 592
all 593
all 594
* 1 227
s 596
= 25 597
imp 598 10
all 599
imp 600 10
v n10
* 2 597
+ 603 14
= 602 604
imp 605 10
all 606
imp 607 10
imp 608 10
imp 601 609
imp 610 10
* 121 227
s 612
= 32 613
imp 614 10
all 615
imp 616 10
* 2 613
+ 618 6
= 602 619
imp 620 10
all 621
imp 622 10
imp 623 10
imp 617 624
imp 625 10
imp 626 589
imp 611 627
imp 528 628
all 629
all 630
all 631
* 2 14
= 0 633
imp 632 634
imp 595 635
imp 524 636
imp 509 637
imp 492 638
imp 477 639
all 640
all 641
all 642
all 643
all 644
all 645
all 646
all 647
all 648
imp 649 10
imp 81 650
imp 651 10
+ 101 2
= 653 26
imp 654 10
all 655
imp 656 10
= 170 4
imp 658 10
all 659
imp 660 10
= 422 101
imp 662 10
all 663
imp 664 10
imp 665 10
imp 285 666
all 667
* 14 6
= 669 0
= 141 101
imp 671 10
all 672
imp 673 10
+ 33 26
= 356 675
imp 676 10
all 677
imp 678 10
imp 674 679
imp 679 674
imp 681 10
imp 680 682
imp 683 10
imp 285 684
all 685
= 141 4
imp 687 10
all 688
imp 689 10
= 356 33
imp 691 10
all 692
imp 693 10
imp 690 694
imp 694 690
imp 696 10
imp 695 697
imp 698 10
imp 285 699
all 700
+ 26 101
s 702
+ 703 2
= 704 26
imp 705 10
all 706
imp 707 10
= 2 82
imp 708 709
+ 26 2
= 711 702
imp 712 10
all 713
imp 714 10
+ 227 0
+ 227 40
= 716 717
* 83 6
s 719
= 85 720
imp 721 10
all 722
imp 723 10
* 2 720
+ 725 83
= 14 726
imp 727 10
all 728
imp 729 10
imp 730 10
imp 724 731
imp 732 10
v n14
v n13
+ 734 735
= 25 736
imp 737 10
all 738
imp 739 10
* 24 6
s 741
+ 742 2
s 24
* 744 0
s 745
= 743 746
imp 747 10
all 748
imp 749 10
* 2 746
+ 751 741
= 4 752
imp 753 10
all 754
imp 755 10
imp 756 10
imp 750 757
imp 758 10
imp 64 759
imp 740 760
all 761
all 762
+ 494 2
+ 536 529
s 765
* 766 6
s 767
= 764 768
imp 769 10
all 770
imp 771 10
* 2 768
+ 773 101
= 14 774
imp 775 10
all 776
imp 777 10
imp 778 10
imp 772 779
imp 780 10
imp 781 10
imp 763 782
imp 783 10
imp 784 10
imp 733 785
imp 786 10
imp 787 10
all 788
imp 789 10
imp 790 10
all 791
imp 792 10
= 25 734
imp 794 10
all 795
imp 796 10
imp 797 760
all 798
all 799
s 536
* 801 6
s 802
= 493 803
imp 804 10
all 805
imp 806 10
* 2 803
+ 808 4
= 14 809
imp 810 10
all 811
imp 812 10
imp 813 10
imp 807 814
imp 815 10
imp 816 10
imp 800 817
imp 818 10
imp 819 10
imp 733 820
imp 821 10
imp 822 10
all 823
imp 824 10
imp 825 10
all 826
imp 827 10
= 25 40
imp 829 10
all 830
imp 831 10
imp 832 760
all 833
all 834
s 26
* 836 6
s 837
= 3 838
imp 839 10
all 840
imp 841 10
* 2 838
+ 843 0
= 14 844
imp 845 10
all 846
imp 847 10
imp 848 10
imp 842 849
imp 850 10
imp 851 10
imp 835 852
imp 853 10
imp 854 10
imp 733 855
imp 856 10
imp 857 10
all 858
imp 859 10
imp 860 10
all 861
imp 862 10
* 141 4
= 864 14
imp 865 10
imp 863 866
imp 867 10
imp 868 10
imp 828 869
imp 870 10
imp 871 10
imp 793 872
imp 873 10
imp 874 10
imp 718 875
imp 876 10
imp 877 10
all 878
imp 879 10
imp 880 10
all 881
imp 882 10
imp 883 10
all 884
imp 885 10
imp 886 10
all 887
imp 888 10
imp 715 889
imp 890 10
imp 710 891
imp 892 10
* 4 2
* 0 6
= 894 895
imp 896 10
all 897
imp 898 10
imp 893 899
imp 701 900
imp 686 901
imp 670 902
imp 668 903
imp 661 904
imp 657 905
all 906
all 907
all 908
all 909
all 910
all 911
= 170 0
imp 913 10
all 914
imp 915 10
+ 4 2
= 917 895
imp 918 10
all 919
imp 920 10
imp 916 921
imp 893 922
imp 701 923
imp 686 924
imp 670 925
imp 668 926
imp 661 927
imp 657 928
all 929
all 930
all 931
all 932
all 933
all 934
imp 935 10
imp 912 936
imp 937 10
imp 938 10
imp 652 939
imp 940 10
imp 941 10
imp 462 942
imp 943 10
* 83 14
s 945
= 85 946
imp 947 10
all 948
imp 949 10
* 2 946
+ 951 83
= 0 952
imp 953 10
all 954
imp 955 10
imp 956 10
imp 950 957
imp 958 10
* 84 14
s 960
= 85 961
imp 962 10
all 963
imp 964 10
* 2 961
+ 966 83
= 0 967
imp 968 10
all 969
imp 970 10
imp 971 10
imp 965 972
imp 973 10
* 389 14
s 975
= 390 976
imp 977 10
all 978
imp 979 10
* 2 976
+ 981 84
= 0 982
imp 983 10
all 984
imp 985 10
imp 986 10
imp 980 987
imp 988 10
= 3 4
imp 990 10
all 991
imp 992 10
* 1 101
s 994
= 25 995
imp 996 10
all 997
imp 998 10
* 2 995
+ 1000 14
= 26 1001
imp 1002 10
all 1003
imp 1004 10
imp 1005 10
imp 999 1006
imp 1007 10
* 121 101
s 1009
= 32 1010
imp 1011 10
all 1012
imp 1013 10
* 2 1010
+ 1015 6
= 26 1016
imp 1017 10
all 1018
imp 1019 10
imp 1020 10
imp 1014 1021
imp 1022 10
imp 1023 159
imp 1008 1024
imp 382 1025
imp 376 1026
imp 993 1027
all 1028
all 1029
all 1030
+ 101 4
+ 1032 2
= 1033 26
imp 1034 10
all 1035
imp 1036 10
= 917 101
imp 1038 10
all 1039
imp 1040 10
* 494 33
s 1042
= 3 1043
imp 1044 10
all 1045
imp 1046 10
* 2 1043
+ 1048 0
= 40 1049
imp 1050 10
all 1051
imp 1052 10
imp 1053 10
imp 1047 1054
imp 1055 10
s 1032
* 1057 33
s 1058
= 25 1059
imp 1060 10
all 1061
imp 1062 10
* 2 1059
+ 1064 14
= 40 1065
imp 1066 10
all 1067
imp 1068 10
imp 1069 10
imp 1063 1070
imp 1071 10
+ 1057 2
= 1073 101
imp 1074 10
all 1075
imp 1076 10
imp 1077 709
= 653 1032
imp 1079 10
all 1080
imp 1081 10
+ 40 0
+ 40 33
= 1083 1084
+ 735 536
= 25 1086
imp 1087 10
all 1088
imp 1089 10
imp 1090 760
all 1091
all 1092
+ 529 602
s 1094
* 1095 6
s 1096
= 764 1097
imp 1098 10
all 1099
imp 1100 10
* 2 1097
+ 1102 101
= 14 1103
imp 1104 10
all 1105
imp 1106 10
imp 1107 10
imp 1101 1108
imp 1109 10
imp 1110 10
imp 1093 1111
imp 1112 10
imp 1113 10
imp 733 1114
imp 1115 10
imp 1116 10
all 1117
imp 1118 10
imp 1119 10
all 1120
imp 1121 10
= 25 735
imp 1123 10
all 1124
imp 1125 10
imp 1126 760
all 1127
all 1128
s 529
* 1130 6
s 1131
= 493 1132
imp 1133 10
all 1134
imp 1135 10
* 2 1132
+ 1137 4
= 14 1138
imp 1139 10
all 1140
imp 1141 10
imp 1142 10
imp 1136 1143
imp 1144 10
imp 1145 10
imp 1129 1146
imp 1147 10
imp 1148 10
imp 733 1149
imp 1150 10
imp 1151 10
all 1152
imp 1153 10
imp 1154 10
all 1155
imp 1156 10
imp 1157 869
imp 1158 10
imp 1159 10
imp 1122 1160
imp 1161 10
imp 1162 10
imp 1085 1163
imp 1164 10
imp 1165 10
all 1166
imp 1167 10
imp 1168 10
all 1169
imp 1170 10
imp 1171 10
all 1172
imp 1173 10
imp 1174 10
all 1175
imp 1176 10
imp 1082 1177
imp 1178 10
imp 1078 1179
imp 1180 10
= 212 895
imp 1182 10
all 1183
imp 1184 10
imp 1181 1185
imp 1072 1186
imp 1056 1187
imp 1041 1188
imp 1037 1189
all 1190
all 1191
all 1192
all 1193
all 1194
= 356 14
imp 1196 10
all 1197
imp 1198 10
= 25 33
imp 1200 10
all 1201
imp 1202 10
s 389
* 6 1204
s 1205
+ 1206 2
= 1207 746
imp 1208 10
all 1209
imp 1210 10
+ 751 1205
= 4 1212
imp 1213 10
all 1214
imp 1215 10
imp 1216 10
imp 1211 1217
imp 1218 10
imp 64 1219
imp 1203 1220
all 1221
all 1222
* 494 6
s 1224
= 3 1225
imp 1226 10
all 1227
imp 1228 10
* 2 1225
+ 1230 0
= 14 1231
imp 1232 10
all 1233
imp 1234 10
imp 1235 10
imp 1229 1236
imp 1237 10
imp 1238 10
imp 1223 1239
imp 1240 10
imp 1241 10
imp 733 1242
imp 1243 10
imp 1244 10
all 1245
imp 1246 10
imp 1247 10
all 1248
imp 1249 10
imp 1250 400
imp 1008 1251
all 1252
all 1253
imp 174 1254
imp 1199 1255
all 1256
imp 1195 1257
imp 1031 1258
imp 989 1259
imp 974 1260
imp 959 1261
all 1262
all 1263
all 1264
imp 1265 10
imp 944 1266
imp 1267 10"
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
= 25 18
imp 114 89
all 115
imp 116 89
all 117
all 118
= 8 6
imp 120 89
all 121
imp 122 89
all 123
= 5 1
= 25 5
imp 126 89
all 127
imp 128 89
imp 125 129
all 130
all 131
v n3
+ 133 1
= 134 17
imp 135 89
all 136
imp 137 89
= 134 5
imp 139 89
all 140
imp 141 89
imp 129 142
imp 138 143
all 144
all 145
all 146
v n4
+ 148 1
= 149 133
imp 150 89
all 151
imp 152 89
+ 148 17
+ 154 1
+ 133 5
= 155 156
imp 157 89
all 158
imp 159 89
imp 129 160
imp 153 161
all 162
all 163
all 164
all 165
* 148 17
+ 167 1
* 133 5
= 168 169
imp 170 89
all 171
imp 172 89
imp 129 173
imp 153 174
all 175
all 176
all 177
all 178
+ 156 1
= 180 18
imp 181 89
all 182
imp 183 89
imp 184 138
all 185
all 186
all 187
s 17
+ 189 1
= 190 6
imp 191 89
all 192
imp 193 89
imp 129 194
all 195
all 196
= 7 5
imp 198 89
all 199
imp 200 89
imp 201 89
all 202
= 190 5
imp 204 89
all 205
imp 206 89
imp 125 89
imp 207 208
all 209
all 210
= 1 0
imp 212 89
s 1
= 5 214
imp 215 89
all 216
imp 217 89
imp 213 218
all 219
imp 129 89
= 8 17
imp 222 89
all 223
imp 224 89
imp 221 225
all 226
all 227
imp 208 207
imp 129 229
all 230
all 231
imp 225 125
imp 129 233
all 234
all 235
= 8 0
imp 237 212
all 238
all 239
* 17 214
* 5 214
= 241 242
imp 243 37
imp 138 244
all 245
all 246
all 247
all 244
all 249
all 250
+ 51 1
= 252 6
imp 253 89
all 254
imp 255 89
all 256
= 252 17
imp 258 89
all 259
imp 260 89
= 252 5
imp 262 89
all 263
imp 264 89
= 252 69
imp 266 89
all 267
imp 268 89
imp 265 269
imp 261 270
all 271
all 272
* 133 1
= 274 17
imp 275 89
all 276
imp 277 89
= 274 69
imp 279 89
all 280
imp 281 89
imp 278 282
all 283
all 284
all 285
imp 194 129
all 287
all 288
= 25 69
imp 290 89
all 291
imp 292 89
imp 265 293
all 294
all 295
= 8 133
imp 297 89
all 298
imp 299 89
= 59 17
imp 301 89
all 302
imp 303 89
imp 300 304
imp 265 305
all 306
imp 142 89
imp 307 308
imp 309 89
imp 310 89
imp 265 311
imp 312 89
imp 313 89
all 314
imp 315 89
all 316
all 317
s 133
= 7 319
imp 320 89
all 321
imp 322 89
* 319 1
+ 324 5
= 325 17
imp 326 89
all 327
imp 328 89
imp 329 89
imp 323 330
imp 331 89
imp 332 89
all 333
imp 334 89
all 335
all 336
* 189 133
s 338
= 7 339
imp 340 89
all 341
imp 342 89
* 339 1
+ 344 5
= 345 148
imp 346 89
all 347
imp 348 89
imp 349 89
imp 343 350
imp 351 89
* 1 339
+ 353 5
= 148 354
imp 355 89
all 356
imp 357 89
imp 358 89
imp 343 359
imp 360 89
imp 352 361
all 362
all 363
all 364
all 365
imp 361 89
all 367
imp 368 89
all 369
all 370
all 371
imp 265 218
all 373
* 5 5
* 5 375
s 376
= 58 377
imp 378 89
all 379
imp 380 89
imp 265 381
all 382
* 133 17
* 384 59
* 169 70
= 385 386
all 387
all 388
all 389
all 390
= 252 148
imp 392 89
all 393
imp 394 89
= 8 148
imp 396 89
all 397
imp 398 89
v n5
= 59 400
imp 401 89
all 402
imp 403 89
imp 399 404
imp 265 405
all 406
= 25 133
imp 408 89
all 409
imp 410 89
= 7 17
imp 412 89
all 413
imp 414 89
* 189 400
s 416
* 417 5
* 319 400
s 419
* 420 1
s 421
= 418 422
imp 423 89
all 424
imp 425 89
imp 426 89
all 427
imp 428 89
imp 415 429
imp 411 430
imp 407 431
imp 395 432
all 433
all 434
all 435
all 436
s 70
* 5 438
+ 439 1
* 17 440
s 441
s 69
* 443 438
= 442 444
all 445
all 446
all 447
= 59 133
imp 449 89
all 450
imp 451 89
imp 225 452
imp 265 453
all 454
= 7 133
imp 456 89
all 457
imp 458 89
* 6 148
s 460
* 461 1
* 319 148
s 463
* 464 17
s 465
= 462 466
imp 467 89
all 468
imp 469 89
imp 459 470
all 471
imp 472 89
all 473
imp 474 89
imp 455 475
imp 261 476
all 477
all 478
s 324
+ 384 5
* 480 481
+ 17 482
* 1 481
+ 484 17
* 485 319
+ 486 5
= 483 487
all 488
all 489
all 490
all 491
= 190 464
imp 493 89
all 494
imp 495 89
* 1 464
+ 497 17
= 400 498
imp 499 89
all 500
imp 501 89
imp 502 89
imp 496 503
imp 504 89
* 464 1
= 506 5
imp 507 89
all 508
imp 509 89
+ 400 5
= 511 498
imp 512 89
all 513
imp 514 89
imp 515 89
imp 496 516
imp 517 89
imp 510 518
imp 505 519
all 520
all 521
all 522
all 523
all 524
= 252 133
imp 526 89
all 527
imp 528 89
= 59 148
imp 530 89
all 531
imp 532 89
imp 300 533
imp 265 534
all 535
= 5 498
imp 537 89
all 538
imp 539 89
imp 540 89
imp 496 541
imp 542 89
= 190 400
imp 544 89
all 545
imp 546 89
v n6
* 189 548
s 549
= 7 550
imp 551 89
all 552
imp 553 89
v n7
* 1 550
+ 556 5
= 555 557
imp 558 89
all 559
imp 560 89
imp 561 89
imp 554 562
imp 563 89
= 133 557
imp 565 89
all 566
imp 567 89
imp 568 89
imp 554 569
imp 570 89
imp 564 571
imp 547 572
all 573
all 574
imp 575 89
imp 543 576
imp 577 89
imp 578 89
all 579
imp 580 89
imp 300 581
imp 536 582
imp 529 583
all 584
all 585
all 586
all 587
imp 361 399
all 589
all 590
all 591
all 592
imp 221 415
all 594
all 595
s 148
+ 597 1
s 400
= 598 599
imp 600 89
all 601
imp 602 89
* 597 5
+ 604 133
= 605 400
* 597 1
+ 607 17
= 608 400
imp 609 225
imp 606 610
imp 603 611
all 612
all 613
all 614
all 615
all 616
all 617
= 190 319
imp 619 89
all 620
imp 621 89
+ 324 17
= 623 148
imp 624 89
all 625
imp 626 89
imp 627 89
imp 622 628
imp 629 89
= 325 148
imp 631 89
all 632
imp 633 89
imp 634 89
imp 323 635
imp 636 89
imp 637 125
imp 630 638
all 639
all 640
all 641
all 642
imp 361 352
all 644
all 645
all 646
all 647
= 7 464
imp 649 89
all 650
imp 651 89
+ 497 5
= 400 653
imp 654 89
all 655
imp 656 89
imp 657 89
imp 652 658
imp 659 89
imp 660 125
imp 505 661
all 662
all 663
all 664
all 665
all 666
= 149 5
imp 668 89
all 669
imp 670 89
* 189 148
s 672
= 7 673
imp 674 89
all 675
imp 676 89
* 1 673
+ 678 5
= 133 679
imp 680 89
all 681
imp 682 89
imp 683 89
imp 677 684
imp 685 89
imp 564 686
imp 547 687
all 688
all 689
imp 690 89
all 691
imp 692 89
imp 671 693
imp 307 694
imp 265 695
all 696
all 697
all 698
all 699
+ 319 1
s 604
= 701 702
imp 703 89
all 704
imp 705 89
* 1 702
+ 707 133
= 17 708
imp 709 89
all 710
imp 711 89
imp 712 89
imp 706 713
imp 714 89
= 190 548
imp 716 89
all 717
imp 718 89
* 189 555
s 720
= 7 721
imp 722 89
all 723
imp 724 89
v n8
* 1 721
+ 727 5
= 726 728
imp 729 89
all 730
imp 731 89
imp 732 89
imp 725 733
imp 734 89
imp 735 361
imp 719 736
all 737
all 738
imp 739 89
imp 715 740
imp 741 89
imp 742 89
all 743
imp 744 89
imp 745 89
all 746
imp 747 89
all 748
all 749
all 750
all 751
s 51
+ 753 1
= 754 319
imp 755 89
all 756
imp 757 89
= 59 597
imp 759 89
all 760
imp 761 89
= 1 51
imp 763 89
= 1 319
imp 764 765
imp 762 766
all 767
imp 768 89
imp 758 769
imp 770 89
* 5 189
= 1 772
imp 771 773
imp 771 89
= 1 5
imp 775 776
imp 777 89
imp 774 778
imp 779 89
imp 780 265
imp 261 781
all 782
all 783
all 784
* 51 133
s 786
= 754 787
imp 788 89
all 789
imp 790 89
* 1 787
+ 792 51
= 148 793
imp 794 89
all 795
imp 796 89
imp 797 89
imp 791 798
imp 799 89
= 701 400
imp 801 89
all 802
imp 803 89
* 319 548
s 805
= 190 806
imp 807 89
all 808
imp 809 89
* 1 806
+ 811 17
= 555 812
imp 813 89
all 814
imp 815 89
imp 816 89
imp 810 817
imp 818 89
s 319
* 820 548
s 821
= 7 822
imp 823 89
all 824
imp 825 89
* 1 822
+ 827 5
= 555 828
imp 829 89
all 830
imp 831 89
imp 832 89
imp 826 833
imp 834 89
imp 835 780
imp 819 836
imp 804 837
all 838
all 839
all 840
imp 841 265
imp 361 842
imp 800 843
all 844
all 845
all 846
all 847
= 70 5
imp 849 89
all 850
imp 851 89
= 274 5
imp 853 89
all 854
imp 855 89
imp 852 856
imp 278 857
all 858
all 859
all 860
imp 780 852
all 862
all 863
all 864
= 7 417
imp 866 89
all 867
imp 868 89
* 1 417
+ 870 5
= 548 871
imp 872 89
all 873
imp 874 89
imp 875 89
imp 869 876
imp 877 89
* 597 400
s 879
= 701 880
imp 881 89
all 882
imp 883 89
* 1 880
+ 885 133
= 548 886
imp 887 89
all 888
imp 889 89
imp 890 89
imp 884 891
imp 892 89
= 25 148
imp 894 89
all 895
imp 896 89
= 701 555
imp 898 89
all 899
imp 900 89
* 319 726
s 902
= 190 903
imp 904 89
all 905
imp 906 89
v n9
* 1 903
+ 909 17
= 908 910
imp 911 89
all 912
imp 913 89
imp 914 89
imp 907 915
imp 916 89
* 820 726
s 918
= 7 919
imp 920 89
all 921
imp 922 89
* 1 919
+ 924 5
= 908 925
imp 926 89
all 927
imp 928 89
imp 929 89
imp 923 930
imp 931 89
imp 932 780
imp 917 933
imp 901 934
all 935
all 936
all 937
imp 938 452
imp 897 939
imp 893 940
imp 878 941
all 942
all 943
all 944
all 945
all 946
all 947
imp 213 129
imp 852 949
all 950
all 951
= 48 5
imp 953 89
all 954
imp 955 89
imp 956 212
all 957
imp 304 125
imp 852 959
all 960
all 961
= 59 51
imp 963 89
all 964
imp 965 89
imp 966 763
all 967
= 754 5
imp 969 89
all 970
imp 971 89
imp 764 776
imp 304 973
all 974
imp 975 89
imp 972 976
imp 977 89
imp 966 89
imp 978 979
all 980
= 754 17
imp 982 89
all 983
imp 984 89
= 1 17
imp 764 986
imp 452 987
all 988
imp 989 89
imp 985 990
imp 991 89
imp 852 125
imp 125 852
imp 994 89
imp 993 995
imp 996 89
imp 978 997
imp 992 998
all 999
all 1000
imp 237 89
all 1002
imp 1003 89
imp 1004 212
all 1005
imp 304 304
imp 102 1007
all 1008
imp 1009 89
imp 92 1010
imp 1011 89
imp 1012 89
imp 102 1013
imp 1014 89
all 1015
+ 69 1
= 1017 133
imp 1018 89
imp 459 1019
imp 1020 89
imp 1021 89
all 1022
imp 1023 89
imp 1024 89
all 1025
imp 1026 89
imp 265 1027
all 1028
all 1029
= 17 0
= 1 133
imp 1031 1032
+ 274 5
= 1034 148
imp 1035 89
all 1036
imp 1037 89
imp 1038 89
imp 459 1039
imp 1040 89
imp 529 1041
imp 1042 89
imp 1033 1043
imp 1044 89
imp 1021 1045
all 1046
all 1047
all 1048
all 1049
= 5 0
imp 1051 986
+ 70 5
= 1053 133
imp 1054 89
all 1055
imp 1056 89
imp 1057 89
imp 415 1058
imp 1059 89
imp 261 1060
imp 1061 89
imp 1052 1062
imp 1063 89
imp 1064 89
all 1065
imp 1066 89
all 1067
all 1068
imp 452 304
imp 533 1070
all 1071
imp 1072 89
imp 304 1073
imp 1074 89
imp 1075 89
imp 452 1076
imp 1077 89
imp 533 304
imp 452 1079
all 1080
imp 1081 89
imp 452 1082
imp 1083 89
imp 1084 89
imp 304 1085
imp 1086 89
imp 1078 1087
all 1088
all 1089
all 1090
= 274 18
imp 1092 89
all 1093
imp 1094 89
imp 1095 856
imp 278 1096
all 1097
all 1098
all 1099
imp 1095 278
imp 856 1101
all 1102
all 1103
all 1104
+ 17 169
+ 0 274
= 1106 1107
imp 1108 89
all 1109
imp 1110 89
imp 1111 89
all 1112
imp 1113 89
imp 1114 852
all 1115
all 1116
* 400 5
+ 148 1118
* 400 1
+ 133 1120
= 1119 1121
imp 1122 89
all 1123
imp 1124 89
imp 1125 89
all 1126
imp 1127 89
+ 133 1118
+ 17 1120
= 1129 1130
imp 1131 89
all 1132
imp 1133 89
imp 1134 89
all 1135
imp 1136 89
= 1119 1130
imp 1138 89
all 1139
imp 1140 89
imp 1141 89
all 1142
imp 1143 89
imp 1137 1144
imp 1128 1145
all 1146
all 1147
all 1148
all 1149
* 148 5
+ 133 1151
* 148 1
+ 17 1153
= 1152 1154
imp 1155 89
all 1156
imp 1157 89
imp 1158 89
all 1159
imp 1160 89
+ 17 1151
+ 133 1153
= 1162 1163
imp 1164 89
all 1165
imp 1166 89
imp 1167 89
all 1168
imp 1169 89
imp 1161 1170
all 1171
all 1172
all 1173
= 1153 133
imp 1175 89
all 1176
imp 1177 89
imp 1161 1137
imp 1178 1179
all 1180
all 1181
all 1182
all 1183
imp 852 1114
all 1185
all 1186
imp 404 304
imp 533 1188
all 1189
imp 1190 89
imp 533 1191
imp 1192 89
imp 1193 89
imp 452 1194
imp 1195 89
imp 452 1188
all 1197
imp 1198 89
imp 533 1199
imp 1200 89
imp 1201 89
imp 304 1202
imp 1203 89
imp 1196 1204
imp 1128 1205
all 1206
all 1207
all 1208
all 1209
imp 1031 1051
= 7 148
imp 1212 89
all 1213
imp 1214 89
+ 384 1
= 1216 148
imp 1217 89
imp 1215 1218
imp 1219 89
imp 1220 89
all 1221
imp 1222 89
imp 529 1223
imp 1224 89
imp 1211 1225
imp 1226 89
imp 1021 1227
all 1228
all 1229
all 1230
all 1231
imp 1051 212
imp 261 1024
imp 1234 89
imp 1233 1235
imp 1236 89
imp 1237 89
all 1238
imp 1239 89
all 1240
all 1241
* 148 133
+ 1243 17
= 1244 400
imp 1245 89
imp 804 1246
imp 1247 89
= 7 400
imp 1249 89
all 1250
imp 1251 89
+ 1151 1
= 1253 400
imp 1254 89
imp 1252 1255
imp 1256 89
= 133 5
= 17 1
imp 1259 89
imp 1258 1260
imp 1261 89
imp 1257 1262
imp 1248 1263
all 1264
all 1265
all 1266
all 1267
all 1268
all 1269
imp 1045 1021
imp 1227 1271
imp 529 1272
all 1273
all 1274
all 1275
all 1276
imp 1045 1018
imp 1227 1278
all 1279
all 1280
all 1281
all 1282
+ 148 274
= 1106 1284
imp 1285 89
all 1286
imp 1287 89
imp 1288 89
all 1289
imp 1290 89
imp 1064 1291
all 1292
all 1293
all 1294
= 133 0
= 5 17
imp 1296 1297
= 190 148
imp 1299 89
all 1300
imp 1301 89
+ 1153 17
= 1303 133
imp 1304 89
all 1305
imp 1306 89
imp 1307 89
imp 1302 1308
imp 1309 89
imp 395 1310
imp 1311 89
imp 1298 1312
imp 1313 89
imp 404 1079
all 1315
imp 1316 89
imp 452 1317
imp 1318 89
imp 1319 89
imp 533 1320
imp 1321 89
imp 1204 1322
imp 1314 1323
all 1324
all 1325
all 1326
all 1327
imp 1078 89
all 1329
imp 1330 89
imp 411 1331
all 1332
all 1333
all 1334
all 1331
all 1336
* 384 1
= 1338 169
imp 1339 89
all 1340
imp 1341 89
imp 852 1342
all 1343
all 1344
all 1345
imp 1031 89
imp 1342 852
imp 1347 1348
all 1349
all 1350
all 1351
= 274 400
imp 1353 89
all 1354
imp 1355 89
= 274 148
imp 1357 89
all 1358
imp 1359 89
= 59 548
imp 1361 89
all 1362
imp 1363 89
imp 404 533
imp 1364 1365
all 1366
imp 1367 89
imp 1360 1368
imp 1369 89
imp 1370 89
imp 1356 1371
imp 1372 89
* 17 400
= 59 1374
imp 1375 89
all 1376
imp 1377 89
* 17 148
= 59 1379
imp 1380 89
all 1381
imp 1382 89
* 17 133
= 59 1384
imp 1385 89
all 1386
imp 1387 89
imp 1383 1388
imp 1378 1389
imp 1373 1390
all 1391
all 1392
all 1393
all 1394
all 1395
all 994
all 1397
imp 304 763
imp 452 1399
all 1400
= 55 17
imp 1402 89
all 1403
imp 1404 89
imp 304 966
imp 452 1406
all 1407
imp 1408 89
imp 97 1409
imp 1410 89
imp 1411 89
imp 1405 1412
imp 1413 89
imp 1401 1414
all 1415
all 1416
imp 452 763
imp 304 1418
all 1419
= 59 384
imp 1421 89
all 1422
imp 1423 89
imp 1424 452
imp 452 1424
imp 1426 89
imp 1425 1427
imp 1428 89
imp 1420 1429
all 1430
all 1431
all 1432
imp 533 763
imp 304 1434
all 1435
imp 1424 304
imp 304 1424
imp 1438 89
imp 1437 1439
imp 1440 89
imp 1436 1441
all 1442
all 1443
all 1444
= 754 133
imp 1446 89
all 1447
imp 1448 89
imp 764 1032
imp 533 1450
all 1451
imp 1452 89
imp 1449 1453
imp 1454 89
imp 278 89
imp 1456 856
imp 282 1457
imp 1457 282
imp 1459 89
imp 1458 1460
imp 1461 89
imp 1455 1462
all 1463
all 1464
all 1465
imp 452 399
imp 399 452
imp 1468 89
imp 1467 1469
imp 1470 89
= 754 597
imp 1472 89
all 1473
imp 1474 89
= 59 599
imp 1476 89
all 1477
imp 1478 89
= 1 597
imp 764 1480
imp 1479 1481
all 1482
imp 1483 89
imp 1475 1484
imp 1485 89
* 17 319
= 5 1487
imp 1486 1488
imp 1486 89
imp 1490 1297
imp 1491 89
imp 1489 1492
imp 1493 89
= 8 597
imp 1495 89
all 1496
imp 1497 89
imp 304 1498
imp 1498 304
imp 1500 89
imp 1499 1501
imp 1502 89
imp 1494 1503
imp 1471 1504
imp 978 1505
all 1506
all 1507
all 1508
all 1509
* 51 148
s 1511
= 754 1512
imp 1513 89
all 1514
imp 1515 89
* 1 1512
+ 1517 51
= 400 1518
imp 1519 89
all 1520
imp 1521 89
imp 1522 89
imp 1516 1523
imp 1524 89
= 701 548
imp 1526 89
all 1527
imp 1528 89
* 319 555
s 1530
= 190 1531
imp 1532 89
all 1533
imp 1534 89
* 1 1531
+ 1536 17
= 726 1537
imp 1538 89
all 1539
imp 1540 89
imp 1541 89
imp 1535 1542
imp 1543 89
* 820 555
s 1545
= 7 1546
imp 1547 89
all 1548
imp 1549 89
* 1 1546
+ 1551 5
= 726 1552
imp 1553 89
all 1554
imp 1555 89
imp 1556 89
imp 1550 1557
imp 1558 89
imp 1559 780
imp 1544 1560
imp 1529 1561
all 1562
all 1563
all 1564
imp 304 300
imp 305 89
imp 1566 1567
imp 1568 89
imp 1565 1569
imp 505 1570
imp 1525 1571
imp 978 1572
all 1573
all 1574
all 1575
all 1576
all 1577
+ 1 1
= 5 1579
imp 1580 89
all 1581
imp 1582 89
* 753 1
= 1584 5
imp 1585 89
all 1586
imp 1587 89
imp 1583 1588
imp 1588 1583
imp 1590 89
imp 1589 1591
imp 1592 89
all 1593
* 0 0
+ 1595 1
= 1596 0
imp 1597 89
all 1598
imp 1599 89
* 51 51
= 252 1601
imp 1602 89
all 1603
imp 1604 89
imp 1605 89
imp 1600 1606
imp 1607 89
imp 207 89
imp 1609 225
all 1610
all 1611
s 375
+ 1613 1
* 6 6
= 1614 1615
imp 1616 89
all 1617
imp 1618 89
all 1619
+ 375 1
= 1621 375
imp 1622 89
all 1623
imp 1624 89
imp 1619 89
imp 1625 1626
imp 1627 89
all 1628
= 1621 17
imp 1630 89
all 1631
imp 1632 89
= 190 1615
imp 1634 89
all 1635
imp 1636 89
imp 1637 89
imp 1633 1638
imp 1639 89
= 1621 319
imp 1641 89
all 1642
imp 1643 89
+ 820 1
= 1645 1615
imp 1646 89
all 1647
imp 1648 89
imp 1649 89
imp 1644 1650
imp 1651 89
imp 1652 89
all 1653
imp 1654 89
imp 1640 1655
all 1656
all 1657
imp 1640 89
all 1659
imp 1660 89
all 1661
= 5 51
imp 1663 89
imp 978 89
imp 208 1665
imp 1664 1666
imp 852 1667
all 1668
all 1669
imp 207 1665
imp 985 1671
imp 852 1672
all 1673
all 1674
= 598 133
imp 1676 89
all 1677
imp 1678 89
s 167
+ 1680 1
= 1681 169
imp 1682 89
all 1683
imp 1684 89
imp 129 1685
imp 261 1686
imp 1679 1687
all 1688
all 1689
all 1690
all 1691
= 7 375
imp 1693 89
all 1694
imp 1695 89
imp 972 1696
all 1697
imp 1640 415
imp 985 1699
all 1700
all 1701
all 1699
imp 972 1703
all 1704
imp 776 89
imp 1706 89
imp 764 1707
imp 1708 89
imp 1709 89
imp 304 1710
imp 1711 89
imp 1712 89
all 1713
imp 1714 89
imp 1665 1715
imp 972 1716
all 1717
imp 1051 89
imp 213 1719
imp 852 1720
all 1721
all 1722
imp 415 89
imp 972 1724
imp 1725 89
imp 1726 89
imp 304 1727
imp 1728 89
imp 1729 89
all 1730
imp 1731 89
imp 1665 1732
imp 972 1733
all 1734
* 17 17
+ 1736 1
= 1737 133
imp 1738 89
all 1739
imp 1740 89
= 1621 133
imp 1742 89
all 1743
imp 1744 89
= 701 1615
imp 1746 89
all 1747
imp 1748 89
imp 1749 89
imp 1745 1750
imp 1751 89
imp 1752 129
imp 1741 1753
all 1754
all 1755
all 1756
all 1753
imp 304 89
imp 1758 1759
imp 972 1760
all 1761
imp 1762 89
imp 972 1763
imp 1764 89
imp 978 1765
imp 1765 978
imp 1767 89
imp 1766 1768
imp 1769 89
all 1770
imp 452 89
imp 225 1772
imp 972 1773
all 1774
imp 1775 992
imp 1637 1776
imp 985 1777
all 1778
all 1779
= 754 753
imp 1781 89
all 1782
imp 1783 89
= 59 753
imp 1785 89
all 1786
imp 1787 89
= 1 753
imp 764 1789
imp 1788 1790
all 1791
imp 1792 89
imp 1784 1793
imp 1794 89
imp 1583 1789
imp 1789 1583
imp 1797 89
imp 1796 1798
imp 1799 89
imp 978 1800
all 1801
= 17 51
imp 1803 89
+ 1584 51
= 133 1805
imp 1806 89
all 1807
imp 1808 89
imp 780 776
imp 1809 1810
imp 1804 1811
all 1812
all 1813
all 1814
imp 978 1759
imp 1816 89
imp 1817 89
all 1818
imp 1819 89
imp 764 1820
all 1821
= 753 0
imp 1823 776
= 252 753
imp 1825 89
all 1826
imp 1827 89
= 7 753
imp 1829 89
all 1830
imp 1831 89
+ 1584 5
= 1833 17
imp 1834 89
all 1835
imp 1836 89
imp 1837 89
imp 1832 1838
imp 1839 89
imp 1828 1840
imp 1841 89
imp 1824 1842
imp 1843 89
imp 213 763
imp 1844 1845
all 1846
all 1847
+ 17 148
+ 1849 1118
+ 17 133
+ 1851 1120
= 1850 1852
imp 1853 89
all 1854
imp 1855 89
imp 1856 89
all 1857
imp 1858 89
imp 1859 1128
all 1860
all 1861
all 1862
all 1863
imp 1128 1859
all 1865
all 1866
all 1867
all 1868
+ 133 17
+ 1870 1153
= 1152 1871
imp 1872 89
all 1873
imp 1874 89
imp 1875 89
all 1876
imp 1877 89
imp 1878 856
imp 856 1878
imp 1880 89
imp 1879 1881
imp 1882 89
all 1883
all 1884
all 1885
+ 1851 1
= 1887 5
imp 1888 89
all 1889
imp 1890 89
imp 207 1891
imp 1161 1892
all 1893
all 1894
all 1895
+ 5 133
= 190 1897
imp 1898 89
all 1899
imp 1900 89
imp 1901 129
imp 1161 1902
all 1903
all 1904
all 1905
= 190 133
imp 1907 89
all 1908
imp 1909 89
imp 459 125
imp 1910 1911
imp 1161 1912
all 1913
all 1914
all 1915
+ 17 274
= 1106 1917
imp 1918 89
all 1919
imp 1920 89
imp 1921 89
all 1922
imp 1923 89
all 1924
all 1925
* 0 5
+ 133 1927
+ 17 48
= 1928 1929
imp 1930 89
all 1931
imp 1932 89
imp 1933 89
all 1934
imp 1935 89
imp 1936 125
imp 125 1936
imp 1938 89
imp 1937 1939
imp 1940 89
all 1941
all 1942
= 148 0
= 5 133
imp 1944 1945
= 252 400
imp 1947 89
all 1948
imp 1949 89
+ 1120 17
= 1951 148
imp 1952 89
all 1953
imp 1954 89
imp 1955 89
imp 547 1956
imp 1957 89
imp 1950 1958
imp 1959 89
imp 1946 1960
imp 1961 89
imp 1944 986
+ 1120 5
= 1964 133
imp 1965 89
all 1966
imp 1967 89
imp 1968 89
imp 1252 1969
imp 1970 89
imp 1950 1971
imp 1972 89
imp 1963 1973
imp 1974 89
* 548 5
+ 400 1976
* 548 1
+ 148 1978
= 1977 1979
imp 1980 89
all 1981
imp 1982 89
imp 1983 89
all 1984
imp 1985 89
imp 1986 125
imp 125 1986
imp 1988 89
imp 1987 1989
imp 1990 89
imp 1975 1991
imp 1962 1992
all 1993
all 1994
all 1995
all 1996
all 1997
imp 1031 1945
+ 274 17
= 2000 148
imp 2001 89
all 2002
imp 2003 89
imp 2004 89
imp 1910 2005
imp 2006 89
imp 529 2007
imp 2008 89
imp 1999 2009
imp 2010 89
imp 1045 125
imp 2011 2012
all 2013
all 2014
all 2015
all 2016
= 1053 0
imp 2018 89
all 2019
imp 2020 89
imp 2021 89
imp 415 2022
imp 2023 89
imp 261 2024
imp 2025 89
imp 1233 2026
imp 2027 89
imp 2028 212
all 2029
all 2030
= 70 133
imp 2032 89
all 2033
imp 2034 89
imp 212 2035
imp 2035 212
imp 2037 89
imp 2036 2038
imp 2039 89
imp 1064 2040
all 2041
all 2042
all 2043
+ 148 69
+ 133 70
= 2045 2046
imp 2047 89
all 2048
imp 2049 89
imp 2050 89
all 2051
imp 2052 89
imp 1051 1032
= 1053 148
imp 2055 89
all 2056
imp 2057 89
imp 2058 89
imp 415 2059
imp 2060 89
imp 261 2061
imp 2062 89
imp 2054 2063
imp 2064 89
imp 2065 986
all 2066
imp 207 2067
imp 2053 2068
all 2069
all 2070
all 2071
imp 1844 212
all 2073
imp 1583 2074
imp 2074 1583
imp 2076 89
imp 2075 2077
imp 2078 89
all 2079
imp 1583 89
imp 1844 763
all 2082
imp 2081 2083
imp 2083 2081
imp 2085 89
imp 2084 2086
imp 2087 89
all 2088
* 753 5
+ 2090 51
= 1584 2091
imp 2092 89
all 2093
all 2094
imp 2094 89
imp 2096 89
all 2097
= 2091 1579
imp 2099 89
all 2100
imp 2101 89
imp 2102 89
all 2103
= 5 1805
imp 2105 89
all 2106
imp 2107 89
imp 2081 2108
imp 2108 2081
imp 2110 89
imp 2109 2111
imp 2112 89
all 2113
imp 1588 89
imp 2108 2115
all 2116
s 753
= 754 2118
imp 2119 89
all 2120
imp 2121 89
= 59 2118
imp 2123 89
all 2124
imp 2125 89
= 1 2118
imp 764 2127
imp 2126 2128
all 2129
imp 2130 89
imp 2122 2131
imp 2132 89
+ 2118 1
= 2134 17
imp 2135 89
all 2136
imp 2137 89
imp 978 1569
all 2139
imp 2140 207
imp 265 2141
imp 2138 2142
all 2143
all 2144
imp 2145 89
imp 1815 2146
imp 2147 89
imp 2148 89
imp 1578 2149
imp 2150 89
imp 2151 89
imp 948 2152
imp 2153 89
imp 2154 89
imp 848 2155
imp 2156 89
imp 2157 89
imp 752 2158
imp 2159 89
* 375 1
= 2161 133
imp 2162 89
all 2163
imp 2164 89
imp 2165 89
imp 978 2166
all 2167
= 2161 384
imp 2169 89
all 2170
imp 2171 89
imp 2172 89
imp 978 2173
all 2174
imp 1759 2175
imp 978 2176
imp 2168 2177
all 2178
all 2179
= 2161 17
imp 2181 89
all 2182
imp 2183 89
imp 2184 89
imp 978 2185
all 2186
imp 841 2187
imp 361 2188
imp 800 2189
all 2190
all 2191
all 2192
all 2193
imp 2184 763
all 2195
imp 2187 2196
imp 2196 2187
imp 2198 89
imp 2197 2199
imp 2200 89
all 2201
imp 978 305
all 2203
imp 2187 304
imp 300 2205
imp 265 2206
all 2207
imp 2204 2208
all 2209
all 2210
imp 2211 89
imp 2202 2212
imp 2213 89
imp 2214 89
imp 2194 2215
imp 2216 89
imp 2217 89
imp 2160 2218
imp 2219 89
* 51 726
s 2221
= 7 2222
imp 2223 89
all 2224
imp 2225 89
* 1 2222
+ 2227 5
= 908 2228
imp 2229 89
all 2230
imp 2231 89
imp 2232 89
imp 2226 2233
imp 2234 89
* 51 548
s 2236
= 754 2237
imp 2238 89
all 2239
imp 2240 89
* 1 2237
+ 2242 51
= 555 2243
imp 2244 89
all 2245
imp 2246 89
imp 2247 89
imp 2241 2248
imp 2249 89
* 599 726
s 2251
= 598 2252
imp 2253 89
all 2254
imp 2255 89
* 1 2252
+ 2257 148
= 908 2258
imp 2259 89
all 2260
imp 2261 89
imp 2262 89
imp 2256 2263
imp 2264 89
* 599 548
s 2266
= 701 2267
imp 2268 89
all 2269
imp 2270 89
* 1 2267
+ 2272 133
= 555 2273
imp 2274 89
all 2275
imp 2276 89
imp 2277 89
imp 2271 2278
imp 2279 89
= 701 726
imp 2281 89
all 2282
imp 2283 89
v n11
* 319 2285
s 2286
= 190 2287
imp 2288 89
all 2289
imp 2290 89
v n12
* 1 2287
+ 2293 17
= 2292 2294
imp 2295 89
all 2296
imp 2297 89
imp 2298 89
imp 2291 2299
imp 2300 89
* 820 2285
s 2302
= 7 2303
imp 2304 89
all 2305
imp 2306 89
* 1 2303
+ 2308 5
= 2292 2309
imp 2310 89
all 2311
imp 2312 89
imp 2313 89
imp 2307 2314
imp 2315 89
+ 400 133
s 2317
= 754 2318
imp 2319 89
all 2320
imp 2321 89
+ 548 148
s 2323
= 59 2324
imp 2325 89
all 2326
imp 2327 89
= 1 2318
imp 764 2329
imp 2328 2330
all 2331
imp 2332 89
imp 2322 2333
imp 2334 89
s 154
* 5 2336
= 1 2337
imp 2335 2338
imp 2335 89
imp 2340 776
imp 2341 89
imp 2339 2342
imp 2343 89
imp 2316 2344
imp 2301 2345
imp 2284 2346
all 2347
all 2348
all 2349
* 319 908
s 2351
= 190 2352
imp 2353 89
all 2354
imp 2355 89
v n10
* 1 2352
+ 2358 17
= 2357 2359
imp 2360 89
all 2361
imp 2362 89
imp 2363 89
imp 2356 2364
imp 2365 89
* 820 908
s 2367
= 7 2368
imp 2369 89
all 2370
imp 2371 89
* 1 2368
+ 2373 5
= 2357 2374
imp 2375 89
all 2376
imp 2377 89
imp 2378 89
imp 2372 2379
imp 2380 89
imp 2381 2344
imp 2366 2382
imp 2284 2383
all 2384
all 2385
all 2386
* 1 17
= 133 2388
imp 2387 2389
imp 2350 2390
imp 2280 2391
imp 2265 2392
imp 2250 2393
imp 2235 2394
all 2395
all 2396
all 2397
all 2398
all 2399
all 2400
all 2401
all 2402
all 2403
imp 2404 89
imp 752 2405
imp 2406 89
imp 304 452
imp 978 2408
all 2409
imp 2410 304
imp 2187 2411
imp 265 2412
all 2413
all 2414
* 51 5
s 2416
= 754 2417
imp 2418 89
all 2419
imp 2420 89
* 1 2417
+ 2422 51
= 17 2423
imp 2424 89
all 2425
imp 2426 89
imp 2427 89
imp 2421 2428
imp 2429 89
= 190 0
imp 2431 89
all 2432
imp 2433 89
* 189 5
s 2435
+ 2436 1
s 189
* 2438 133
s 2439
= 2437 2440
imp 2441 89
all 2442
imp 2443 89
* 1 2440
+ 2445 2435
= 148 2446
imp 2447 89
all 2448
imp 2449 89
imp 2450 89
imp 2444 2451
imp 2452 89
imp 361 2453
imp 2434 2454
all 2455
all 2456
imp 2430 89
imp 2457 2458
imp 2459 89
imp 2460 89
imp 2430 2461
imp 2462 89
imp 2463 89
all 2464
imp 2465 89
imp 2466 89
all 2467
imp 2468 89
* 189 726
s 2470
= 7 2471
imp 2472 89
all 2473
imp 2474 89
* 1 2471
+ 2476 5
= 908 2477
imp 2478 89
all 2479
imp 2480 89
imp 2481 89
imp 2475 2482
imp 2483 89
imp 2484 564
imp 547 2485
all 2486
all 2487
= 400 679
imp 2489 89
all 2490
imp 2491 89
imp 2492 89
imp 677 2493
imp 2494 89
imp 2495 564
imp 1910 2496
imp 2488 2497
all 2498
all 2499
all 2500
all 2501
all 2502
all 2503
all 2504
imp 719 2454
all 2506
all 2507
imp 715 89
imp 2508 2509
imp 2510 89
imp 2511 89
imp 2430 2512
imp 2513 89
imp 2514 89
all 2515
imp 2516 89
imp 2517 89
all 2518
imp 2519 89
s 548
= 190 2521
imp 2522 89
all 2523
imp 2524 89
imp 2525 2454
all 2526
all 2527
* 597 133
s 2529
+ 2530 1
s 597
* 2532 5
s 2533
= 2531 2534
imp 2535 89
all 2536
imp 2537 89
* 1 2534
+ 2539 2529
= 17 2540
imp 2541 89
all 2542
imp 2543 89
imp 2544 89
imp 2538 2545
imp 2546 89
imp 2547 89
imp 2528 2548
imp 2549 89
imp 2550 89
imp 2430 2551
imp 2552 89
imp 2553 89
all 2554
imp 2555 89
imp 2556 89
all 2557
imp 2558 89
imp 2520 2559
all 2560
all 2561
imp 2520 89
all 2563
imp 2564 89
all 2565
= 701 2417
imp 2567 89
all 2568
imp 2569 89
+ 2422 133
= 17 2571
imp 2572 89
all 2573
imp 2574 89
imp 2575 89
imp 2570 2576
imp 2577 89
imp 2578 89
imp 2457 2579
imp 2580 89
imp 2581 89
imp 2430 2582
imp 2583 89
imp 2584 89
all 2585
imp 2586 89
imp 2587 89
all 2588
imp 2589 89
imp 2590 763
all 2591
= 701 2534
imp 2593 89
all 2594
imp 2595 89
+ 2539 133
= 17 2597
imp 2598 89
all 2599
imp 2600 89
imp 2601 89
imp 2596 2602
imp 2603 89
imp 2604 89
imp 2528 2605
imp 2606 89
imp 2607 89
imp 2430 2608
imp 2609 89
imp 2610 89
all 2611
imp 2612 89
imp 2613 89
all 2614
imp 2615 89
= 190 555
imp 2617 89
all 2618
imp 2619 89
imp 2620 2454
all 2621
all 2622
* 599 5
s 2624
= 701 2625
imp 2626 89
all 2627
imp 2628 89
* 1 2625
+ 2630 133
= 17 2631
imp 2632 89
all 2633
imp 2634 89
imp 2635 89
imp 2629 2636
imp 2637 89
imp 2638 89
imp 2623 2639
imp 2640 89
imp 2641 89
imp 2430 2642
imp 2643 89
imp 2644 89
all 2645
imp 2646 89
imp 2647 89
all 2648
imp 2649 89
* 189 1
= 5 2651
imp 2652 89
imp 2650 2653
imp 2654 89
imp 2655 89
all 2656
imp 2657 89
imp 2616 2658
all 2659
all 2660
imp 856 138
imp 2520 2662
all 2663
all 2664
imp 978 2665
all 2666
= 598 2625
imp 2668 89
all 2669
imp 2670 89
+ 2630 148
= 17 2672
imp 2673 89
all 2674
imp 2675 89
imp 2676 89
imp 2671 2677
imp 2678 89
imp 2679 89
imp 2623 2680
imp 2681 89
imp 2682 89
imp 2430 2683
imp 2684 89
imp 2685 89
all 2686
imp 2687 89
imp 2688 89
all 2689
imp 2690 89
imp 2650 125
imp 2691 2692
all 2693
all 2694
all 2695
s 555
+ 2697 1
= 2698 548
imp 2699 89
all 2700
imp 2701 89
imp 2702 1944
+ 548 1
= 2704 555
imp 2705 89
all 2706
imp 2707 89
+ 908 133
= 2709 2357
v n15
= 190 2711
imp 2712 89
all 2713
imp 2714 89
imp 2715 2454
all 2716
all 2717
+ 599 1
v n13
s 2720
* 2721 5
s 2722
= 2719 2723
imp 2724 89
all 2725
imp 2726 89
* 1 2723
+ 2728 400
= 17 2729
imp 2730 89
all 2731
imp 2732 89
imp 2733 89
imp 2727 2734
imp 2735 89
imp 2736 89
imp 2718 2737
imp 2738 89
imp 2739 89
imp 2430 2740
imp 2741 89
imp 2742 89
all 2743
imp 2744 89
imp 2745 89
all 2746
imp 2747 89
v n14
= 190 2749
imp 2750 89
all 2751
imp 2752 89
imp 2753 2454
all 2754
all 2755
s 2292
* 2757 5
s 2758
= 598 2759
imp 2760 89
all 2761
imp 2762 89
* 1 2759
+ 2764 148
= 17 2765
imp 2766 89
all 2767
imp 2768 89
imp 2769 89
imp 2763 2770
imp 2771 89
imp 2772 89
imp 2756 2773
imp 2774 89
imp 2775 89
imp 2430 2776
imp 2777 89
imp 2778 89
all 2779
imp 2780 89
imp 2781 89
all 2782
imp 2783 89
= 190 726
imp 2785 89
all 2786
imp 2787 89
imp 2788 2454
all 2789
all 2790
* 2521 5
s 2792
= 701 2793
imp 2794 89
all 2795
imp 2796 89
* 1 2793
+ 2798 133
= 17 2799
imp 2800 89
all 2801
imp 2802 89
imp 2803 89
imp 2797 2804
imp 2805 89
imp 2806 89
imp 2791 2807
imp 2808 89
imp 2809 89
imp 2430 2810
imp 2811 89
imp 2812 89
all 2813
imp 2814 89
imp 2815 89
all 2816
imp 2817 89
* 59 726
= 2819 17
imp 2820 89
imp 2818 2821
imp 2822 89
imp 2823 89
imp 2784 2824
imp 2825 89
imp 2826 89
imp 2748 2827
imp 2828 89
imp 2829 89
imp 2710 2830
imp 2831 89
imp 2832 89
all 2833
imp 2834 89
imp 2835 89
all 2836
imp 2837 89
imp 2838 89
all 2839
imp 2840 89
imp 2841 89
all 2842
imp 2843 89
imp 2708 2844
imp 2845 89
imp 2703 2846
imp 2847 89
= 2317 548
= 190 2285
imp 2850 89
all 2851
imp 2852 89
imp 2853 2454
all 2854
all 2855
s 908
* 2857 5
s 2858
= 2719 2859
imp 2860 89
all 2861
imp 2862 89
* 1 2859
+ 2864 400
= 17 2865
imp 2866 89
all 2867
imp 2868 89
imp 2869 89
imp 2863 2870
imp 2871 89
imp 2872 89
imp 2856 2873
imp 2874 89
imp 2875 89
imp 2430 2876
imp 2877 89
imp 2878 89
all 2879
imp 2880 89
imp 2881 89
all 2882
imp 2883 89
= 190 2357
imp 2885 89
all 2886
imp 2887 89
imp 2888 2454
all 2889
all 2890
s 726
* 2892 5
s 2893
= 598 2894
imp 2895 89
all 2896
imp 2897 89
* 1 2894
+ 2899 148
= 17 2900
imp 2901 89
all 2902
imp 2903 89
imp 2904 89
imp 2898 2905
imp 2906 89
imp 2907 89
imp 2891 2908
imp 2909 89
imp 2910 89
imp 2430 2911
imp 2912 89
imp 2913 89
all 2914
imp 2915 89
imp 2916 89
all 2917
imp 2918 89
* 59 148
= 2920 17
imp 2818 2921
imp 2919 2922
imp 2884 2923
imp 2849 2924
imp 2848 2925
all 2926
all 2927
all 2928
all 2929
all 2930
all 2931
all 2932
imp 2520 852
imp 261 2934
all 2935
all 2936
+ 726 548
= 190 2938
imp 2939 89
all 2940
imp 2941 89
imp 2942 2454
all 2943
all 2944
* 2324 5
s 2946
= 701 2947
imp 2948 89
all 2949
imp 2950 89
* 1 2947
+ 2952 133
= 17 2953
imp 2954 89
all 2955
imp 2956 89
imp 2957 89
imp 2951 2958
imp 2959 89
imp 2960 89
imp 2945 2961
imp 2962 89
imp 2963 89
imp 2430 2964
imp 2965 89
imp 2966 89
all 2967
imp 2968 89
imp 2969 89
all 2970
imp 2971 89
imp 2972 856
all 2973
all 2974
imp 2520 2975
all 2976
all 2977
= 598 2793
imp 2979 89
all 2980
imp 2981 89
+ 2798 148
= 17 2983
imp 2984 89
all 2985
imp 2986 89
imp 2987 89
imp 2982 2988
imp 2989 89
imp 2990 89
imp 2791 2991
imp 2992 89
imp 2993 89
imp 2430 2994
imp 2995 89
imp 2996 89
all 2997
imp 2998 89
imp 2999 89
all 3000
imp 3001 89
imp 2650 852
imp 3002 3003
all 3004
all 3005
imp 129 3006
all 3007
all 3008
imp 2520 856
all 3010
imp 129 3011
imp 261 3012
all 3013
all 3014
= 754 400
imp 3016 89
all 3017
imp 3018 89
= 1 400
imp 764 3020
imp 1364 3021
all 3022
imp 3023 89
imp 3019 3024
imp 3025 89
= 598 400
imp 3027 89
all 3028
imp 3029 89
+ 400 1
= 3031 17
imp 3032 89
all 3033
imp 3034 89
= 1870 5
imp 1302 212
= 149 17
imp 3038 89
all 3039
imp 3040 89
+ 555 133
= 3042 400
= 2719 2894
imp 3044 89
all 3045
imp 3046 89
+ 2899 400
= 17 3048
imp 3049 89
all 3050
imp 3051 89
imp 3052 89
imp 3047 3053
imp 3054 89
imp 3055 89
imp 2891 3056
imp 3057 89
imp 3058 89
imp 2430 3059
imp 3060 89
imp 3061 89
all 3062
imp 3063 89
imp 3064 89
all 3065
imp 3066 89
= 190 2292
imp 3068 89
all 3069
imp 3070 89
imp 3071 2454
all 3072
all 3073
s 2357
* 3075 5
s 3076
= 598 3077
imp 3078 89
all 3079
imp 3080 89
* 1 3077
+ 3082 148
= 17 3083
imp 3084 89
all 3085
imp 3086 89
imp 3087 89
imp 3081 3088
imp 3089 89
imp 3090 89
imp 3074 3091
imp 3092 89
imp 3093 89
imp 2430 3094
imp 3095 89
imp 3096 89
all 3097
imp 3098 89
imp 3099 89
all 3100
imp 3101 89
imp 2921 89
imp 2818 3103
imp 3104 89
imp 3105 89
imp 3102 3106
imp 3107 89
imp 3108 89
imp 3067 3109
imp 3110 89
imp 3111 89
imp 3043 3112
imp 3113 89
imp 3114 89
all 3115
imp 3116 89
imp 3117 89
all 3118
imp 3119 89
imp 3120 89
all 3121
imp 3122 89
imp 3123 89
all 3124
imp 3125 89
imp 3041 3126
imp 3127 89
imp 3037 3128
imp 3129 89
= 1120 5
imp 3131 89
all 3132
imp 3133 89
imp 3130 3134
imp 3036 3135
imp 3035 3136
imp 804 3137
imp 3030 3138
imp 3026 3139
all 3140
all 3141
all 3142
all 3143
all 3144
= 134 18
imp 3146 89
all 3147
imp 3148 89
s 1870
+ 3150 1
= 3151 133
imp 3152 89
all 3153
imp 3154 89
imp 3155 212
= 134 1870
imp 3157 89
all 3158
imp 3159 89
+ 548 133
+ 548 400
= 3161 3162
+ 2285 2357
= 190 3164
imp 3165 89
all 3166
imp 3167 89
imp 3168 2454
all 3169
all 3170
+ 908 726
s 3172
* 3173 5
s 3174
= 2719 3175
imp 3176 89
all 3177
imp 3178 89
* 1 3175
+ 3180 400
= 17 3181
imp 3182 89
all 3183
imp 3184 89
imp 3185 89
imp 3179 3186
imp 3187 89
imp 3188 89
imp 3171 3189
imp 3190 89
imp 3191 89
imp 2430 3192
imp 3193 89
imp 3194 89
all 3195
imp 3196 89
imp 3197 89
all 3198
imp 3199 89
= 598 2859
imp 3201 89
all 3202
imp 3203 89
+ 2864 148
= 17 3205
imp 3206 89
all 3207
imp 3208 89
imp 3209 89
imp 3204 3210
imp 3211 89
imp 3212 89
imp 2856 3213
imp 3214 89
imp 3215 89
imp 2430 3216
imp 3217 89
imp 3218 89
all 3219
imp 3220 89
imp 3221 89
all 3222
imp 3223 89
imp 3224 3106
imp 3225 89
imp 3226 89
imp 3200 3227
imp 3228 89
imp 3229 89
imp 3163 3230
imp 3231 89
imp 3232 89
all 3233
imp 3234 89
imp 3235 89
all 3236
imp 3237 89
imp 3238 89
all 3239
imp 3240 89
imp 3241 89
all 3242
imp 3243 89
imp 3160 3244
imp 3245 89
imp 3156 3246
imp 3247 89
= 1153 5
imp 3249 89
all 3250
imp 3251 89
imp 3248 3252
all 3253
imp 3149 3254
imp 459 3255
imp 1910 3256
imp 1455 3257
all 3258
all 3259
all 3260
= 3031 548
imp 3262 89
all 3263
imp 3264 89
= 2161 400
imp 3266 89
all 3267
imp 3268 89
imp 3269 89
imp 978 3270
all 3271
= 69 133
+ 555 548
= 8 3274
imp 3275 89
all 3276
imp 3277 89
imp 404 3278
imp 3278 404
imp 3280 89
imp 3279 3281
imp 3282 89
imp 978 3283
all 3284
= 8 555
imp 3286 89
all 3287
imp 3288 89
imp 533 3289
imp 3289 533
imp 3291 89
imp 3290 3292
imp 3293 89
imp 978 3294
all 3295
s 3162
+ 3297 1
= 3298 548
imp 3299 89
all 3300
imp 3301 89
imp 3302 212
= 2704 3162
imp 3304 89
all 3305
imp 3306 89
= 2709 3172
+ 2749 2720
= 190 3309
imp 3310 89
all 3311
imp 3312 89
imp 3313 2454
all 3314
all 3315
+ 2292 2285
s 3317
* 3318 5
s 3319
= 2719 3320
imp 3321 89
all 3322
imp 3323 89
* 1 3320
+ 3325 400
= 17 3326
imp 3327 89
all 3328
imp 3329 89
imp 3330 89
imp 3324 3331
imp 3332 89
imp 3333 89
imp 3316 3334
imp 3335 89
imp 3336 89
imp 2430 3337
imp 3338 89
imp 3339 89
all 3340
imp 3341 89
imp 3342 89
all 3343
imp 3344 89
imp 2784 3106
imp 3346 89
imp 3347 89
imp 3345 3348
imp 3349 89
imp 3350 89
imp 3308 3351
imp 3352 89
imp 3353 89
all 3354
imp 3355 89
imp 3356 89
all 3357
imp 3358 89
imp 3359 89
all 3360
imp 3361 89
imp 3362 89
all 3363
imp 3364 89
imp 3307 3365
imp 3366 89
imp 3303 3367
imp 3368 89
= 1153 169
imp 3370 89
all 3371
imp 3372 89
imp 3369 3373
imp 3296 3374
imp 3285 3375
imp 3273 3376
imp 3272 3377
imp 395 3378
imp 3265 3379
all 3380
all 3381
all 3382
all 3383
all 3384
all 3385
imp 2520 265
all 3387
all 3388
= 701 17
imp 3390 89
all 3391
imp 3392 89
imp 3393 212
imp 2919 3106
imp 3395 89
imp 3396 89
imp 2884 3397
imp 3398 89
imp 3399 89
imp 2849 3400
imp 3401 89
imp 3402 89
all 3403
imp 3404 89
imp 3405 89
all 3406
imp 3407 89
imp 3408 89
all 3409
imp 3410 89
imp 3411 89
all 3412
imp 3413 89
imp 411 3414
imp 3415 89
imp 3394 3416
imp 3417 89
imp 3418 265
imp 411 3419
all 3420
all 3421
all 3422
= 149 169
imp 3424 89
all 3425
imp 3426 89
imp 529 3427
imp 3369 3428
imp 3296 3429
imp 3285 3430
imp 3273 3431
imp 3272 3432
imp 395 3433
imp 3265 3434
all 3435
all 3436
all 3437
all 3438
all 3439
all 3440
imp 3441 89
imp 3386 3442
imp 3443 89
imp 3444 89
imp 2407 3445
imp 3446 89
imp 3447 89
imp 2220 3448
imp 3449 89
= 5 1584
imp 3451 89
imp 3452 2105
imp 3453 89
all 3454
imp 3455 89
all 3456
* 5 400
s 3458
+ 3459 1
= 3460 2440
imp 3461 89
all 3462
imp 3463 89
+ 2445 3458
= 148 3465
imp 3466 89
all 3467
imp 3468 89
imp 3469 89
imp 3464 3470
imp 3471 89
imp 361 3472
imp 2434 3473
all 3474
all 3475
imp 3476 2458
imp 3477 89
imp 3478 89
imp 2430 3479
imp 3480 89
imp 3481 89
all 3482
imp 3483 89
imp 3484 89
all 3485
imp 3486 89
all 3487
* 5 555
s 3489
+ 3490 1
= 3491 2440
imp 3492 89
all 3493
imp 3494 89
+ 2445 3489
= 148 3496
imp 3497 89
all 3498
imp 3499 89
imp 3500 89
imp 3495 3501
imp 3502 89
imp 361 3503
imp 719 3504
all 3505
all 3506
imp 3507 2509
imp 3508 89
imp 3509 89
imp 2430 3510
imp 3511 89
imp 3512 89
all 3513
imp 3514 89
imp 3515 89
all 3516
imp 3517 89
imp 2525 3504
all 3519
all 3520
* 133 400
s 3522
+ 3523 1
= 3524 2534
imp 3525 89
all 3526
imp 3527 89
+ 2539 3522
= 17 3529
imp 3530 89
all 3531
imp 3532 89
imp 3533 89
imp 3528 3534
imp 3535 89
imp 3536 89
imp 3521 3537
imp 3538 89
imp 3539 89
imp 2430 3540
imp 3541 89
imp 3542 89
all 3543
imp 3544 89
imp 3545 89
all 3546
imp 3547 89
imp 3518 3548
all 3549
all 3550
all 3551
imp 3518 89
all 3553
imp 3554 89
all 3555
all 3556
* 5 548
s 3558
+ 3559 1
= 3560 2440
imp 3561 89
all 3562
imp 3563 89
+ 2445 3558
= 148 3565
imp 3566 89
all 3567
imp 3568 89
imp 3569 89
imp 3564 3570
imp 3571 89
imp 361 3572
imp 2434 3573
all 3574
all 3575
imp 3576 2579
imp 3577 89
imp 3578 89
imp 2430 3579
imp 3580 89
imp 3581 89
all 3582
imp 3583 89
imp 3584 89
all 3585
imp 3586 89
imp 3587 763
all 3588
all 3589
imp 3521 2605
imp 3591 89
imp 3592 89
imp 2430 3593
imp 3594 89
imp 3595 89
all 3596
imp 3597 89
imp 3598 89
all 3599
imp 3600 89
* 5 726
s 3602
+ 3603 1
= 3604 2440
imp 3605 89
all 3606
imp 3607 89
+ 2445 3602
= 148 3609
imp 3610 89
all 3611
imp 3612 89
imp 3613 89
imp 3608 3614
imp 3615 89
imp 361 3616
imp 2620 3617
all 3618
all 3619
imp 3620 2639
imp 3621 89
imp 3622 89
imp 2430 3623
imp 3624 89
imp 3625 89
all 3626
imp 3627 89
imp 3628 89
all 3629
imp 3630 89
* 1 133
= 5 3632
imp 3633 89
imp 3631 3634
imp 3635 89
imp 3636 89
all 3637
imp 3638 89
imp 3601 3639
all 3640
all 3641
all 3642
imp 3620 2680
imp 3644 89
imp 3645 89
imp 2430 3646
imp 3647 89
imp 3648 89
all 3649
imp 3650 89
imp 3651 89
all 3652
imp 3653 89
imp 3631 125
imp 3654 3655
all 3656
all 3657
all 3658
all 3659
* 5 908
s 3661
+ 3662 1
= 3663 2440
imp 3664 89
all 3665
imp 3666 89
+ 2445 3661
= 148 3668
imp 3669 89
all 3670
imp 3671 89
imp 3672 89
imp 3667 3673
imp 3674 89
imp 361 3675
imp 719 3676
all 3677
all 3678
imp 3679 2509
imp 3680 89
imp 3681 89
imp 2430 3682
imp 3683 89
imp 3684 89
all 3685
imp 3686 89
imp 3687 89
all 3688
imp 3689 89
imp 2942 3676
all 3691
all 3692
* 400 133
s 3694
+ 3695 1
= 3696 2947
imp 3697 89
all 3698
imp 3699 89
+ 2952 3694
= 17 3701
imp 3702 89
all 3703
imp 3704 89
imp 3705 89
imp 3700 3706
imp 3707 89
imp 3708 89
imp 3693 3709
imp 3710 89
imp 3711 89
imp 2430 3712
imp 3713 89
imp 3714 89
all 3715
imp 3716 89
imp 3717 89
all 3718
imp 3719 89
imp 3690 3720
all 3721
all 3722
imp 3518 3723
all 3724
all 3725
all 3726
= 0 0
imp 207 3728
+ 148 133
= 3730 400
= 190 908
imp 3732 89
all 3733
imp 3734 89
imp 3735 2454
all 3736
all 3737
* 2697 5
s 3739
= 598 3740
imp 3741 89
all 3742
imp 3743 89
* 1 3740
+ 3745 148
= 17 3746
imp 3747 89
all 3748
imp 3749 89
imp 3750 89
imp 3744 3751
imp 3752 89
imp 3753 89
imp 3738 3754
imp 3755 89
imp 3756 89
imp 2430 3757
imp 3758 89
imp 3759 89
all 3760
imp 3761 89
imp 3762 89
all 3763
imp 3764 89
* 59 0
= 3766 17
imp 3767 89
imp 2818 3768
imp 3769 89
imp 3770 89
imp 3765 3771
imp 3772 89
imp 3773 89
imp 3067 3774
imp 3775 89
imp 3776 89
imp 3731 3777
imp 3778 89
imp 3779 89
all 3780
imp 3781 89
imp 3782 89
all 3783
imp 3784 89
imp 3785 89
all 3786
imp 3787 89
imp 3788 89
all 3789
imp 3790 89
imp 225 3791
imp 3792 89
imp 3729 3793
imp 3794 89
imp 207 3795
all 3796
all 3797
imp 2921 2848
imp 2818 3799
imp 2919 3800
imp 2884 3801
imp 2849 3802
all 3803
all 3804
all 3805
all 3806
all 3807
all 3808
all 3809
= 7 0
imp 3811 89
all 3812
imp 3813 89
= 51 0
imp 3814 3815
+ 0 133
= 3817 148
= 2719 3740
imp 3819 89
all 3820
imp 3821 89
+ 3745 400
= 17 3823
imp 3824 89
all 3825
imp 3826 89
imp 3827 89
imp 3822 3828
imp 3829 89
imp 3830 89
imp 3738 3831
imp 3832 89
imp 3833 89
imp 2430 3834
imp 3835 89
imp 3836 89
all 3837
imp 3838 89
imp 3839 89
all 3840
imp 3841 89
= 598 2417
imp 3843 89
all 3844
imp 3845 89
+ 2422 148
= 17 3847
imp 3848 89
all 3849
imp 3850 89
imp 3851 89
imp 3846 3852
imp 3853 89
imp 3854 89
imp 2457 3855
imp 3856 89
imp 3857 89
imp 2430 3858
imp 3859 89
imp 3860 89
all 3861
imp 3862 89
imp 3863 89
all 3864
imp 3865 89
* 59 51
= 3867 17
imp 3868 89
imp 2818 3869
imp 3870 89
imp 3871 89
imp 3866 3872
imp 3873 89
imp 3874 89
imp 3842 3875
imp 3876 89
imp 3877 89
imp 3818 3878
imp 3879 89
imp 3880 89
all 3881
imp 3882 89
imp 3883 89
all 3884
imp 3885 89
imp 3886 89
all 3887
imp 3888 89
imp 3889 89
all 3890
imp 3891 89
imp 112 3892
imp 3893 89
imp 3816 3894
imp 3895 89
all 3896
+ 319 17
= 3898 148
= 2719 148
imp 3900 89
all 3901
imp 3902 89
imp 3903 1051
= 149 400
imp 3905 89
all 3906
imp 3907 89
= 3042 726
= 190 2720
imp 3910 89
all 3911
imp 3912 89
imp 3913 2454
all 3914
all 3915
s 2285
* 3917 5
s 3918
= 2719 3919
imp 3920 89
all 3921
imp 3922 89
* 1 3919
+ 3924 400
= 17 3925
imp 3926 89
all 3927
imp 3928 89
imp 3929 89
imp 3923 3930
imp 3931 89
imp 3932 89
imp 3916 3933
imp 3934 89
imp 3935 89
imp 2430 3936
imp 3937 89
imp 3938 89
all 3939
imp 3940 89
imp 3941 89
all 3942
imp 3943 89
* 59 400
= 3945 17
imp 3946 89
imp 2818 3947
imp 3948 89
imp 3949 89
imp 3102 3950
imp 3951 89
imp 3952 89
imp 3944 3953
imp 3954 89
imp 3955 89
imp 3909 3956
imp 3957 89
imp 3958 89
all 3959
imp 3960 89
imp 3961 89
all 3962
imp 3963 89
imp 3964 89
all 3965
imp 3966 89
imp 3967 89
all 3968
imp 3969 89
imp 3908 3970
imp 3971 89
imp 3904 3972
imp 3973 89
= 2719 597
imp 3975 89
all 3976
imp 3977 89
imp 3978 212
+ 2697 133
= 3980 726
= 190 2757
imp 3982 89
all 3983
imp 3984 89
imp 3985 2454
all 3986
all 3987
s 3075
* 3989 5
s 3990
= 598 3991
imp 3992 89
all 3993
imp 3994 89
* 1 3991
+ 3996 148
= 17 3997
imp 3998 89
all 3999
imp 4000 89
imp 4001 89
imp 3995 4002
imp 4003 89
imp 4004 89
imp 3988 4005
imp 4006 89
imp 4007 89
imp 2430 4008
imp 4009 89
imp 4010 89
all 4011
imp 4012 89
imp 4013 89
all 4014
imp 4015 89
imp 4016 3106
imp 4017 89
imp 4018 89
imp 3944 4019
imp 4020 89
imp 4021 89
imp 3981 4022
imp 4023 89
imp 4024 89
all 4025
imp 4026 89
imp 4027 89
all 4028
imp 4029 89
imp 4030 89
all 4031
imp 4032 89
imp 4033 89
all 4034
imp 4035 89
imp 3030 4036
imp 4037 89
imp 3979 4038
imp 4039 89
s 599
+ 4041 1
= 4042 597
imp 4043 89
all 4044
imp 4045 89
imp 4046 237
= 3980 2892
= 190 2721
imp 4049 89
all 4050
imp 4051 89
imp 4052 2454
all 4053
all 4054
s 3917
* 4056 5
s 4057
= 2719 4058
imp 4059 89
all 4060
imp 4061 89
* 1 4058
+ 4063 400
= 17 4064
imp 4065 89
all 4066
imp 4067 89
imp 4068 89
imp 4062 4069
imp 4070 89
imp 4071 89
imp 4055 4072
imp 4073 89
imp 4074 89
imp 2430 4075
imp 4076 89
imp 4077 89
all 4078
imp 4079 89
imp 4080 89
all 4081
imp 4082 89
+ 400 148
* 59 4084
= 4085 17
imp 4086 89
imp 2818 4087
imp 4088 89
imp 4089 89
imp 4016 4090
imp 4091 89
imp 4092 89
imp 4083 4093
imp 4094 89
imp 4095 89
imp 4048 4096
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
imp 4107 89
all 4108
imp 4109 89
imp 603 4110
imp 4111 89
imp 4047 4112
imp 4113 89
imp 4040 4114
imp 3974 4115
imp 3899 4116
all 4117
all 4118
all 4119
all 4120
all 4121
imp 3418 212
imp 3393 4123
all 4124
all 4125
all 4126
imp 1679 1051
= 134 148
imp 4129 89
all 4130
imp 4131 89
= 3161 555
= 2719 3077
imp 4134 89
all 4135
imp 4136 89
+ 3082 400
= 17 4138
imp 4139 89
all 4140
imp 4141 89
imp 4142 89
imp 4137 4143
imp 4144 89
imp 4145 89
imp 3074 4146
imp 4147 89
imp 4148 89
imp 2430 4149
imp 4150 89
imp 4151 89
all 4152
imp 4153 89
imp 4154 89
all 4155
imp 4156 89
imp 3224 3950
imp 4158 89
imp 4159 89
imp 4157 4160
imp 4161 89
imp 4162 89
imp 4133 4163
imp 4164 89
imp 4165 89
all 4166
imp 4167 89
imp 4168 89
all 4169
imp 4170 89
imp 4171 89
all 4172
imp 4173 89
imp 4174 89
all 4175
imp 4176 89
imp 4132 4177
imp 4178 89
imp 4128 4179
imp 4180 89
imp 1679 212
imp 4157 3227
imp 4183 89
imp 4184 89
imp 4133 4185
imp 4186 89
imp 4187 89
all 4188
imp 4189 89
imp 4190 89
all 4191
imp 4192 89
imp 4193 89
all 4194
imp 4195 89
imp 4196 89
all 4197
imp 4198 89
imp 4132 4199
imp 4200 89
imp 4182 4201
imp 4202 89
imp 4203 125
imp 4181 4204
all 4205
all 4206
all 4207
all 4208
imp 201 3815
= 3730 148
imp 3765 3872
imp 4212 89
imp 4213 89
imp 3842 4214
imp 4215 89
imp 4216 89
imp 4211 4217
imp 4218 89
imp 4219 89
all 4220
imp 4221 89
imp 4222 89
all 4223
imp 4224 89
imp 4225 89
all 4226
imp 4227 89
imp 4228 89
all 4229
imp 4230 89
imp 107 4231
imp 4232 89
imp 4210 4233
imp 4234 89
all 4235
= 598 319
imp 4237 89
all 4238
imp 4239 89
imp 4240 212
= 701 148
imp 4242 89
all 4243
imp 4244 89
+ 2521 133
= 4246 555
= 190 3917
imp 4248 89
all 4249
imp 4250 89
imp 4251 2454
all 4252
all 4253
s 2857
* 4255 5
s 4256
= 598 4257
imp 4258 89
all 4259
imp 4260 89
* 1 4257
+ 4262 148
= 17 4263
imp 4264 89
all 4265
imp 4266 89
imp 4267 89
imp 4261 4268
imp 4269 89
imp 4270 89
imp 4254 4271
imp 4272 89
imp 4273 89
imp 2430 4274
imp 4275 89
imp 4276 89
all 4277
imp 4278 89
imp 4279 89
all 4280
imp 4281 89
imp 4282 3106
imp 4283 89
imp 4284 89
imp 4157 4285
imp 4286 89
imp 4287 89
imp 4247 4288
imp 4289 89
imp 4290 89
all 4291
imp 4292 89
imp 4293 89
all 4294
imp 4295 89
imp 4296 89
all 4297
imp 4298 89
imp 4299 89
all 4300
imp 4301 89
imp 4245 4302
imp 4303 89
imp 4241 4304
imp 4305 89
+ 2532 1
= 4307 319
imp 4308 89
all 4309
imp 4310 89
imp 4311 237
= 701 597
imp 4313 89
all 4314
imp 4315 89
= 4246 2697
= 2719 3991
imp 4318 89
all 4319
imp 4320 89
+ 3996 400
= 17 4322
imp 4323 89
all 4324
imp 4325 89
imp 4326 89
imp 4321 4327
imp 4328 89
imp 4329 89
imp 3988 4330
imp 4331 89
imp 4332 89
imp 2430 4333
imp 4334 89
imp 4335 89
all 4336
imp 4337 89
imp 4338 89
all 4339
imp 4340 89
imp 4282 4090
imp 4342 89
imp 4343 89
imp 4341 4344
imp 4345 89
imp 4346 89
imp 4317 4347
imp 4348 89
imp 4349 89
all 4350
imp 4351 89
imp 4352 89
all 4353
imp 4354 89
imp 4355 89
all 4356
imp 4357 89
imp 4358 89
all 4359
imp 4360 89
imp 4316 4361
imp 4362 89
imp 4312 4363
imp 4364 89
imp 4306 4365
imp 4181 4366
all 4367
all 4368
all 4369
all 4370
imp 3418 89
all 4372
imp 4373 89
all 4374
all 4375
= 18 133
= 598 17
imp 4378 89
all 4379
imp 4380 89
imp 4381 212
= 2317 555
imp 4157 3397
imp 4384 89
imp 4385 89
imp 4383 4386
imp 4387 89
imp 4388 89
all 4389
imp 4390 89
imp 4391 89
all 4392
imp 4393 89
imp 4394 89
all 4395
imp 4396 89
imp 4397 89
all 4398
imp 4399 89
imp 897 4400
imp 4401 89
imp 4382 4402
imp 4403 89
imp 4203 4404
imp 4377 4405
all 4406
all 4407
all 4408
all 4409
imp 3903 212
imp 3944 3109
imp 4412 89
imp 4413 89
imp 3909 4414
imp 4415 89
imp 4416 89
all 4417
imp 4418 89
imp 4419 89
all 4420
imp 4421 89
imp 4422 89
all 4423
imp 4424 89
imp 4425 89
all 4426
imp 4427 89
imp 3908 4428
imp 4429 89
imp 4411 4430
imp 4431 89
= 17 59
imp 4433 89
imp 4432 4434
imp 4435 89
imp 4436 89
imp 3002 4437
imp 4438 89
imp 4439 89
all 4440
imp 4441 89
imp 4442 89
all 4443
imp 4444 89
imp 4445 89
all 4446
imp 4447 89
all 4448
all 4449
imp 2702 212
imp 2748 3348
imp 4452 89
imp 4453 89
imp 2710 4454
imp 4455 89
imp 4456 89
all 4457
imp 4458 89
imp 4459 89
all 4460
imp 4461 89
imp 4462 89
all 4463
imp 4464 89
imp 4465 89
all 4466
imp 4467 89
imp 2708 4468
imp 4469 89
imp 4451 4470
imp 4471 89
= 148 59
imp 4473 89
imp 4472 4474
imp 4475 89
imp 4476 89
imp 2919 4477
imp 4478 89
imp 4479 89
all 4480
imp 4481 89
imp 4482 89
all 4483
imp 4484 89
imp 4432 4433
imp 3002 4486
imp 4485 4487
all 4488
all 4489
all 4490
all 4491
all 4492
+ 2521 1
= 4494 400
imp 4495 89
all 4496
imp 4497 89
imp 4498 212
+ 726 133
= 4500 908
= 2719 2759
imp 4502 89
all 4503
imp 4504 89
+ 2764 400
= 17 4506
imp 4507 89
all 4508
imp 4509 89
imp 4510 89
imp 4505 4511
imp 4512 89
imp 4513 89
imp 2756 4514
imp 4515 89
imp 4516 89
imp 2430 4517
imp 4518 89
imp 4519 89
all 4520
imp 4521 89
imp 4522 89
all 4523
imp 4524 89
= 598 3919
imp 4526 89
all 4527
imp 4528 89
+ 3924 148
= 17 4530
imp 4531 89
all 4532
imp 4533 89
imp 4534 89
imp 4529 4535
imp 4536 89
imp 4537 89
imp 3916 4538
imp 4539 89
imp 4540 89
imp 2430 4541
imp 4542 89
imp 4543 89
all 4544
imp 4545 89
imp 4546 89
all 4547
imp 4548 89
imp 4549 3106
imp 4550 89
imp 4551 89
imp 4525 4552
imp 4553 89
imp 4554 89
imp 4501 4555
imp 4556 89
imp 4557 89
all 4558
imp 4559 89
imp 4560 89
all 4561
imp 4562 89
imp 4563 89
all 4564
imp 4565 89
imp 4566 89
all 4567
imp 4568 89
imp 3265 4569
imp 4570 89
imp 4499 4571
imp 4572 89
imp 4573 4434
imp 4574 89
imp 4575 89
imp 3765 4576
imp 4577 89
imp 4578 89
all 4579
imp 4580 89
imp 4581 89
all 4582
imp 4583 89
imp 4584 129
imp 4181 4585
all 4586
all 4587
all 4588
all 4589
= 598 0
imp 4591 89
all 4592
imp 4593 89
imp 4594 212
= 2 148
imp 4596 89
all 4597
imp 4598 89
= 3817 555
imp 3866 3106
imp 4601 89
imp 4602 89
imp 4157 4603
imp 4604 89
imp 4605 89
imp 4600 4606
imp 4607 89
imp 4608 89
all 4609
imp 4610 89
imp 4611 89
all 4612
imp 4613 89
imp 4614 89
all 4615
imp 4616 89
imp 4617 89
all 4618
imp 4619 89
imp 4599 4620
imp 4621 89
imp 4595 4622
imp 4623 89
imp 4624 4434
imp 4625 89
imp 4626 89
imp 3866 4627
imp 4628 89
imp 4629 89
all 4630
imp 4631 89
imp 4632 89
all 4633
imp 4634 89
imp 4635 763
all 4636
all 4637
imp 411 222
imp 138 212
imp 4640 89
imp 4639 4641
imp 4642 89
imp 4643 89
all 4644
imp 4645 89
all 4646
all 4647
imp 4311 212
imp 4341 4285
imp 4650 89
imp 4651 89
imp 4317 4652
imp 4653 89
imp 4654 89
all 4655
imp 4656 89
imp 4657 89
all 4658
imp 4659 89
imp 4660 89
all 4661
imp 4662 89
imp 4663 89
all 4664
imp 4665 89
imp 4316 4666
imp 4667 89
imp 4649 4668
imp 4669 89
* 319 5
* 1 189
= 4671 4672
imp 4670 4673
imp 4181 4674
all 4675
all 4676
all 4677
all 4678
imp 3903 1031
* 59 548
= 4681 17
imp 4682 89
imp 2818 4683
imp 4684 89
imp 4685 89
imp 3102 4686
imp 4687 89
imp 4688 89
imp 3944 4689
imp 4690 89
imp 4691 89
imp 3909 4692
imp 4693 89
imp 4694 89
all 4695
imp 4696 89
imp 4697 89
all 4698
imp 4699 89
imp 4700 89
all 4701
imp 4702 89
imp 4703 89
all 4704
imp 4705 89
imp 3908 4706
imp 4707 89
imp 4680 4708
imp 4709 89
imp 3978 1051
imp 4016 3950
imp 4712 89
imp 4713 89
imp 3944 4714
imp 4715 89
imp 4716 89
imp 3981 4717
imp 4718 89
imp 4719 89
all 4720
imp 4721 89
imp 4722 89
all 4723
imp 4724 89
imp 4725 89
all 4726
imp 4727 89
imp 4728 89
all 4729
imp 4730 89
imp 3030 4731
imp 4732 89
imp 4711 4733
imp 4734 89
imp 3908 4129
= 3031 148
imp 4737 89
all 4738
imp 4739 89
imp 4740 212
imp 4741 89
imp 4736 4742
imp 4743 89
* 5 319
= 4745 70
imp 4744 4746
imp 4735 4747
imp 4710 4748
all 4749
all 4750
all 4751
all 4752
all 4753
+ 2357 51
= 190 4755
imp 4756 89
all 4757
imp 4758 89
imp 4759 2454
all 4760
all 4761
+ 726 51
s 4763
* 4764 5
s 4765
= 598 4766
imp 4767 89
all 4768
imp 4769 89
* 1 4766
+ 4771 148
= 17 4772
imp 4773 89
all 4774
imp 4775 89
imp 4776 89
imp 4770 4777
imp 4778 89
imp 4779 89
imp 4762 4780
imp 4781 89
imp 4782 89
imp 2430 4783
imp 4784 89
imp 4785 89
all 4786
imp 4787 89
imp 4788 89
all 4789
imp 4790 89
+ 548 51
= 2698 4792
imp 4793 89
all 4794
imp 4795 89
imp 4796 212
+ 4792 1
= 4798 555
imp 4799 89
all 4800
imp 4801 89
+ 908 51
+ 4803 133
= 4804 2357
+ 2749 51
= 190 4806
imp 4807 89
all 4808
imp 4809 89
imp 4810 2454
all 4811
all 4812
+ 2292 51
s 4814
* 4815 5
s 4816
= 598 4817
imp 4818 89
all 4819
imp 4820 89
* 1 4817
+ 4822 148
= 17 4823
imp 4824 89
all 4825
imp 4826 89
imp 4827 89
imp 4821 4828
imp 4829 89
imp 4830 89
imp 4813 4831
imp 4832 89
imp 4833 89
imp 2430 4834
imp 4835 89
imp 4836 89
all 4837
imp 4838 89
imp 4839 89
all 4840
imp 4841 89
imp 4842 3106
imp 4843 89
imp 4844 89
imp 2748 4845
imp 4846 89
imp 4847 89
imp 4805 4848
imp 4849 89
imp 4850 89
all 4851
imp 4852 89
imp 4853 89
all 4854
imp 4855 89
imp 4856 89
all 4857
imp 4858 89
imp 4859 89
all 4860
imp 4861 89
imp 4802 4862
imp 4863 89
imp 4797 4864
imp 4865 89
imp 4866 4474
imp 4867 89
imp 4868 89
imp 4791 4869
imp 4870 89
imp 4871 89
all 4872
imp 4873 89
imp 4874 89
all 4875
imp 4876 89
= 156 148
imp 3908 4878
imp 4740 1051
imp 4880 89
imp 4879 4881
imp 4882 89
imp 4472 4434
imp 4884 89
imp 4885 89
imp 2919 4886
imp 4887 89
imp 4888 89
all 4889
imp 4890 89
imp 4891 89
all 4892
imp 4893 89
imp 4894 4433
imp 4883 4895
imp 4877 4896
all 4897
all 4898
all 4899
all 4900
all 4901
imp 4643 300
all 4903
all 4904
all 4905
= 190 2697
imp 4907 89
all 4908
imp 4909 89
imp 4910 3617
all 4911
all 4912
* 4041 5
s 4914
= 701 4915
imp 4916 89
all 4917
imp 4918 89
* 1 4915
+ 4920 133
= 17 4921
imp 4922 89
all 4923
imp 4924 89
imp 4925 89
imp 4919 4926
imp 4927 89
imp 4928 89
imp 4913 4929
imp 4930 89
imp 4931 89
imp 2430 4932
imp 4933 89
imp 4934 89
all 4935
imp 4936 89
imp 4937 89
all 4938
imp 4939 89
* 5 133
= 1 4941
imp 4940 4942
imp 3654 4943
all 4944
all 4945
all 4946
all 4947
= 133 59
imp 4949 89
imp 4573 4950
imp 4951 89
imp 4952 89
imp 3765 4953
imp 4954 89
imp 4955 89
all 4956
imp 4957 89
imp 4958 89
all 4959
imp 4960 89
imp 3631 129
imp 4961 4962
all 4963
all 4964
all 4965
all 4966
imp 4181 4962
all 4968
all 4969
all 4970
all 4971
* 5 51
s 4973
+ 4974 1
= 4975 2440
imp 4976 89
all 4977
imp 4978 89
+ 2445 4973
= 148 4980
imp 4981 89
all 4982
imp 4983 89
imp 4984 89
imp 4979 4985
imp 4986 89
imp 361 4987
imp 547 4988
all 4989
all 4990
s 4671
= 754 4992
imp 4993 89
all 4994
imp 4995 89
* 1 4992
+ 4997 51
= 17 4998
imp 4999 89
all 5000
imp 5001 89
imp 5002 89
imp 4996 5003
imp 5004 89
imp 5005 89
imp 4991 5006
imp 5007 89
imp 5008 89
imp 2430 5009
imp 5010 89
imp 5011 89
all 5012
imp 5013 89
imp 5014 89
all 5015
imp 5016 89
all 5017
imp 4046 1031
imp 4016 4686
imp 5020 89
imp 5021 89
imp 4083 5022
imp 5023 89
imp 5024 89
imp 4048 5025
imp 5026 89
imp 5027 89
all 5028
imp 5029 89
imp 5030 89
all 5031
imp 5032 89
imp 5033 89
all 5034
imp 5035 89
imp 5036 89
all 5037
imp 5038 89
imp 603 5039
imp 5040 89
imp 5019 5041
imp 5042 89
= 17 8
imp 4040 5044
imp 3974 5045
imp 5043 5046
all 5047
all 5048
all 5049
all 5050
all 5051
imp 3518 265
all 5053
all 5054
imp 265 5055
all 5056
= 4307 133
imp 5058 89
all 5059
imp 5060 89
imp 5061 1051
= 134 597
imp 5063 89
all 5064
imp 5065 89
= 3161 2697
imp 4341 4160
imp 5068 89
imp 5069 89
imp 5067 5070
imp 5071 89
imp 5072 89
all 5073
imp 5074 89
imp 5075 89
all 5076
imp 5077 89
imp 5078 89
all 5079
imp 5080 89
imp 5081 89
all 5082
imp 5083 89
imp 5066 5084
imp 5085 89
imp 5062 5086
imp 5087 89
* 5 753
s 5089
+ 5090 1
= 5091 2440
imp 5092 89
all 5093
imp 5094 89
+ 2445 5089
= 148 5096
imp 5097 89
all 5098
imp 5099 89
imp 5100 89
imp 5095 5101
imp 5102 89
imp 361 5103
imp 2788 5104
all 5105
all 5106
imp 5107 2807
imp 5108 89
imp 5109 89
imp 2430 5110
imp 5111 89
imp 5112 89
all 5113
imp 5114 89
imp 5115 89
all 5116
imp 5117 89
imp 5118 129
imp 5088 5119
all 5120
all 5121
all 5122
all 5123
+ 148 51
s 5125
+ 5126 1
= 5127 133
imp 5128 89
all 5129
imp 5130 89
imp 5131 1051
= 134 5125
imp 5133 89
all 5134
imp 5135 89
+ 555 51
= 3161 5137
= 190 4814
imp 5139 89
all 5140
imp 5141 89
imp 5142 2454
all 5143
all 5144
s 4755
* 5146 5
s 5147
= 2719 5148
imp 5149 89
all 5150
imp 5151 89
* 1 5148
+ 5153 400
= 17 5154
imp 5155 89
all 5156
imp 5157 89
imp 5158 89
imp 5152 5159
imp 5160 89
imp 5161 89
imp 5145 5162
imp 5163 89
imp 5164 89
imp 2430 5165
imp 5166 89
imp 5167 89
all 5168
imp 5169 89
imp 5170 89
all 5171
imp 5172 89
imp 5173 4160
imp 5174 89
imp 5175 89
imp 5138 5176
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
imp 5136 5190
imp 5191 89
imp 5132 5192
imp 5193 89
imp 5194 5119
all 5195
all 5196
all 5197
all 5198
* 726 548
= 190 5200
imp 5201 89
all 5202
imp 5203 89
imp 5204 3676
all 5205
all 5206
* 548 148
s 5208
* 5209 5
s 5210
= 701 5211
imp 5212 89
all 5213
imp 5214 89
* 1 5211
+ 5216 133
= 17 5217
imp 5218 89
all 5219
imp 5220 89
imp 5221 89
imp 5215 5222
imp 5223 89
imp 5224 89
imp 5207 5225
imp 5226 89
imp 5227 89
imp 2430 5228
imp 5229 89
imp 5230 89
all 5231
imp 5232 89
imp 5233 89
all 5234
imp 5235 89
imp 3518 5236
all 5237
all 5238
imp 3518 5239
all 5240
all 5241
all 5242
= 190 51
imp 5244 89
all 5245
imp 5246 89
imp 5247 3473
all 5248
all 5249
s 2090
= 701 5251
imp 5252 89
all 5253
imp 5254 89
* 1 5251
+ 5256 133
= 17 5257
imp 5258 89
all 5259
imp 5260 89
imp 5261 89
imp 5255 5262
imp 5263 89
imp 5264 89
imp 5250 5265
imp 5266 89
imp 5267 89
imp 2430 5268
imp 5269 89
imp 5270 89
all 5271
imp 5272 89
imp 5273 89
all 5274
imp 5275 89
all 5276
= 190 753
imp 5278 89
all 5279
imp 5280 89
imp 5281 3473
all 5282
all 5283
* 133 133
s 5285
+ 5286 1
* 2118 5
s 5288
= 5287 5289
imp 5290 89
all 5291
imp 5292 89
* 1 5289
+ 5294 5285
= 17 5295
imp 5296 89
all 5297
imp 5298 89
imp 5299 89
imp 5293 5300
imp 5301 89
imp 5302 89
imp 5284 5303
imp 5304 89
imp 5305 89
imp 2430 5306
imp 5307 89
imp 5308 89
all 5309
imp 5310 89
imp 5311 89
all 5312
imp 5313 89
all 5314
* 753 133
+ 5316 51
s 5317
+ 5318 1
= 5319 133
imp 5320 89
all 5321
imp 5322 89
imp 5323 1051
= 134 5317
imp 5325 89
all 5326
imp 5327 89
* 753 548
+ 5329 51
= 3161 5330
* 753 2285
+ 5332 51
= 190 5333
imp 5334 89
all 5335
imp 5336 89
imp 5337 2454
all 5338
all 5339
* 753 908
+ 5341 51
s 5342
* 5343 5
s 5344
= 2719 5345
imp 5346 89
all 5347
imp 5348 89
* 1 5345
+ 5350 400
= 17 5351
imp 5352 89
all 5353
imp 5354 89
imp 5355 89
imp 5349 5356
imp 5357 89
imp 5358 89
imp 5340 5359
imp 5360 89
imp 5361 89
imp 2430 5362
imp 5363 89
imp 5364 89
all 5365
imp 5366 89
imp 5367 89
all 5368
imp 5369 89
imp 5370 4160
imp 5371 89
imp 5372 89
imp 5331 5373
imp 5374 89
imp 5375 89
all 5376
imp 5377 89
imp 5378 89
all 5379
imp 5380 89
imp 5381 89
all 5382
imp 5383 89
imp 5384 89
all 5385
imp 5386 89
imp 5328 5387
imp 5388 89
imp 5324 5389
imp 5390 89
s 2118
* 5 5392
s 5393
+ 5394 1
= 5395 2440
imp 5396 89
all 5397
imp 5398 89
+ 2445 5393
= 148 5400
imp 5401 89
all 5402
imp 5403 89
imp 5404 89
imp 5399 5405
imp 5406 89
imp 361 5407
imp 2620 5408
all 5409
all 5410
imp 5411 2639
imp 5412 89
imp 5413 89
imp 2430 5414
imp 5415 89
imp 5416 89
all 5417
imp 5418 89
imp 5419 89
all 5420
imp 5421 89
imp 5422 129
imp 5391 5423
all 5424
all 5425
all 5426
+ 4084 1
= 5428 2357
imp 5429 89
all 5430
imp 5431 89
* 599 2285
s 5433
= 701 5434
imp 5435 89
all 5436
imp 5437 89
* 1 5434
+ 5439 133
= 2292 5440
imp 5441 89
all 5442
imp 5443 89
imp 5444 89
imp 5438 5445
imp 5446 89
s 4084
* 5448 2285
s 5449
= 190 5450
imp 5451 89
all 5452
imp 5453 89
* 1 5450
+ 5455 17
= 2292 5456
imp 5457 89
all 5458
imp 5459 89
imp 5460 89
imp 5454 5461
imp 5462 89
+ 5448 1
= 5464 400
imp 5465 89
all 5466
imp 5467 89
imp 5468 212
= 3031 4084
imp 5470 89
all 5471
imp 5472 89
+ 726 555
= 4500 5474
+ 2720 2292
= 190 5476
imp 5477 89
all 5478
imp 5479 89
imp 5480 2454
all 5481
all 5482
s 3164
* 5484 5
s 5485
= 2719 5486
imp 5487 89
all 5488
imp 5489 89
* 1 5486
+ 5491 400
= 17 5492
imp 5493 89
all 5494
imp 5495 89
imp 5496 89
imp 5490 5497
imp 5498 89
imp 5499 89
imp 5483 5500
imp 5501 89
imp 5502 89
imp 2430 5503
imp 5504 89
imp 5505 89
all 5506
imp 5507 89
imp 5508 89
all 5509
imp 5510 89
imp 5511 4552
imp 5512 89
imp 5513 89
imp 5475 5514
imp 5515 89
imp 5516 89
all 5517
imp 5518 89
imp 5519 89
all 5520
imp 5521 89
imp 5522 89
all 5523
imp 5524 89
imp 5525 89
all 5526
imp 5527 89
imp 5473 5528
imp 5529 89
imp 5469 5530
imp 5531 89
= 25 169
imp 5533 89
all 5534
imp 5535 89
imp 5532 5536
imp 5463 5537
imp 5447 5538
imp 3908 5539
imp 5432 5540
all 5541
all 5542
all 5543
all 5544
all 5545
* 753 148
+ 5547 51
+ 5548 1
= 5549 400
imp 5550 89
all 5551
imp 5552 89
* 2532 548
s 5554
= 701 5555
imp 5556 89
all 5557
imp 5558 89
* 1 5555
+ 5560 133
= 555 5561
imp 5562 89
all 5563
imp 5564 89
imp 5565 89
imp 5559 5566
imp 5567 89
s 5548
* 5569 548
s 5570
= 190 5571
imp 5572 89
all 5573
imp 5574 89
* 1 5571
+ 5576 17
= 555 5577
imp 5578 89
all 5579
imp 5580 89
imp 5581 89
imp 5575 5582
imp 5583 89
imp 2788 5408
all 5585
all 5586
imp 5587 2807
imp 5588 89
imp 5589 89
imp 2430 5590
imp 5591 89
imp 5592 89
all 5593
imp 5594 89
imp 5595 89
all 5596
imp 5597 89
imp 5598 5536
imp 5584 5599
imp 5568 5600
imp 5553 5601
imp 5546 5602
all 5603
all 5604
all 5605
all 5606
all 5607
all 5608
all 5609
* 51 17
s 5611
= 754 5612
imp 5613 89
all 5614
imp 5615 89
* 1 5612
+ 5617 51
= 133 5618
imp 5619 89
all 5620
imp 5621 89
imp 5622 89
imp 5616 5623
imp 5624 89
* 753 17
s 5626
= 754 5627
imp 5628 89
all 5629
imp 5630 89
* 1 5627
+ 5632 51
= 133 5633
imp 5634 89
all 5635
imp 5636 89
imp 5637 89
imp 5631 5638
imp 5639 89
* 2118 17
s 5641
= 2134 5642
imp 5643 89
all 5644
imp 5645 89
* 1 5642
+ 5647 753
= 133 5648
imp 5649 89
all 5650
imp 5651 89
imp 5652 89
imp 5646 5653
imp 5654 89
= 190 420
imp 5656 89
all 5657
imp 5658 89
* 1 420
+ 5660 17
= 548 5661
imp 5662 89
all 5663
imp 5664 89
imp 5665 89
imp 5659 5666
imp 5667 89
* 820 400
s 5669
= 7 5670
imp 5671 89
all 5672
imp 5673 89
* 1 5670
+ 5675 5
= 548 5676
imp 5677 89
all 5678
imp 5679 89
imp 5680 89
imp 5674 5681
imp 5682 89
imp 5683 776
imp 5668 5684
imp 1809 5685
imp 1804 5686
imp 4245 5687
all 5688
all 5689
all 5690
= 5428 548
imp 5692 89
all 5693
imp 5694 89
* 599 555
s 5696
= 701 5697
imp 5698 89
all 5699
imp 5700 89
* 1 5697
+ 5702 133
= 726 5703
imp 5704 89
all 5705
imp 5706 89
imp 5707 89
imp 5701 5708
imp 5709 89
* 5448 555
s 5711
= 190 5712
imp 5713 89
all 5714
imp 5715 89
* 1 5712
+ 5717 17
= 726 5718
imp 5719 89
all 5720
imp 5721 89
imp 5722 89
imp 5716 5723
imp 5724 89
imp 5725 5537
imp 5710 5726
imp 3908 5727
imp 5695 5728
all 5729
all 5730
all 5731
all 5732
all 5733
imp 5422 207
imp 5668 5735
all 5736
all 5737
imp 265 5738
imp 225 5739
all 5740
imp 5734 5741
imp 5691 5742
imp 5655 5743
imp 5640 5744
imp 5625 5745
all 5746
all 5747
all 5748
hyp
mp 3450 5750 5750
mp 5749 5751 5750
intro 5752
intro 5753
imp 819 5735
all 5755
all 5756
imp 265 5757
imp 300 5758
imp 415 5759
all 5760
all 5761
= 7 6
imp 5763 89
all 5764
imp 5765 89
= 7 189
imp 5767 89
all 5768
imp 5769 89
imp 5770 5759
imp 1544 5735
all 5772
all 5773
imp 265 5774
imp 399 5775
imp 415 5776
all 5777
spec 5778 214 5750
spec 5771 1 5779
spec 107 214 5750
mp 5766 5780 5781
gen 5782
intro 5783
all 5771
imp 5761 5785
all 5786
imp 3814 5740
all 5788
ind 5761
spec 202 1 5750
imp 112 207
imp 2434 5792
= 701 5
imp 5794 89
all 5795
imp 5796 89
imp 129 5797
imp 3393 5798
all 5799
spec 146 214 5750
spec 5800 0 5801
spec 5793 1 5802
mp 3814 5803 5750
spec 112 1 5750
mp 112 5804 5805
mp 201 5791 5806
intro 5807
dne 5808
intro 5809
gen 5810
mp 5789 5790 5811
= 17 753
imp 5813 89
= 133 1584
imp 5815 89
imp 5816 1806
imp 5817 89
all 5818
spec 3456 17 5750
* 2438 726
s 5821
= 7 5822
imp 5823 89
all 5824
imp 5825 89
* 1 5822
+ 5827 5
= 908 5828
imp 5829 89
all 5830
imp 5831 89
imp 5832 89
imp 5826 5833
imp 5834 89
imp 5835 89
all 5836
* 189 908
s 5838
= 7 5839
imp 5840 89
all 5841
imp 5842 89
* 1 5839
+ 5844 5
= 2357 5845
imp 5846 89
all 5847
imp 5848 89
imp 5849 89
imp 5843 5850
imp 5851 89
imp 5852 89
all 5853
imp 5854 89
= 2285 354
imp 5856 89
all 5857
imp 5858 89
imp 5859 89
imp 343 5860
imp 5861 89
imp 5862 89
all 5863
imp 5864 89
all 5865
spec 371 555 5750
spec 5866 548 5867
spec 5855 214 5868
imp 4910 5408
all 5870
all 5871
imp 5872 4929
imp 5873 89
imp 5874 89
imp 2430 5875
imp 5876 89
imp 5877 89
all 5878
imp 5879 89
imp 5880 89
all 5881
imp 5882 89
imp 5883 89
all 5884
imp 719 5408
all 5886
all 5887
imp 5888 2509
imp 5889 89
imp 5890 89
imp 2430 5891
imp 5892 89
imp 5893 89
all 5894
imp 5895 89
imp 5896 89
all 5897
imp 5898 89
imp 5899 89
all 5900
imp 5901 89
spec 3556 5392 5750
spec 5902 6 5903
imp 5598 89
all 5905
spec 5902 17 5903
= 2698 5
imp 5908 89
all 5909
imp 5910 89
imp 2853 5408
all 5912
all 5913
s 1243
+ 5915 1
= 5916 2859
imp 5917 89
all 5918
imp 5919 89
+ 2864 1243
= 17 5921
imp 5922 89
all 5923
imp 5924 89
imp 5925 89
imp 5920 5926
imp 5927 89
imp 5928 89
imp 5914 5929
imp 5930 89
imp 5931 89
imp 2430 5932
imp 5933 89
imp 5934 89
all 5935
imp 5936 89
imp 5937 89
all 5938
imp 5939 89
= 2698 2859
imp 5941 89
all 5942
imp 5943 89
+ 2864 555
= 17 5945
imp 5946 89
all 5947
imp 5948 89
imp 5949 89
imp 5944 5950
imp 5951 89
imp 5952 89
imp 5914 5953
imp 5954 89
imp 5955 89
imp 2430 5956
imp 5957 89
imp 5958 89
all 5959
imp 5960 89
imp 5961 89
all 5962
imp 5963 89
imp 3071 5408
all 5965
all 5966
+ 2892 1
= 5968 3077
imp 5969 89
all 5970
imp 5971 89
+ 3082 726
= 17 5973
imp 5974 89
all 5975
imp 5976 89
imp 5977 89
imp 5972 5978
imp 5979 89
imp 5980 89
imp 5967 5981
imp 5982 89
imp 5983 89
imp 2430 5984
imp 5985 89
imp 5986 89
all 5987
imp 5988 89
imp 5989 89
all 5990
imp 5991 89
= 701 3077
imp 5993 89
all 5994
imp 5995 89
+ 3082 133
= 17 5997
imp 5998 89
all 5999
imp 6000 89
imp 6001 89
imp 5996 6002
imp 6003 89
imp 6004 89
imp 5967 6005
imp 6006 89
imp 6007 89
imp 2430 6008
imp 6009 89
imp 6010 89
all 6011
imp 6012 89
imp 6013 89
all 6014
imp 6015 89
= 400 1
imp 6016 6017
imp 5992 6018
imp 3913 5408
all 6020
all 6021
imp 6022 4538
imp 6023 89
imp 6024 89
imp 2430 6025
imp 6026 89
imp 6027 89
all 6028
imp 6029 89
imp 6030 89
all 6031
imp 6032 89
= 701 3919
imp 6034 89
all 6035
imp 6036 89
+ 3924 133
= 17 6038
imp 6039 89
all 6040
imp 6041 89
imp 6042 89
imp 6037 6043
imp 6044 89
imp 6045 89
imp 6022 6046
imp 6047 89
imp 6048 89
imp 2430 6049
imp 6050 89
imp 6051 89
all 6052
imp 6053 89
imp 6054 89
all 6055
imp 6056 89
imp 6057 125
imp 6033 6058
all 6059
imp 5411 2680
imp 6061 89
imp 6062 89
imp 2430 6063
imp 6064 89
imp 6065 89
all 6066
imp 6067 89
imp 6068 89
all 6069
imp 6070 89
imp 5422 125
imp 6071 6072
all 6073
all 6074
spec 3659 5392 5750
spec 6075 548 6076
spec 6060 148 6077
spec 6019 59 6078
mp 5964 6079 5750
imp 547 5408
all 6081
all 6082
* 400 148
s 6084
+ 6085 1
= 6086 4992
imp 6087 89
all 6088
imp 6089 89
+ 4997 6084
= 17 6091
imp 6092 89
all 6093
imp 6094 89
imp 6095 89
imp 6090 6096
imp 6097 89
imp 6098 89
imp 6083 6099
imp 6100 89
imp 6101 89
imp 2430 6102
imp 6103 89
imp 6104 89
all 6105
imp 6106 89
imp 6107 89
all 6108
imp 6109 89
+ 319 133
+ 597 148
= 6112 1
= 1 555
refl 548
law 6115
subst 6114 548 5317 5750 6116
+ 133 133
+ 51 6118
= 1 5548
= 5548 1
+ 6118 51
+ 148 148
+ 6123 51
= 6124 1
+ 51 133
+ 133 6126
+ 148 252
+ 51 149
= 6128 6129
+ 400 8
+ 5 3031
= 6131 6132
all 6133
spec 34 133 5750
spec 6134 51 6135
spec 6130 133 6136
+ 133 51
+ 133 6138
+ 148 5125
= 6140 149
+ 1 148
= 149 6142
spec 15 133 5750
spec 6143 51 6144
refl 6139
law 6146
subst 6141 6138 6126 6145 6147
+ 6123 1
+ 148 149
= 6149 6150
+ 511 1
= 6152 6131
all 6153
spec 23 133 5750
spec 6154 133 6155
spec 6151 51 6156
subst 6125 6139 6127 6148 6157
subst 6125 6127 6119 6137 6158
+ 1 51
= 5548 6160
= 5547 1
+ 51 51
* 6163 133
* 6163 148
= 6165 1
+ 786 786
+ 1511 1511
= 6168 1
+ 133 786
+ 148 1511
= 6171 149
spec 56 133 5750
refl 6170
law 6174
subst 6172 786 133 6173 6175
+ 1 1511
= 6168 6177
refl 6167
law 6179
subst 6178 786 133 6173 6180
subst 6169 6170 6118 6176 6181
* 6163 1
+ 55 55
= 6183 6184
+ 51 5
* 6186 1
+ 55 59
= 6187 6188
all 6189
spec 80 51 5750
spec 6190 51 6191
spec 6185 133 6192
subst 6166 6167 6118 6182 6193
* 1 148
= 5547 6195
= 1 6163
= 6163 1
+ 51 0
s 6199
= 6200 214
add0 51
law 6202
refl 6200
law 6204
subst 6201 6199 51 6203 6205
addS 51 0
law 6207
subst 6198 6200 753 6206 6208
refl 6163
law 6210
subst 6197 6163 753 6209 6211
refl 5316
law 6213
subst 6196 753 6163 6212 6214
subst 6162 6164 6118 6194 6215
refl 5317
law 6217
subst 6161 5316 6118 6216 6218
subst 6121 6122 6119 6159 6219
subst 6120 5317 6119 6220 6218
+ 6126 133
+ 51 148
+ 6223 1
= 6224 6129
+ 6186 1
+ 51 8
= 6226 6227
all 6228
spec 23 51 5750
spec 6229 133 6230
spec 6225 133 6231
= 6112 6142
= 597 1
= 1 5125
= 5125 1
+ 133 0
s 6237
+ 148 0
s 6239
= 6240 214
add0 133
law 6242
refl 6238
law 6244
subst 6241 6237 133 6243 6245
addS 133 0
law 6247
subst 6236 6238 319 6246 6248
refl 6138
law 6250
subst 6235 6138 319 6249 6251
subst 6234 6138 6126 6145 6252
refl 6111
law 6254
subst 6233 319 6126 6253 6255
subst 6113 6222 6119 6232 6256
subst 6113 6119 5317 6221 6257
subst 6113 5317 548 6117 6258
imp 3735 5408
all 6260
all 6261
= 701 3740
imp 6263 89
all 6264
imp 6265 89
+ 3745 133
= 17 6267
imp 6268 89
all 6269
imp 6270 89
imp 6271 89
imp 6266 6272
imp 6273 89
imp 6274 89
imp 6262 6275
imp 6276 89
imp 6277 89
imp 2430 6278
imp 6279 89
imp 6280 89
all 6281
imp 6282 89
imp 6283 89
all 6284
imp 6285 89
+ 2857 908
= 190 6287
imp 6288 89
all 6289
imp 6290 89
imp 6291 5408
all 6292
all 6293
+ 2697 555
s 6295
* 6296 5
s 6297
= 3696 6298
imp 6299 89
all 6300
imp 6301 89
* 1 6298
+ 6303 3694
= 17 6304
imp 6305 89
all 6306
imp 6307 89
imp 6308 89
imp 6302 6309
imp 6310 89
imp 6311 89
imp 6294 6312
imp 6313 89
imp 6314 89
imp 2430 6315
imp 6316 89
imp 6317 89
all 6318
imp 6319 89
imp 6320 89
all 6321
imp 6322 89
imp 6286 6323
+ 3075 548
= 190 6325
imp 6326 89
all 6327
imp 6328 89
imp 6329 5408
all 6330
all 6331
* 548 133
s 6333
+ 6334 1
+ 2892 148
s 6336
* 6337 5
s 6338
= 6335 6339
imp 6340 89
all 6341
imp 6342 89
* 1 6339
+ 6344 6333
= 17 6345
imp 6346 89
all 6347
imp 6348 89
imp 6349 89
imp 6343 6350
imp 6351 89
imp 6352 89
imp 6332 6353
imp 6354 89
imp 6355 89
imp 2430 6356
imp 6357 89
imp 6358 89
all 6359
imp 6360 89
imp 6361 89
all 6362
imp 6363 89
imp 5899 6364
all 6365
= 190 2892
imp 6367 89
all 6368
imp 6369 89
imp 6370 5408
all 6371
all 6372
s 2521
* 6374 5
s 6375
= 598 6376
imp 6377 89
all 6378
imp 6379 89
* 1 6376
+ 6381 148
= 17 6382
imp 6383 89
all 6384
imp 6385 89
imp 6386 89
imp 6380 6387
imp 6388 89
imp 6389 89
imp 6373 6390
imp 6391 89
imp 6392 89
imp 2430 6393
imp 6394 89
imp 6395 89
all 6396
imp 6397 89
imp 6398 89
all 6399
imp 6400 89
= 190 2857
imp 6402 89
all 6403
imp 6404 89
imp 6405 5408
all 6406
all 6407
s 2697
* 6409 5
s 6410
= 701 6411
imp 6412 89
all 6413
imp 6414 89
* 1 6411
+ 6416 133
= 17 6417
imp 6418 89
all 6419
imp 6420 89
imp 6421 89
imp 6415 6422
imp 6423 89
imp 6424 89
imp 6408 6425
imp 6426 89
imp 6427 89
imp 2430 6428
imp 6429 89
imp 6430 89
all 6431
imp 6432 89
imp 6433 89
all 6434
imp 6435 89
+ 3917 548
= 190 6437
imp 6438 89
all 6439
imp 6440 89
imp 6441 5408
all 6442
all 6443
+ 2857 148
s 6445
* 6446 5
s 6447
= 3696 6448
imp 6449 89
all 6450
imp 6451 89
* 1 6448
+ 6453 3694
= 17 6454
imp 6455 89
all 6456
imp 6457 89
imp 6458 89
imp 6452 6459
imp 6460 89
imp 6461 89
imp 6444 6462
imp 6463 89
imp 6464 89
imp 2430 6465
imp 6466 89
imp 6467 89
all 6468
imp 6469 89
imp 6470 89
all 6471
imp 6472 89
imp 5899 6473
all 6474
all 6475
imp 6436 6476
imp 2942 5408
all 6478
all 6479
imp 6480 3709
imp 6481 89
imp 6482 89
imp 2430 6483
imp 6484 89
imp 6485 89
all 6486
imp 6487 89
imp 6488 89
all 6489
imp 6490 89
imp 5899 6491
all 6492
all 6493
imp 5899 6494
all 6495
spec 3726 5392 5750
spec 6496 319 6497
spec 6477 5 6498
mp 6401 6499 5750
spec 6366 133 6500
spec 6324 1 6501
mp 5598 6502 5750
subst 6110 6111 548 6259 6503
mp 5940 6080 6504
refl 148
law 6506
subst 3020 148 59 6505 6507
s 169
+ 6509 1
= 6510 69
imp 6511 89
all 6512
imp 6513 89
= 4494 6509
imp 6515 89
all 6516
imp 6517 89
= 2698 1680
imp 6519 89
all 6520
imp 6521 89
= 1681 5
imp 6523 89
all 6524
imp 6525 89
imp 6526 5911
imp 6522 6527
= 5968 17
imp 6529 89
all 6530
imp 6531 89
= 5968 5
imp 6533 89
all 6534
imp 6535 89
imp 129 6536
imp 6532 6537
all 6538
spec 146 599 5750
spec 6539 438 6540
spec 6528 59 6541
= 2704 169
imp 6543 89
all 6544
imp 6545 89
+ 555 1
= 6547 5
imp 6548 89
all 6549
imp 6550 89
= 2698 6
imp 6552 89
all 6553
imp 6554 89
imp 6551 6555
spec 196 400 5750
spec 6556 70 6557
* 5569 2357
s 6559
= 4494 6560
imp 6561 89
all 6562
imp 6563 89
* 1 6560
+ 6565 548
= 2285 6566
imp 6567 89
all 6568
imp 6569 89
imp 6570 89
imp 6564 6571
imp 6572 89
* 2532 2357
s 6574
= 701 6575
imp 6576 89
all 6577
imp 6578 89
* 1 6575
+ 6580 133
= 2285 6581
imp 6582 89
all 6583
imp 6584 89
imp 6585 89
imp 6579 6586
imp 6587 89
= 5549 908
imp 6589 89
all 6590
imp 6591 89
= 5428 2749
imp 6593 89
all 6594
imp 6595 89
* 599 2711
s 6597
= 701 6598
imp 6599 89
all 6600
imp 6601 89
v n16
* 1 6598
+ 6604 133
= 6603 6605
imp 6606 89
all 6607
imp 6608 89
imp 6609 89
imp 6602 6610
imp 6611 89
* 5448 2711
s 6613
= 190 6614
imp 6615 89
all 6616
imp 6617 89
* 1 6614
+ 6619 17
= 6603 6620
imp 6621 89
all 6622
imp 6623 89
imp 6624 89
imp 6618 6625
imp 6626 89
imp 6627 5537
imp 6612 6628
imp 3908 6629
imp 6596 6630
all 6631
all 6632
all 6633
all 6634
all 6635
= 5428 2711
imp 6637 89
all 6638
imp 6639 89
* 599 6603
s 6641
= 701 6642
imp 6643 89
all 6644
imp 6645 89
v n17
* 1 6642
+ 6648 133
= 6647 6649
imp 6650 89
all 6651
imp 6652 89
imp 6653 89
imp 6646 6654
imp 6655 89
* 5448 6603
s 6657
= 190 6658
imp 6659 89
all 6660
imp 6661 89
* 1 6658
+ 6663 17
= 6647 6664
imp 6665 89
all 6666
imp 6667 89
imp 6668 89
imp 6662 6669
imp 6670 89
imp 6671 5537
imp 6656 6672
imp 3908 6673
imp 6640 6674
all 6675
all 6676
all 6677
all 6678
all 6679
* 753 400
+ 6681 51
+ 6682 1
= 6683 2357
imp 6684 89
all 6685
imp 6686 89
* 4041 2285
s 6688
= 598 6689
imp 6690 89
all 6691
imp 6692 89
* 1 6689
+ 6694 148
= 2292 6695
imp 6696 89
all 6697
imp 6698 89
imp 6699 89
imp 6693 6700
imp 6701 89
s 6682
* 6703 2285
s 6704
= 2698 6705
imp 6706 89
all 6707
imp 6708 89
* 1 6705
+ 6710 555
= 2292 6711
imp 6712 89
all 6713
imp 6714 89
imp 6715 89
imp 6709 6716
imp 6717 89
= 6547 1151
imp 6719 89
all 6720
imp 6721 89
imp 6286 6722
imp 6718 6723
imp 6702 6724
imp 6687 6725
imp 6680 6726
= 5428 6603
imp 6728 89
all 6729
imp 6730 89
* 599 6647
s 6732
= 701 6733
imp 6734 89
all 6735
imp 6736 89
v n18
* 1 6733
+ 6739 133
= 6738 6740
imp 6741 89
all 6742
imp 6743 89
imp 6744 89
imp 6737 6745
imp 6746 89
* 5448 6647
s 6748
= 190 6749
imp 6750 89
all 6751
imp 6752 89
* 1 6749
+ 6754 17
= 6738 6755
imp 6756 89
all 6757
imp 6758 89
imp 6759 89
imp 6753 6760
imp 6761 89
imp 6762 5537
imp 6747 6763
imp 3908 6764
imp 6731 6765
all 6766
all 6767
all 6768
all 6769
all 6770
+ 5330 1
= 6772 2285
imp 6773 89
all 6774
imp 6775 89
* 6374 2292
s 6777
= 2719 6778
imp 6779 89
all 6780
imp 6781 89
* 1 6778
+ 6783 400
= 2720 6784
imp 6785 89
all 6786
imp 6787 89
imp 6788 89
imp 6782 6789
imp 6790 89
s 5330
* 6792 2292
s 6793
= 190 6794
imp 6795 89
all 6796
imp 6797 89
* 1 6794
+ 6799 17
= 2720 6800
imp 6801 89
all 6802
imp 6803 89
imp 6804 89
imp 6798 6805
imp 6806 89
imp 2888 5408
all 6808
all 6809
= 701 2894
imp 6811 89
all 6812
imp 6813 89
+ 2899 133
= 17 6815
imp 6816 89
all 6817
imp 6818 89
imp 6819 89
imp 6814 6820
imp 6821 89
imp 6822 89
imp 6810 6823
imp 6824 89
imp 6825 89
imp 2430 6826
imp 6827 89
imp 6828 89
all 6829
imp 6830 89
imp 6831 89
all 6832
imp 6833 89
= 25 1118
imp 6835 89
all 6836
imp 6837 89
imp 6834 6838
imp 6807 6839
imp 6791 6840
imp 6776 6841
imp 6771 6842
all 6843
= 5428 6647
imp 6845 89
all 6846
imp 6847 89
* 599 6738
s 6849
= 701 6850
imp 6851 89
all 6852
imp 6853 89
v n19
* 1 6850
+ 6856 133
= 6855 6857
imp 6858 89
all 6859
imp 6860 89
imp 6861 89
imp 6854 6862
imp 6863 89
* 5448 6738
s 6865
= 190 6866
imp 6867 89
all 6868
imp 6869 89
* 1 6866
+ 6871 17
= 6855 6872
imp 6873 89
all 6874
imp 6875 89
imp 6876 89
imp 6870 6877
imp 6878 89
imp 6879 5537
imp 6864 6880
imp 3908 6881
imp 6848 6882
all 6883
all 6884
all 6885
all 6886
all 6887
* 753 555
+ 6889 51
+ 6890 1
= 6891 2292
imp 6892 89
all 6893
imp 6894 89
* 6409 2720
s 6896
= 701 6897
imp 6898 89
all 6899
imp 6900 89
* 1 6897
+ 6902 133
= 2749 6903
imp 6904 89
all 6905
imp 6906 89
imp 6907 89
imp 6901 6908
imp 6909 89
s 6890
* 6911 2720
s 6912
= 190 6913
imp 6914 89
all 6915
imp 6916 89
* 1 6913
+ 6918 17
= 2749 6919
imp 6920 89
all 6921
imp 6922 89
imp 6923 89
imp 6917 6924
imp 6925 89
= 701 2859
imp 6927 89
all 6928
imp 6929 89
+ 2864 133
= 17 6931
imp 6932 89
all 6933
imp 6934 89
imp 6935 89
imp 6930 6936
imp 6937 89
imp 6938 89
imp 5914 6939
imp 6940 89
imp 6941 89
imp 2430 6942
imp 6943 89
imp 6944 89
all 6945
imp 6946 89
imp 6947 89
all 6948
imp 6949 89
imp 6950 5536
imp 6926 6951
imp 6910 6952
imp 6895 6953
imp 6888 6954
all 6955
all 6956
= 5428 6738
imp 6958 89
all 6959
imp 6960 89
* 599 6855
s 6962
= 701 6963
imp 6964 89
all 6965
imp 6966 89
v n20
* 1 6963
+ 6969 133
= 6968 6970
imp 6971 89
all 6972
imp 6973 89
imp 6974 89
imp 6967 6975
imp 6976 89
* 5448 6855
s 6978
= 190 6979
imp 6980 89
all 6981
imp 6982 89
* 1 6979
+ 6984 17
= 6968 6985
imp 6986 89
all 6987
imp 6988 89
imp 6989 89
imp 6983 6990
imp 6991 89
imp 6992 5537
imp 6977 6993
imp 3908 6994
imp 6961 6995
all 6996
all 6997
all 6998
all 6999
all 7000
= 5549 2720
imp 7002 89
all 7003
imp 7004 89
* 2532 2749
s 7006
= 701 7007
imp 7008 89
all 7009
imp 7010 89
* 1 7007
+ 7012 133
= 2711 7013
imp 7014 89
all 7015
imp 7016 89
imp 7017 89
imp 7011 7018
imp 7019 89
* 5569 2749
s 7021
= 190 7022
imp 7023 89
all 7024
imp 7025 89
* 1 7022
+ 7027 17
= 2711 7028
imp 7029 89
all 7030
imp 7031 89
imp 7032 89
imp 7026 7033
imp 7034 89
imp 7035 5599
imp 7020 7036
imp 7005 7037
imp 7001 7038
all 7039
all 7040
all 7041
* 599 6968
s 7043
= 701 7044
imp 7045 89
all 7046
imp 7047 89
v n21
* 1 7044
+ 7050 133
= 7049 7051
imp 7052 89
all 7053
imp 7054 89
imp 7055 89
imp 7048 7056
imp 7057 89
* 5448 6968
s 7059
= 190 7060
imp 7061 89
all 7062
imp 7063 89
* 1 7060
+ 7065 17
= 7049 7066
imp 7067 89
all 7068
imp 7069 89
imp 7070 89
imp 7064 7071
imp 7072 89
imp 7073 5537
imp 7058 7074
imp 3908 7075
imp 5432 7076
all 7077
all 7078
all 7079
all 7080
all 7081
* 2532 2711
s 7083
= 701 7084
imp 7085 89
all 7086
imp 7087 89
* 1 7084
+ 7089 133
= 6603 7090
imp 7091 89
all 7092
imp 7093 89
imp 7094 89
imp 7088 7095
imp 7096 89
* 5569 2711
s 7098
= 190 7099
imp 7100 89
all 7101
imp 7102 89
* 1 7099
+ 7104 17
= 6603 7105
imp 7106 89
all 7107
imp 7108 89
imp 7109 89
imp 7103 7110
imp 7111 89
imp 7112 5599
imp 7097 7113
imp 5553 7114
imp 7082 7115
all 7116
all 7117
all 7118
all 7119
v n22
= 7121 5440
imp 7122 89
all 7123
imp 7124 89
imp 7125 89
imp 5438 7126
imp 7127 89
= 7121 5456
imp 7129 89
all 7130
imp 7131 89
imp 7132 89
imp 5454 7133
imp 7134 89
imp 7135 5537
imp 7128 7136
imp 3908 7137
imp 5432 7138
all 7139
all 7140
all 7141
all 7142
all 7143
= 6647 5561
imp 7145 89
all 7146
imp 7147 89
imp 7148 89
imp 5559 7149
imp 7150 89
= 6647 5577
imp 7152 89
all 7153
imp 7154 89
imp 7155 89
imp 5575 7156
imp 7157 89
imp 7158 5599
imp 7151 7159
imp 5553 7160
imp 7144 7161
all 7162
all 7163
all 7164
all 7165
all 7166
spec 5609 2357 5750
spec 7167 908 7168
spec 7120 726 7169
spec 7042 133 7170
spec 6957 17 7171
spec 6844 400 7172
spec 6727 1 7173
mp 6636 7174 5750
= 8 2357
imp 7176 89
all 7177
imp 7178 89
subst 7179 548 5317 5750 5750
mp 6592 7175 7180
mp 6588 7181 5750
* 6 2285
s 7183
= 2698 7184
imp 7185 89
all 7186
imp 7187 89
* 1 7184
+ 7189 555
= 2292 7190
imp 7191 89
all 7192
imp 7193 89
imp 7194 89
imp 7188 7195
imp 7196 89
subst 7197 548 5317 5750 5750
mp 6573 7182 7198
mp 5598 7199 5750
mp 6546 6558 7200
mp 6518 6542 7201
* 400 17
s 7203
+ 7204 1
= 7205 1151
imp 7206 89
all 7207
imp 7208 89
imp 129 7209
imp 261 7210
imp 3903 7211
all 7212
= 4494 133
imp 7214 89
all 7215
imp 7216 89
* 548 17
s 7218
+ 7219 1
= 7220 169
imp 7221 89
all 7222
imp 7223 89
imp 129 7224
imp 261 7225
imp 7217 7226
all 7227
all 7228
spec 1691 17 5750
spec 7229 5 7230
spec 7213 1 7231
spec 1688 1 7232
= 598 5
imp 7234 89
all 7235
imp 7236 89
imp 6436 7237
imp 6702 7238
= 190 6778
imp 7240 89
all 7241
imp 7242 89
+ 6783 17
= 2720 7244
imp 7245 89
all 7246
imp 7247 89
imp 7248 89
imp 7243 7249
imp 7250 89
= 190 3075
imp 7252 89
all 7253
imp 7254 89
imp 7255 5408
all 7256
all 7257
s 2892
* 7259 5
s 7260
= 701 7261
imp 7262 89
all 7263
imp 7264 89
* 1 7261
+ 7266 133
= 17 7267
imp 7268 89
all 7269
imp 7270 89
imp 7271 89
imp 7265 7272
imp 7273 89
imp 7274 89
imp 7258 7275
imp 7276 89
imp 7277 89
imp 2430 7278
imp 7279 89
imp 7280 89
all 7281
imp 7282 89
imp 7283 89
all 7284
imp 7285 89
imp 7286 207
imp 7251 7287
all 7288
= 252 597
imp 7290 89
all 7291
imp 7292 89
= 598 908
imp 7294 89
all 7295
imp 7296 89
= 4307 555
imp 7298 89
all 7299
imp 7300 89
= 7 726
imp 7302 89
all 7303
imp 7304 89
* 319 2720
s 7306
= 190 7307
imp 7308 89
all 7309
imp 7310 89
* 1 7307
+ 7312 17
= 2749 7313
imp 7314 89
all 7315
imp 7316 89
imp 7317 89
imp 7311 7318
imp 7319 89
imp 7320 5735
all 7321
all 7322
imp 265 7323
imp 7179 7324
imp 7305 7325
spec 7326 319 5750
= 4042 5
imp 7328 89
all 7329
imp 7330 89
+ 597 51
+ 7332 1
= 7333 6112
imp 7334 89
all 7335
imp 7336 89
= 4307 7332
imp 7338 89
all 7339
imp 7340 89
+ 599 51
= 4042 7342
imp 7343 89
all 7344
imp 7345 89
+ 7342 1
= 7347 5
imp 7348 89
all 7349
imp 7350 89
imp 7351 7331
imp 7346 7352
+ 6374 1
= 7354 17
imp 7355 89
all 7356
imp 7357 89
= 7354 5
imp 7359 89
all 7360
imp 7361 89
imp 129 7362
imp 7358 7363
all 7364
+ 319 51
spec 146 820 5750
spec 7365 7366 7367
spec 7353 6111 7368
= 820 7366
= 2532 1
imp 7371 7331
spec 131 820 5750
spec 7372 7366 7373
+ 51 6126
= 1 7332
= 7332 1
+ 6126 51
+ 6223 51
= 7379 1
+ 51 6138
+ 51 5125
= 7382 252
refl 7381
law 7384
subst 7383 6138 6126 6145 7385
spec 6225 51 6231
subst 7380 7381 7375 7386 7387
= 7332 6160
refl 7366
law 7390
subst 7389 319 6126 6253 7391
subst 7377 7378 7375 7388 7392
subst 7376 7366 7375 7393 7391
s 6126
= 1 7379
+ 6126 0
s 7397
+ 6223 0
s 7399
= 7400 214
add0 6126
law 7402
refl 7398
law 7404
subst 7401 7397 6126 7403 7405
addS 6126 0
law 7407
subst 7380 7398 7395 7406 7408
refl 7378
law 7410
subst 7396 7378 7395 7409 7411
= 2532 214
refl 820
law 7414
subst 7413 319 6126 6253 7415
subst 7371 7395 7378 7412 7416
subst 7371 7378 7375 7388 7417
subst 7371 7375 7366 7394 7418
mp 7370 7374 7419
mp 7341 7369 7420
+ 6112 1
= 7422 6112
imp 7423 89
all 7424
imp 7425 89
+ 599 400
= 7347 7427
imp 7428 89
all 7429
imp 7430 89
+ 7427 1
= 7432 5
imp 7433 89
all 7434
imp 7435 89
imp 7436 7351
imp 7431 7437
+ 2521 51
+ 7439 1
= 7440 17
imp 7441 89
all 7442
imp 7443 89
= 7440 5
imp 7445 89
all 7446
imp 7447 89
imp 129 7448
imp 7444 7449
all 7450
spec 146 7366 5750
spec 7451 6111 7452
spec 7438 6111 7453
= 598 597
imp 7455 89
all 7456
imp 7457 89
= 2719 599
imp 7459 89
all 7460
imp 7461 89
+ 599 5
= 7347 7463
imp 7464 89
all 7465
imp 7466 89
imp 265 7467
imp 7462 7468
= 4494 2521
imp 7470 89
all 7471
imp 7472 89
+ 2521 17
+ 7474 1
+ 2521 5
= 7475 7476
imp 7477 89
all 7478
imp 7479 89
imp 129 7480
imp 7473 7481
all 7482
= 2698 133
imp 7484 89
all 7485
imp 7486 89
+ 2697 17
+ 7488 1
= 7489 156
imp 7490 89
all 7491
imp 7492 89
imp 129 7493
imp 7487 7494
all 7495
all 7496
spec 165 319 5750
spec 7497 319 7498
spec 7483 51 7499
spec 7469 133 7500
spec 107 319 5750
mp 7458 7501 7502
= 0 133
imp 7504 89
= 0 1
imp 7506 89
imp 7507 265
imp 112 7508
spec 231 0 5750
spec 7509 133 7510
spec 112 133 5750
mp 4599 7511 7512
= 548 51
= 555 1
* 753 0
+ 7516 51
= 7517 1
+ 0 51
spec 3 51 5750
= 7517 6160
= 7516 1
* 6163 0
mul0 6163
law 7524
* 1 0
= 7516 7526
refl 7516
law 7528
subst 7527 753 6163 6212 7529
subst 7522 7523 0 7525 7530
refl 7517
law 7532
subst 7521 7516 0 7531 7533
subst 7518 7519 51 7520 7534
= 5548 1805
subst 7536 133 0 5750 6218
subst 6121 7517 51 7535 7537
subst 7515 5317 51 7538 5750
mp 7514 5750 7539
intro 7540
refl 0
law 7542
subst 212 0 133 5750 7543
mp 1296 7541 7544
intro 7545
mp 7505 7513 7546
mp 395 7503 7547
mp 7337 7454 7548
= 6111 6111
imp 6113 7436
spec 131 6111 5750
spec 7551 6111 7552
mp 7550 7553 6255
mp 7426 7549 7554
mp 7337 7421 7555
subst 7331 6111 548 6259 7556
mp 7301 7327 7557
= 6547 908
imp 7559 89
all 7560
imp 7561 89
= 598 555
imp 7563 89
all 7564
imp 7565 89
= 2719 726
imp 7567 89
all 7568
imp 7569 89
+ 726 1
= 7571 5
imp 7572 89
all 7573
imp 7574 89
= 2719 5
imp 7576 89
all 7577
imp 7578 89
imp 7575 7579
imp 7570 7580
= 4494 17
imp 7582 89
all 7583
imp 7584 89
= 4494 5
imp 7586 89
all 7587
imp 7588 89
imp 129 7589
imp 7585 7590
all 7591
spec 146 319 5750
spec 7592 548 7593
spec 7581 726 7594
= 598 2532
imp 7596 89
all 7597
imp 7598 89
= 2719 4041
imp 7600 89
all 7601
imp 7602 89
imp 7331 7579
imp 7603 7604
spec 7592 820 7593
spec 7605 548 7606
spec 123 319 5750
mp 7599 7607 7608
mp 7301 7609 7557
mp 7566 7595 7610
mp 7562 7611 5750
mp 7297 7558 7612
spec 256 133 5750
mp 7293 7613 7614
spec 7289 17 7615
spec 7239 5 7616
mp 6588 7617 5750
mp 6401 7618 5750
mp 3393 7233 7619
imp 6286 265
imp 5899 265
all 7622
= 252 5392
imp 7624 89
all 7625
imp 7626 89
spec 5056 5392 5750
spec 256 2118 5750
mp 7627 7628 7629
spec 7623 133 7630
spec 7621 1 7631
mp 5598 7632 5750
mp 265 7620 7633
spec 107 1 5750
mp 107 7634 7635
mp 6514 7202 7636
subst 5911 59 148 6508 7637
mp 4498 5750 7638
intro 7639
gen 7640
mp 5906 5907 7641
intro 7642
dne 7643
mp 3903 5750 7644
intro 7645
gen 7646
mp 5885 5904 7647
intro 7648
dne 7649
mp 1679 5750 7650
intro 7651
gen 7652
mp 5837 5869 7653
intro 7654
dne 7655
intro 7656
mp 5816 5750 5750
mp 1806 7657 7658
mp 3393 5750 7659
intro 7660
spec 373 1 5750
spec 7509 1 7510
mp 112 7663 5805
imp 265 7507
spec 210 0 5750
spec 7665 133 7666
mp 395 7667 5750
= 1 148
refl 133
law 7670
subst 7669 133 0 5750 7671
mp 7504 7668 7672
intro 7673
= 148 1
= 2090 1
= 2090 1584
refl 1584
law 7678
subst 7677 1 0 5750 7679
subst 7676 7516 0 7531 7680
subst 7675 1584 0 7681 5750
mp 1296 7674 7682
intro 7683
subst 212 0 1 5750 7543
mp 212 7684 7685
intro 7686
mp 7507 7664 7687
mp 265 7662 7688
+ 5626 51
s 7690
* 7691 908
s 7692
= 7 7693
imp 7694 89
all 7695
imp 7696 89
* 1 7693
+ 7698 5
= 2357 7699
imp 7700 89
all 7701
imp 7702 89
imp 7703 89
imp 7697 7704
imp 7705 89
imp 7706 89
all 7707
* 189 2357
s 7709
= 7 7710
imp 7711 89
all 7712
imp 7713 89
* 1 7710
+ 7715 5
= 2285 7716
imp 7717 89
all 7718
imp 7719 89
imp 7720 89
imp 7714 7721
imp 7722 89
imp 7723 89
all 7724
imp 7725 89
= 2292 354
imp 7727 89
all 7728
imp 7729 89
imp 7730 89
imp 343 7731
imp 7732 89
imp 7733 89
all 7734
imp 7735 89
all 7736
spec 371 726 5750
spec 7737 555 7738
spec 7726 1805 7739
= 190 6890
imp 7741 89
all 7742
imp 7743 89
imp 7744 5408
all 7745
all 7746
* 6703 5
s 7748
= 701 7749
imp 7750 89
all 7751
imp 7752 89
* 1 7749
+ 7754 133
= 17 7755
imp 7756 89
all 7757
imp 7758 89
imp 7759 89
imp 7753 7760
imp 7761 89
imp 7762 89
imp 7747 7763
imp 7764 89
imp 7765 89
imp 2430 7766
imp 7767 89
imp 7768 89
all 7769
imp 7770 89
imp 7771 89
all 7772
imp 7773 89
imp 7774 89
all 7775
spec 5902 2091 5903
= 7 548
imp 7778 89
all 7779
imp 7780 89
= 1 548
s 5318
* 7783 2357
s 7784
= 4494 7785
imp 7786 89
all 7787
imp 7788 89
* 1 7785
+ 7790 548
= 2285 7791
imp 7792 89
all 7793
imp 7794 89
imp 7795 89
imp 7789 7796
imp 7797 89
* 5318 2357
s 7799
= 190 7800
imp 7801 89
all 7802
imp 7803 89
* 1 7800
+ 7805 17
= 2285 7806
imp 7807 89
all 7808
imp 7809 89
imp 7810 89
imp 7804 7811
imp 7812 89
= 5317 1805
imp 7814 89
all 7815
imp 7816 89
= 7690 51
imp 7818 89
= 5319 908
imp 7820 89
all 7821
imp 7822 89
+ 5569 1
= 7824 2357
imp 7825 89
all 7826
imp 7827 89
= 5317 51
imp 7829 89
imp 7536 89
all 7831
imp 7832 89
* 5569 2285
s 7834
= 701 7835
imp 7836 89
all 7837
imp 7838 89
* 1 7835
+ 7840 133
= 2292 7841
imp 7842 89
all 7843
imp 7844 89
imp 7845 89
imp 7839 7846
imp 7847 89
s 5569
* 7849 2285
s 7850
= 7 7851
imp 7852 89
all 7853
imp 7854 89
* 1 7851
+ 7856 5
= 2292 7857
imp 7858 89
all 7859
imp 7860 89
imp 7861 89
imp 7855 7862
imp 7863 89
imp 7864 986
imp 7848 7865
imp 7833 7866
imp 7830 7867
imp 7828 7868
+ 6703 1
= 7870 2285
imp 7871 89
all 7872
imp 7873 89
= 5548 51
imp 7875 89
= 6682 1805
imp 7877 89
all 7878
imp 7879 89
* 6703 2292
s 7881
= 190 7882
imp 7883 89
all 7884
imp 7885 89
* 1 7882
+ 7887 17
= 2720 7888
imp 7889 89
all 7890
imp 7891 89
imp 7892 89
imp 7886 7893
imp 7894 89
s 6703
* 7896 2292
s 7897
= 7 7898
imp 7899 89
all 7900
imp 7901 89
* 1 7898
+ 7903 5
= 2720 7904
imp 7905 89
all 7906
imp 7907 89
imp 7908 89
imp 7902 7909
imp 7910 89
imp 7911 776
imp 7895 7912
imp 7880 7913
imp 7876 7914
imp 7874 7915
all 7916
= 701 2292
imp 7918 89
all 7919
imp 7920 89
* 820 2720
s 7922
= 7 7923
imp 7924 89
all 7925
imp 7926 89
* 1 7923
+ 7928 5
= 2749 7929
imp 7930 89
all 7931
imp 7932 89
imp 7933 89
imp 7927 7934
imp 7935 89
imp 7936 776
imp 7320 7937
imp 1809 7938
imp 1804 7939
imp 7921 7940
all 7941
all 7942
spec 7943 7690 5750
spec 7917 5 7944
spec 7869 400 7945
= 5319 555
imp 7947 89
all 7948
imp 7949 89
= 7824 726
imp 7951 89
all 7952
imp 7953 89
= 7824 5
imp 7955 89
all 7956
imp 7957 89
imp 7575 7958
imp 7954 7959
= 7870 17
imp 7961 89
all 7962
imp 7963 89
= 7870 5
imp 7965 89
all 7966
imp 7967 89
imp 129 7968
imp 7964 7969
all 7970
spec 146 7691 5750
spec 7971 548 7972
spec 7960 726 7973
* 753 189
* 753 319
= 7976 1
+ 17 17
+ 51 7978
+ 51 7979
= 1 5318
= 5318 1
+ 7979 51
+ 6119 51
= 7984 1
+ 7978 51
+ 51 7986
+ 51 6122
= 7988 252
= 6122 1
+ 51 17
+ 17 7991
+ 133 252
+ 51 134
= 7993 7994
+ 148 8
+ 5 149
= 7996 7997
all 7998
spec 34 17 5750
spec 7999 51 8000
spec 7995 17 8001
+ 17 51
+ 17 8003
= 6139 134
+ 1 133
= 134 8006
spec 15 17 5750
spec 8007 51 8008
refl 8004
law 8010
subst 8005 8003 7991 8009 8011
+ 6118 1
+ 133 134
= 8013 8014
+ 148 5
+ 8016 1
= 8017 7996
all 8018
spec 23 17 5750
spec 8019 17 8020
spec 8015 51 8021
subst 7990 8004 7992 8012 8022
subst 7990 7992 7979 8002 8023
refl 7987
law 8025
subst 7989 7986 7979 8024 8026
+ 6119 1
+ 51 8013
= 8028 8029
spec 6229 7978 6230
spec 8030 51 8031
subst 7985 7987 7980 8027 8032
s 7979
= 1 7984
+ 7979 0
s 8036
+ 6119 0
s 8038
= 8039 214
add0 7979
law 8041
refl 8037
law 8043
subst 8040 8036 7979 8042 8044
addS 7979 0
law 8046
subst 7985 8037 8034 8045 8047
refl 7983
law 8049
subst 8035 7983 8034 8048 8050
= 5318 214
= 5317 1
= 5317 6160
= 5316 1
* 6163 17
= 6164 1
+ 5611 5611
= 6167 1
+ 17 5611
= 6170 134
spec 56 17 5750
refl 8060
law 8063
subst 8061 5611 17 8062 8064
+ 1 786
= 6167 8066
refl 8058
law 8068
subst 8067 5611 17 8062 8069
subst 8059 8060 7978 8065 8070
spec 6185 17 6192
subst 8057 8058 7978 8071 8072
= 5316 3632
refl 5626
law 8075
subst 8074 753 6163 6212 8076
subst 8055 8056 7978 8073 8077
refl 7690
law 8079
subst 8054 5626 7978 8078 8080
subst 8053 7986 7979 8024 8081
refl 7691
law 8083
subst 8052 7690 7979 8082 8084
subst 7982 8034 7983 8051 8085
subst 7982 7983 7980 8033 8086
subst 7981 7691 7980 8087 8084
* 6163 7991
* 6163 6126
= 8090 1
+ 7991 7991
+ 6126 6126
= 8093 1
+ 51 7992
+ 51 6127
= 8096 252
refl 8095
law 8098
subst 8097 7992 7979 8002 8099
+ 6126 1
= 8101 7994
spec 6229 17 6230
spec 8102 7991 8103
subst 8094 8095 7980 8100 8104
* 51 7991
+ 8106 8106
* 51 6126
+ 8108 8108
= 8109 1
+ 7991 8106
+ 6126 8108
= 8112 8101
= 8108 1
+ 1601 5611
+ 1601 786
= 8116 1
+ 51 5611
+ 51 786
= 8119 252
refl 8118
law 8121
subst 8120 5611 17 8062 8122
= 8116 8066
spec 56 51 5750
refl 8115
law 8126
subst 8124 1601 51 8125 8127
subst 8117 8118 7991 8123 8128
* 51 252
+ 1601 55
= 8130 8131
* 51 8
+ 2416 55
= 8133 8134
all 8135
spec 74 51 5750
spec 8136 51 8137
spec 8132 17 8138
subst 8114 8115 7991 8129 8139
refl 8111
law 8141
subst 8113 8106 7991 8140 8142
+ 1 8108
= 8109 8144
refl 8107
law 8146
subst 8145 8106 7991 8140 8147
subst 8110 8111 8092 8143 8148
spec 6185 7991 6192
subst 8091 8107 8092 8149 8150
subst 8091 8092 7980 8105 8151
* 6163 189
* 6163 319
= 8154 6183
= 319 1
= 1 6138
= 6138 1
+ 17 0
s 8159
= 6238 214
add0 17
law 8162
refl 8160
law 8164
subst 8161 8159 17 8163 8165
addS 17 0
law 8167
subst 8158 8160 189 8166 8168
refl 8003
law 8170
subst 8157 8003 189 8169 8171
subst 8156 8003 7991 8009 8172
refl 8153
law 8174
subst 8155 189 7991 8173 8175
* 1 319
= 7976 8177
refl 7975
law 8179
subst 8178 753 6163 6212 8180
subst 7977 8153 8089 8176 8181
subst 7977 8089 7980 8152 8182
subst 7977 7980 7691 8088 8183
= 5547 1584
subst 8185 133 189 5750 6214
subst 6162 7975 7691 8184 8186
subst 7515 5316 7691 8187 5750
subst 6114 548 7691 8188 6116
spec 107 7691 5750
subst 7958 7691 548 8189 8190
mp 7950 7974 8191
mp 7562 8192 5750
mp 7823 7946 8193
= 548 753
refl 753
law 8196
subst 8052 7690 51 5750 8084
subst 7982 753 753 8197 8198
subst 7515 7691 753 8199 8188
mp 8195 5750 8200
intro 8201
mp 7819 8194 8202
= 7690 7690
spec 7815 17 5750
mp 8204 8205 8080
intro 8206
mp 7817 8203 8207
mp 7813 8208 5750
subst 7197 548 7691 8188 5750
mp 7798 8209 8210
refl 400
law 8212
subst 7782 400 5 8211 8213
* 1 5392
* 133 5392
s 8216
+ 8217 1
= 8218 2859
imp 8219 89
all 8220
imp 8221 89
+ 2864 8216
= 17 8223
imp 8224 89
all 8225
imp 8226 89
imp 8227 89
imp 8222 8228
imp 8229 89
imp 8230 89
imp 5914 8231
imp 8232 89
imp 8233 89
imp 2430 8234
imp 8235 89
imp 8236 89
all 8237
imp 8238 89
imp 8239 89
all 8240
imp 8241 89
spec 6019 8215 6078
mp 5964 8243 5750
* 148 5392
s 8245
+ 8246 1
= 8247 4992
imp 8248 89
all 8249
imp 8250 89
+ 4997 8245
= 17 8252
imp 8253 89
all 8254
imp 8255 89
imp 8256 89
imp 8251 8257
imp 8258 89
imp 8259 89
imp 6083 8260
imp 8261 89
imp 8262 89
imp 2430 8263
imp 8264 89
imp 8265 89
all 8266
imp 8267 89
imp 8268 89
all 8269
imp 8270 89
* 753 726
+ 8272 51
= 190 8273
imp 8274 89
all 8275
imp 8276 89
imp 8277 5408
all 8278
all 8279
* 6792 5
s 8281
= 701 8282
imp 8283 89
all 8284
imp 8285 89
* 1 8282
+ 8287 133
= 17 8288
imp 8289 89
all 8290
imp 8291 89
imp 8292 89
imp 8286 8293
imp 8294 89
imp 8295 89
imp 8280 8296
imp 8297 89
imp 8298 89
imp 2430 8299
imp 8300 89
imp 8301 89
all 8302
imp 8303 89
imp 8304 89
all 8305
imp 8306 89
s 8273
= 190 8308
imp 8309 89
all 8310
imp 8311 89
imp 8312 5408
all 8313
all 8314
s 6792
* 8316 5
s 8317
= 8218 8318
imp 8319 89
all 8320
imp 8321 89
* 1 8318
+ 8323 8216
= 17 8324
imp 8325 89
all 8326
imp 8327 89
imp 8328 89
imp 8322 8329
imp 8330 89
imp 8331 89
imp 8315 8332
imp 8333 89
imp 8334 89
imp 2430 8335
imp 8336 89
imp 8337 89
all 8338
imp 8339 89
imp 8340 89
all 8341
imp 8342 89
imp 8307 8343
imp 2525 5408
all 8345
all 8346
= 8218 2534
imp 8348 89
all 8349
imp 8350 89
+ 2539 8216
= 17 8352
imp 8353 89
all 8354
imp 8355 89
imp 8356 89
imp 8351 8357
imp 8358 89
imp 8359 89
imp 8347 8360
imp 8361 89
imp 8362 89
imp 2430 8363
imp 8364 89
imp 8365 89
all 8366
imp 8367 89
imp 8368 89
all 8369
imp 8370 89
imp 5899 8371
all 8372
spec 3551 5392 5750
spec 8373 7690 8374
spec 8344 1 8375
mp 7774 8376 5750
subst 8271 7691 548 8189 8377
mp 8242 8244 8378
subst 3020 148 8215 8379 6507
= 8 5393
imp 8381 89
all 8382
imp 8383 89
imp 129 7237
imp 4381 8385
all 8386
spec 146 6 5750
spec 8387 1 8388
spec 5799 8215 8389
imp 8307 5797
imp 7848 8391
= 190 5342
imp 8393 89
all 8394
imp 8395 89
imp 8396 5408
all 8397
all 8398
* 6911 5
s 8400
= 701 8401
imp 8402 89
all 8403
imp 8404 89
* 1 8401
+ 8406 133
= 17 8407
imp 8408 89
all 8409
imp 8410 89
imp 8411 89
imp 8405 8412
imp 8413 89
imp 8414 89
imp 8399 8415
imp 8416 89
imp 8417 89
imp 2430 8418
imp 8419 89
imp 8420 89
all 8421
imp 8422 89
imp 8423 89
all 8424
imp 8425 89
imp 8426 207
imp 7895 8427
all 8428
= 252 5317
imp 8430 89
all 8431
imp 8432 89
+ 5317 1
= 8434 908
imp 8435 89
all 8436
imp 8437 89
spec 7326 7690 5750
mp 7950 8439 8191
= 8434 555
imp 8441 89
all 8442
imp 8443 89
= 5549 726
imp 8445 89
all 8446
imp 8447 89
= 5549 5
imp 8449 89
all 8450
imp 8451 89
imp 7575 8452
imp 8448 8453
= 6683 17
imp 8455 89
all 8456
imp 8457 89
= 6683 5
imp 8459 89
all 8460
imp 8461 89
imp 129 8462
imp 8458 8463
all 8464
spec 146 7690 5750
spec 8465 548 8466
spec 8454 726 8467
= 8434 5318
imp 8469 89
all 8470
imp 8471 89
= 5549 5569
imp 8473 89
all 8474
imp 8475 89
imp 7958 8452
imp 8476 8477
spec 8465 7691 8466
spec 8478 548 8479
spec 123 7690 5750
mp 8472 8480 8481
mp 7950 8482 8191
mp 8444 8468 8483
mp 7562 8484 5750
mp 8438 8440 8485
+ 51 5626
= 8487 7690
spec 8431 5626 5750
+ 51 5316
= 8490 1
= 1 5317
subst 8492 7690 7979 8082 8080
= 8490 252
refl 8487
law 8495
subst 8494 5626 7978 8078 8496
subst 8491 7979 7690 8493 8497
mp 8488 8489 8498
intro 8499
mp 8433 8486 8500
spec 8429 5 8501
spec 8392 1 8502
mp 7813 8503 5750
mp 7774 8504 5750
mp 207 8390 8505
+ 4973 1
= 8507 5393
imp 8508 89
all 8509
imp 8510 89
= 8 4973
imp 8512 89
all 8513
imp 8514 89
* 17 51
= 25 8516
imp 8517 89
all 8518
imp 8519 89
+ 8516 1
= 8521 5
imp 8522 89
all 8523
imp 8524 89
imp 8525 129
imp 8520 8526
spec 146 1 5750
spec 145 52 8528
spec 8527 8215 8529
= 1 52
spec 131 1 5750
spec 130 52 8532
= 1 4973
spec 53 1 5750
refl 52
law 8536
subst 8534 52 1 8535 8537
mp 8531 8533 8538
mp 8515 8530 8539
+ 5393 1
= 8541 5393
imp 8542 89
all 8543
imp 8544 89
* 17 5392
= 8521 8546
imp 8547 89
all 8548
imp 8549 89
+ 8546 1
= 8551 5
imp 8552 89
all 8553
imp 8554 89
imp 8555 8525
imp 8550 8556
* 133 51
+ 8558 1
= 8559 17
imp 8560 89
all 8561
imp 8562 89
= 8559 5
imp 8564 89
all 8565
imp 8566 89
imp 129 8567
imp 8563 8568
all 8569
spec 146 52 5750
spec 8570 8215 8571
spec 8557 8215 8572
= 25 17
imp 8574 89
all 8575
imp 8576 89
= 8521 69
imp 8578 89
all 8579
imp 8580 89
imp 265 8581
imp 8577 8582
= 134 133
imp 8584 89
all 8585
imp 8586 89
= 1216 169
imp 8588 89
all 8589
imp 8590 89
imp 129 8591
imp 8587 8592
all 8593
spec 178 1 5750
spec 177 1 8595
spec 8594 51 8596
spec 8583 5392 8597
mp 107 8598 7635
+ 51 2118
= 8600 5392
spec 7625 2118 5750
= 8600 1
+ 51 6163
+ 51 8604
= 1 5392
= 5392 1
+ 8604 51
= 8608 1
+ 6163 51
+ 51 8610
= 8611 252
+ 6163 1
+ 51 252
= 8613 8614
spec 6229 51 6230
spec 8615 51 8616
refl 8611
law 8618
subst 8612 8610 8604 8617 8619
+ 8604 1
+ 51 8613
= 8621 8622
spec 6229 6163 6230
spec 8623 51 8624
subst 8609 8611 8605 8620 8625
s 8604
= 1 8608
+ 8604 0
s 8629
= 8630 214
add0 8604
law 8632
refl 8630
law 8634
subst 8631 8629 8604 8633 8635
addS 8604 0
law 8637
subst 8609 8630 8627 8636 8638
refl 8608
law 8640
subst 8628 8608 8627 8639 8641
= 5392 214
= 2118 1
s 6163
= 1 8610
= 8610 1
+ 6163 0
s 8648
= 8649 214
add0 6163
law 8651
refl 8649
law 8653
subst 8650 8648 6163 8652 8654
addS 6163 0
law 8656
subst 8647 8649 8645 8655 8657
refl 8610
law 8659
subst 8646 8610 8645 8658 8660
= 2118 214
refl 2118
law 8663
subst 8662 753 6163 6212 8664
subst 8644 8645 8610 8661 8665
subst 8644 8610 8604 8617 8666
refl 5392
law 8668
subst 8643 2118 8604 8667 8669
subst 8607 8627 8608 8642 8670
subst 8607 8608 8605 8626 8671
subst 8606 5392 8605 8672 8669
= 8600 252
refl 8600
law 8675
subst 8674 2118 8604 8667 8676
subst 8603 8605 5392 8673 8677
mp 8601 8602 8678
intro 8679
mp 7627 8599 8680
mp 8511 8573 8681
= 8215 8215
= 5393 1
imp 8684 8555
spec 131 8215 5750
spec 8685 8215 8686
refl 8215
law 8688
mp 8683 8687 8689
mp 8545 8682 8690
mp 8511 8540 8691
mp 8384 8506 8692
subst 5797 8215 148 8380 8693
subst 7781 5 400 8214 8694
mp 4498 5750 8695
intro 8696
gen 8697
mp 7776 7777 8698
intro 8699
dne 8700
mp 3903 5750 8701
intro 8702
gen 8703
mp 7708 7740 8704
intro 8705
dne 8706
mp 1679 5750 8707
intro 8708
gen 8709
mp 217 7689 8710
intro 8711
dne 8712
mp 3393 5750 8713
intro 8714
mp 5816 7661 8715
intro 8716
dne 8717
mp 3393 5750 8718
intro 8719
gen 8720
mp 5819 5820 8721
intro 8722
dne 8723
mp 207 5750 8724
intro 8725
= 2134 806
imp 8727 89
all 8728
imp 8729 89
+ 811 753
= 555 8731
imp 8732 89
all 8733
imp 8734 89
imp 8735 89
imp 8730 8736
imp 8737 89
* 597 555
s 8739
= 701 8740
imp 8741 89
all 8742
imp 8743 89
* 1 8740
+ 8745 133
= 726 8746
imp 8747 89
all 8748
imp 8749 89
imp 8750 89
imp 8744 8751
imp 8752 89
= 7 8740
imp 8754 89
all 8755
imp 8756 89
+ 8745 5
= 726 8758
imp 8759 89
all 8760
imp 8761 89
imp 8762 89
imp 8757 8763
imp 8764 89
imp 8765 1259
imp 8753 8766
= 190 2252
imp 8768 89
all 8769
imp 8770 89
+ 2257 17
= 908 8772
imp 8773 89
all 8774
imp 8775 89
imp 8776 89
imp 8771 8777
imp 8778 89
= 7 2252
imp 8780 89
all 8781
imp 8782 89
+ 2257 5
= 908 8784
imp 8785 89
all 8786
imp 8787 89
imp 8788 89
imp 8783 8789
imp 8790 89
imp 8791 125
imp 8779 8792
all 8793
= 7 2352
imp 8795 89
all 8796
imp 8797 89
+ 2358 5
= 2357 8799
imp 8800 89
all 8801
imp 8802 89
imp 8803 89
imp 8798 8804
imp 8805 89
imp 8806 125
imp 2366 8807
all 8808
all 8809
= 2285 498
imp 8811 89
all 8812
imp 8813 89
imp 8814 89
imp 496 8815
imp 8816 89
= 2285 653
imp 8818 89
all 8819
imp 8820 89
imp 8821 89
imp 652 8822
imp 8823 89
imp 8824 125
imp 8817 8825
all 8826
all 8827
all 8828
spec 666 548 5750
spec 8829 400 8830
spec 8810 17 8831
spec 8794 5 8832
spec 8767 753 8833
mp 819 8834 5750
* 6 555
s 8836
= 2134 8837
imp 8838 89
all 8839
imp 8840 89
* 1 8837
+ 8842 753
= 726 8843
imp 8844 89
all 8845
imp 8846 89
imp 8847 89
imp 8841 8848
imp 8849 89
refl 17
law 8851
subst 1032 17 753 5750 8852
subst 8850 753 17 8853 5750
mp 8738 8835 8854
refl 5
law 8856
subst 986 5 753 8855 8857
= 2134 5
imp 8859 89
all 8860
imp 8861 89
s 5392
s 8863
s 8864
s 8865
s 8866
s 8867
s 8868
s 8869
s 8870
s 8871
s 8872
s 8873
s 8874
+ 8875 1
= 8876 2625
imp 8877 89
all 8878
imp 8879 89
+ 2630 8874
= 17 8881
imp 8882 89
all 8883
imp 8884 89
imp 8885 89
imp 8880 8886
imp 8887 89
imp 8888 89
imp 5411 8889
imp 8890 89
imp 8891 89
imp 2430 8892
imp 8893 89
imp 8894 89
all 8895
imp 8896 89
imp 8897 89
all 8898
imp 8899 89
imp 5587 2991
imp 8901 89
imp 8902 89
imp 2430 8903
imp 8904 89
imp 8905 89
all 8906
imp 8907 89
imp 8908 89
all 8909
imp 8910 89
imp 5598 125
imp 8911 8912
imp 6262 3754
imp 8914 89
imp 8915 89
imp 2430 8916
imp 8917 89
imp 8918 89
all 8919
imp 8920 89
imp 8921 89
all 8922
imp 8923 89
imp 6286 125
imp 8924 8925
all 8926
spec 6075 17 6076
spec 8927 1 8928
spec 8913 8874 8929
mp 5422 8930 5750
= 8876 4992
imp 8932 89
all 8933
imp 8934 89
+ 4997 8874
= 17 8936
imp 8937 89
all 8938
imp 8939 89
imp 8940 89
imp 8935 8941
imp 8942 89
imp 8943 89
imp 6083 8944
imp 8945 89
imp 8946 89
imp 2430 8947
imp 8948 89
imp 8949 89
all 8950
imp 8951 89
imp 8952 89
all 8953
imp 8954 89
imp 5281 5408
all 8956
all 8957
= 701 5289
imp 8959 89
all 8960
imp 8961 89
+ 5294 133
= 17 8963
imp 8964 89
all 8965
imp 8966 89
imp 8967 89
imp 8962 8968
imp 8969 89
imp 8970 89
imp 8958 8971
imp 8972 89
imp 8973 89
imp 2430 8974
imp 8975 89
imp 8976 89
all 8977
imp 8978 89
imp 8979 89
all 8980
imp 8981 89
* 5392 5392
= 8983 1
+ 51 8605
+ 51 8985
+ 51 8986
+ 51 8987
+ 51 8988
+ 51 8989
+ 51 8990
+ 51 8991
+ 51 8992
+ 51 8993
+ 51 8994
+ 51 8995
= 1 8874
= 8874 1
+ 8995 51
= 8999 1
+ 8994 51
+ 51 9001
= 9002 252
= 9001 1
+ 8993 51
+ 51 9005
= 9006 252
= 9005 1
+ 8992 51
+ 51 9009
= 9010 252
= 9009 1
+ 8991 51
+ 51 9013
= 9014 252
= 9013 1
+ 8990 51
+ 51 9017
= 9018 252
= 9017 1
+ 8989 51
+ 51 9021
= 9022 252
= 9021 1
+ 8988 51
+ 51 9025
= 9026 252
= 9025 1
+ 8987 51
+ 51 9029
= 9030 252
= 9029 1
+ 8986 51
+ 51 9033
= 9034 252
= 9033 1
+ 8985 51
+ 51 9037
= 9038 252
= 9037 1
+ 8605 51
+ 51 9041
= 9042 252
= 9041 1
+ 51 8608
= 9045 252
refl 9045
law 9047
subst 9046 8608 8605 8626 9048
+ 8605 1
+ 51 8621
= 9050 9051
spec 6229 8604 6230
spec 9052 51 9053
subst 9044 9045 8985 9049 9054
refl 9042
law 9056
subst 9043 9041 8985 9055 9057
+ 8985 1
+ 51 9050
= 9059 9060
spec 6229 8605 6230
spec 9061 51 9062
subst 9040 9042 8986 9058 9063
refl 9038
law 9065
subst 9039 9037 8986 9064 9066
+ 8986 1
+ 51 9059
= 9068 9069
spec 6229 8985 6230
spec 9070 51 9071
subst 9036 9038 8987 9067 9072
refl 9034
law 9074
subst 9035 9033 8987 9073 9075
+ 8987 1
+ 51 9068
= 9077 9078
spec 6229 8986 6230
spec 9079 51 9080
subst 9032 9034 8988 9076 9081
refl 9030
law 9083
subst 9031 9029 8988 9082 9084
+ 8988 1
+ 51 9077
= 9086 9087
spec 6229 8987 6230
spec 9088 51 9089
subst 9028 9030 8989 9085 9090
refl 9026
law 9092
subst 9027 9025 8989 9091 9093
+ 8989 1
+ 51 9086
= 9095 9096
spec 6229 8988 6230
spec 9097 51 9098
subst 9024 9026 8990 9094 9099
refl 9022
law 9101
subst 9023 9021 8990 9100 9102
+ 8990 1
+ 51 9095
= 9104 9105
spec 6229 8989 6230
spec 9106 51 9107
subst 9020 9022 8991 9103 9108
refl 9018
law 9110
subst 9019 9017 8991 9109 9111
+ 8991 1
+ 51 9104
= 9113 9114
spec 6229 8990 6230
spec 9115 51 9116
subst 9016 9018 8992 9112 9117
refl 9014
law 9119
subst 9015 9013 8992 9118 9120
+ 8992 1
+ 51 9113
= 9122 9123
spec 6229 8991 6230
spec 9124 51 9125
subst 9012 9014 8993 9121 9126
refl 9010
law 9128
subst 9011 9009 8993 9127 9129
+ 8993 1
+ 51 9122
= 9131 9132
spec 6229 8992 6230
spec 9133 51 9134
subst 9008 9010 8994 9130 9135
refl 9006
law 9137
subst 9007 9005 8994 9136 9138
+ 8994 1
+ 51 9131
= 9140 9141
spec 6229 8993 6230
spec 9142 51 9143
subst 9004 9006 8995 9139 9144
refl 9002
law 9146
subst 9003 9001 8995 9145 9147
+ 8995 1
+ 51 9140
= 9149 9150
spec 6229 8994 6230
spec 9151 51 9152
subst 9000 9002 8996 9148 9153
s 8995
= 1 8999
+ 8995 0
s 9157
= 9158 214
add0 8995
law 9160
refl 9158
law 9162
subst 9159 9157 8995 9161 9163
addS 8995 0
law 9165
subst 9000 9158 9155 9164 9166
refl 8999
law 9168
subst 9156 8999 9155 9167 9169
= 8874 214
= 8873 1
s 8994
= 1 9001
+ 8994 0
s 9175
= 9176 214
add0 8994
law 9178
refl 9176
law 9180
subst 9177 9175 8994 9179 9181
addS 8994 0
law 9183
subst 9004 9176 9173 9182 9184
refl 9001
law 9186
subst 9174 9001 9173 9185 9187
= 8873 214
= 8872 1
s 8993
= 1 9005
+ 8993 0
s 9193
= 9194 214
add0 8993
law 9196
refl 9194
law 9198
subst 9195 9193 8993 9197 9199
addS 8993 0
law 9201
subst 9008 9194 9191 9200 9202
refl 9005
law 9204
subst 9192 9005 9191 9203 9205
= 8872 214
= 8871 1
s 8992
= 1 9009
+ 8992 0
s 9211
= 9212 214
add0 8992
law 9214
refl 9212
law 9216
subst 9213 9211 8992 9215 9217
addS 8992 0
law 9219
subst 9012 9212 9209 9218 9220
refl 9009
law 9222
subst 9210 9009 9209 9221 9223
= 8871 214
= 8870 1
s 8991
= 1 9013
+ 8991 0
s 9229
= 9230 214
add0 8991
law 9232
refl 9230
law 9234
subst 9231 9229 8991 9233 9235
addS 8991 0
law 9237
subst 9016 9230 9227 9236 9238
refl 9013
law 9240
subst 9228 9013 9227 9239 9241
= 8870 214
= 8869 1
s 8990
= 1 9017
+ 8990 0
s 9247
= 9248 214
add0 8990
law 9250
refl 9248
law 9252
subst 9249 9247 8990 9251 9253
addS 8990 0
law 9255
subst 9020 9248 9245 9254 9256
refl 9017
law 9258
subst 9246 9017 9245 9257 9259
= 8869 214
= 8868 1
s 8989
= 1 9021
+ 8989 0
s 9265
= 9266 214
add0 8989
law 9268
refl 9266
law 9270
subst 9267 9265 8989 9269 9271
addS 8989 0
law 9273
subst 9024 9266 9263 9272 9274
refl 9021
law 9276
subst 9264 9021 9263 9275 9277
= 8868 214
= 8867 1
s 8988
= 1 9025
+ 8988 0
s 9283
= 9284 214
add0 8988
law 9286
refl 9284
law 9288
subst 9285 9283 8988 9287 9289
addS 8988 0
law 9291
subst 9028 9284 9281 9290 9292
refl 9025
law 9294
subst 9282 9025 9281 9293 9295
= 8867 214
= 8866 1
s 8987
= 1 9029
+ 8987 0
s 9301
= 9302 214
add0 8987
law 9304
refl 9302
law 9306
subst 9303 9301 8987 9305 9307
addS 8987 0
law 9309
subst 9032 9302 9299 9308 9310
refl 9029
law 9312
subst 9300 9029 9299 9311 9313
= 8866 214
= 8865 1
s 8986
= 1 9033
+ 8986 0
s 9319
= 9320 214
add0 8986
law 9322
refl 9320
law 9324
subst 9321 9319 8986 9323 9325
addS 8986 0
law 9327
subst 9036 9320 9317 9326 9328
refl 9033
law 9330
subst 9318 9033 9317 9329 9331
= 8865 214
= 8864 1
s 8985
= 1 9037
+ 8985 0
s 9337
= 9338 214
add0 8985
law 9340
refl 9338
law 9342
subst 9339 9337 8985 9341 9343
addS 8985 0
law 9345
subst 9040 9338 9335 9344 9346
refl 9037
law 9348
subst 9336 9037 9335 9347 9349
= 8864 214
= 8863 1
s 8605
= 1 9041
+ 8605 0
s 9355
= 9356 214
add0 8605
law 9358
refl 9356
law 9360
subst 9357 9355 8605 9359 9361
addS 8605 0
law 9363
subst 9044 9356 9353 9362 9364
refl 9041
law 9366
subst 9354 9041 9353 9365 9367
= 8863 214
refl 8863
law 9370
subst 9369 5392 8605 8672 9371
subst 9352 9353 9041 9368 9372
subst 9352 9041 8985 9055 9373
refl 8864
law 9375
subst 9351 8863 8985 9374 9376
subst 9334 9335 9037 9350 9377
subst 9334 9037 8986 9064 9378
refl 8865
law 9380
subst 9333 8864 8986 9379 9381
subst 9316 9317 9033 9332 9382
subst 9316 9033 8987 9073 9383
refl 8866
law 9385
subst 9315 8865 8987 9384 9386
subst 9298 9299 9029 9314 9387
subst 9298 9029 8988 9082 9388
refl 8867
law 9390
subst 9297 8866 8988 9389 9391
subst 9280 9281 9025 9296 9392
subst 9280 9025 8989 9091 9393
refl 8868
law 9395
subst 9279 8867 8989 9394 9396
subst 9262 9263 9021 9278 9397
subst 9262 9021 8990 9100 9398
refl 8869
law 9400
subst 9261 8868 8990 9399 9401
subst 9244 9245 9017 9260 9402
subst 9244 9017 8991 9109 9403
refl 8870
law 9405
subst 9243 8869 8991 9404 9406
subst 9226 9227 9013 9242 9407
subst 9226 9013 8992 9118 9408
refl 8871
law 9410
subst 9225 8870 8992 9409 9411
subst 9208 9209 9009 9224 9412
subst 9208 9009 8993 9127 9413
refl 8872
law 9415
subst 9207 8871 8993 9414 9416
subst 9190 9191 9005 9206 9417
subst 9190 9005 8994 9136 9418
refl 8873
law 9420
subst 9189 8872 8994 9419 9421
subst 9172 9173 9001 9188 9422
subst 9172 9001 8995 9145 9423
refl 8874
law 9425
subst 9171 8873 8995 9424 9426
subst 8998 9155 8999 9170 9427
subst 8998 8999 8996 9154 9428
subst 8997 8874 8996 9429 9426
* 8605 8605
= 9431 1
+ 8605 8992
= 9433 1
+ 8604 8992
+ 51 9435
= 9436 252
= 9435 1
+ 6163 8992
+ 51 9439
= 9440 252
spec 8615 8992 8616
refl 9440
law 9443
subst 9441 9439 8994 9442 9444
spec 8623 8992 8624
subst 9438 9440 8995 9445 9446
refl 9436
law 9448
subst 9437 9435 8995 9447 9449
spec 9052 8992 9053
subst 9434 9436 8996 9450 9451
* 51 8605
* 8604 8605
+ 9453 9454
= 9455 1
+ 8605 9454
= 9457 9050
= 9454 1
+ 8605 8988
= 9460 1
+ 8604 8988
+ 51 9462
= 9463 252
= 9462 1
+ 6163 8988
+ 51 9466
= 9467 252
spec 8615 8988 8616
refl 9467
law 9470
subst 9468 9466 8990 9469 9471
spec 8623 8988 8624
subst 9465 9467 8991 9472 9473
refl 9463
law 9475
subst 9464 9462 8991 9474 9476
spec 9052 8988 9053
subst 9461 9463 8992 9477 9478
* 6163 8605
+ 9453 9480
= 9481 1
+ 8605 9480
= 9483 9050
= 9480 1
+ 8605 8605
= 9486 1
+ 8604 8605
+ 51 9488
= 9489 252
= 9488 1
+ 6163 8605
+ 51 9492
= 9493 252
spec 8615 8605 8616
refl 9493
law 9496
subst 9494 9492 8986 9495 9497
spec 8623 8605 8624
subst 9491 9493 8987 9498 9499
refl 9489
law 9501
subst 9490 9488 8987 9500 9502
spec 9052 8605 9053
subst 9487 9489 8988 9503 9504
+ 9453 9453
= 9506 1
+ 8605 9453
= 9508 9050
= 9453 1
* 51 8604
+ 1601 9511
= 9512 1
+ 51 9511
= 9514 252
= 9511 1
* 51 6163
+ 1601 9517
= 9518 1
+ 51 9517
= 9520 252
= 9517 1
+ 1601 1601
= 9523 1
+ 51 1601
= 9525 252
refl 9525
law 9527
subst 9526 1601 51 8125 9528
+ 1 1601
= 9523 9530
refl 9523
law 9532
subst 9531 1601 51 8125 9533
subst 9524 9525 6163 9529 9534
spec 8132 51 8138
subst 9522 9523 6163 9535 9536
refl 9520
law 9538
subst 9521 9517 6163 9537 9539
+ 1 9517
= 9518 9541
refl 9518
law 9543
subst 9542 1601 51 8125 9544
subst 9519 9520 8604 9540 9545
spec 8132 6163 8138
subst 9516 9518 8604 9546 9547
refl 9514
law 9549
subst 9515 9511 8604 9548 9550
+ 1 9511
= 9512 9552
refl 9512
law 9554
subst 9553 1601 51 8125 9555
subst 9513 9514 8605 9551 9556
spec 8132 8604 8138
subst 9510 9512 8605 9557 9558
refl 9508
law 9560
subst 9509 9453 8605 9559 9561
+ 1 9453
= 9506 9563
refl 9506
law 9565
subst 9564 9453 8605 9559 9566
subst 9507 9508 9486 9562 9567
spec 6185 8605 6192
subst 9485 9506 9486 9568 9569
subst 9485 9486 8988 9505 9570
refl 9483
law 9572
subst 9484 9480 8988 9571 9573
+ 1 9480
= 9481 9575
refl 9481
law 9577
subst 9576 9453 8605 9559 9578
subst 9482 9483 9460 9574 9579
* 8604 1
+ 55 6183
= 9581 9582
spec 6190 6163 6191
spec 9583 8605 9584
subst 9459 9481 9460 9580 9585
subst 9459 9460 8992 9479 9586
refl 9457
law 9588
subst 9458 9454 8992 9587 9589
+ 1 9454
= 9455 9591
refl 9455
law 9593
subst 9592 9453 8605 9559 9594
subst 9456 9457 9433 9590 9595
* 8605 1
+ 55 9581
= 9597 9598
spec 6190 8604 6191
spec 9599 8605 9600
subst 9432 9455 9433 9596 9601
subst 9432 9433 8996 9452 9602
* 8605 5392
= 9604 9597
refl 9604
law 9606
subst 9605 5392 8605 8672 9607
= 8983 8215
refl 8983
law 9610
subst 9609 5392 8605 8672 9611
subst 8984 9604 9431 9608 9612
subst 8984 9431 8996 9603 9613
subst 8984 8996 8874 9430 9614
spec 5314 5392 5750
subst 8982 8983 8874 9615 9616
subst 8955 753 17 8853 9617
mp 8900 8931 9618
refl 1
law 9620
subst 776 1 8874 9619 9621
+ 2118 8871
= 9623 8874
= 2134 8874
imp 9625 89
spec 9626 8871 5750
= 9623 1
+ 8604 8993
= 9629 1
+ 6163 8993
+ 51 9631
= 9632 252
spec 8615 8993 8616
refl 9632
law 9635
subst 9633 9631 8995 9634 9636
spec 8623 8993 8624
subst 9630 9632 8996 9637 9638
+ 8604 8871
= 9640 8621
refl 9640
law 9642
subst 9641 8871 8993 9414 9643
+ 1 8871
= 9623 9645
refl 9623
law 9647
subst 9646 2118 8604 8667 9648
subst 9628 9640 9629 9644 9649
subst 9628 9629 8996 9639 9650
subst 9628 8996 8874 9430 9651
mp 9624 9627 9652
intro 9653
subst 8862 8874 1 9622 9654
subst 415 753 5 8858 9655
mp 207 5750 9656
intro 9657
mp 5814 8726 9658
intro 9659
dne 9660
mp 207 5750 9661
intro 9662
= 754 806
imp 9664 89
all 9665
imp 9666 89
+ 811 51
= 555 9668
imp 9669 89
all 9670
imp 9671 89
imp 9672 89
imp 9667 9673
imp 9674 89
spec 8767 51 8833
mp 819 9676 5750
= 754 8837
imp 9678 89
all 9679
imp 9680 89
+ 8842 51
= 726 9682
imp 9683 89
all 9684
imp 9685 89
imp 9686 89
imp 9681 9687
imp 9688 89
subst 1032 17 51 5750 8852
subst 9689 51 17 9690 5750
mp 9675 9677 9691
subst 986 5 51 9692 8857
+ 8863 1
= 9694 2625
imp 9695 89
all 9696
imp 9697 89
+ 2630 5392
= 17 9699
imp 9700 89
all 9701
imp 9702 89
imp 9703 89
imp 9698 9704
imp 9705 89
imp 9706 89
imp 5411 9707
imp 9708 89
imp 9709 89
imp 2430 9710
imp 9711 89
imp 9712 89
all 9713
imp 9714 89
imp 9715 89
all 9716
imp 9717 89
spec 8913 5392 8929
mp 5422 9719 5750
= 9694 4992
imp 9721 89
all 9722
imp 9723 89
+ 4997 5392
= 17 9725
imp 9726 89
all 9727
imp 9728 89
imp 9729 89
imp 9724 9730
imp 9731 89
imp 9732 89
imp 6083 9733
imp 9734 89
imp 9735 89
imp 2430 9736
imp 9737 89
imp 9738 89
all 9739
imp 9740 89
imp 9741 89
all 9742
imp 9743 89
spec 5276 5392 5750
subst 9744 51 17 9690 9745
mp 9718 9720 9746
subst 776 1 5392 9747 9621
+ 753 753
= 9749 5392
= 754 5392
imp 9751 89
spec 9752 753 5750
= 9749 1
+ 6163 6163
spec 8615 6163 8616
+ 6163 753
= 9757 8613
refl 9757
law 9759
subst 9758 753 6163 6212 9760
+ 1 753
= 9749 9762
refl 9749
law 9764
subst 9763 753 6163 6212 9765
subst 9754 9757 9755 9761 9766
subst 9754 9755 8605 9756 9767
subst 9754 8605 5392 8673 9768
mp 9750 9753 9769
intro 9770
subst 972 5392 1 9748 9771
subst 415 51 5 9693 9772
mp 207 5750 9773
intro 9774
mp 1804 9663 9775
intro 9776
dne 9777
intro 9778
intro 9779
gen 9780
gen 9781
intro 9782
intro 9783
intro 9784
= 8 400
imp 9786 89
all 9787
imp 9788 89
imp 917 5735
all 9790
all 9791
imp 265 9792
imp 9789 9793
imp 1215 9794
spec 9795 1 5750
imp 142 207
imp 1910 9797
spec 5800 5 5801
spec 9798 17 9799
mp 415 9800 5750
= 701 6
imp 9802 89
all 9803
imp 9804 89
imp 9805 142
spec 288 5 5750
spec 9806 17 9807
mp 622 9808 5750
mp 411 9801 9809
mp 459 9796 9810
intro 9811
gen 9812
mp 5778 9785 9813
intro 9814
gen 9815
intro 9816
gen 9817
mp 5787 5812 9818
mp 5762 5784 9819
intro 9820
intro 9821
intro 9822
intro 9823
intro 9824
gen 9825
gen 9826
gen 9827
mp 5749 5754 9828
intro 9829
= 7870 400
imp 9831 89
all 9832
imp 9833 89
imp 9834 212
= 3031 6682
imp 9836 89
all 9837
imp 9838 89
= 4500 8273
* 753 2720
+ 9841 51
= 190 9842
imp 9843 89
all 9844
imp 9845 89
imp 9846 2454
all 9847
all 9848
s 5333
* 9850 5
s 9851
= 2719 9852
imp 9853 89
all 9854
imp 9855 89
* 1 9852
+ 9857 400
= 17 9858
imp 9859 89
all 9860
imp 9861 89
imp 9862 89
imp 9856 9863
imp 9864 89
imp 9865 89
imp 9849 9866
imp 9867 89
imp 9868 89
imp 2430 9869
imp 9870 89
imp 9871 89
all 9872
imp 9873 89
imp 9874 89
all 9875
imp 9876 89
imp 9877 4552
imp 9878 89
imp 9879 89
imp 9840 9880
imp 9881 89
imp 9882 89
all 9883
imp 9884 89
imp 9885 89
all 9886
imp 9887 89
imp 9888 89
all 9889
imp 9890 89
imp 9891 89
all 9892
imp 9893 89
imp 9839 9894
imp 9895 89
imp 9835 9896
imp 9897 89
imp 9898 89
all 9899
+ 6792 1
= 9901 17
imp 9902 89
all 9903
imp 9904 89
imp 9905 212
= 25 5330
imp 9907 89
all 9908
imp 9909 89
= 2317 5342
* 753 2749
+ 9912 51
= 190 9913
imp 9914 89
all 9915
imp 9916 89
imp 9917 2454
all 9918
all 9919
* 753 2292
+ 9921 51
s 9922
* 9923 5
s 9924
= 2719 9925
imp 9926 89
all 9927
imp 9928 89
* 1 9925
+ 9930 400
= 17 9931
imp 9932 89
all 9933
imp 9934 89
imp 9935 89
imp 9929 9936
imp 9937 89
imp 9938 89
imp 9920 9939
imp 9940 89
imp 9941 89
imp 2430 9942
imp 9943 89
imp 9944 89
all 9945
imp 9946 89
imp 9947 89
all 9948
imp 9949 89
imp 9950 3397
imp 9951 89
imp 9952 89
imp 9911 9953
imp 9954 89
imp 9955 89
all 9956
imp 9957 89
imp 9958 89
all 9959
imp 9960 89
imp 9961 89
all 9962
imp 9963 89
imp 9964 89
all 9965
imp 9966 89
imp 9910 9967
imp 9968 89
imp 9906 9969
imp 9970 89
imp 9971 89
all 9972
imp 9973 89
spec 4375 5317 5750
spec 9974 133 9975
= 134 167
imp 9977 89
all 9978
imp 9979 89
= 1253 167
imp 9981 89
all 9982
imp 9983 89
= 134 1151
imp 9985 89
all 9986
imp 9987 89
= 149 7203
imp 9989 89
all 9990
imp 9991 89
+ 7203 1
= 9993 5
imp 9994 89
all 9995
imp 9996 89
imp 9997 671
imp 9992 9998
= 3031 5
imp 10000 89
all 10001
imp 10002 89
imp 129 10003
imp 3035 10004
all 10005
spec 146 17 5750
spec 10006 274 10007
spec 9999 169 10008
s 7427
+ 10010 1
= 10011 599
imp 10012 89
all 10013
imp 10014 89
imp 10015 212
= 2719 7427
imp 10017 89
all 10018
imp 10019 89
+ 2892 133
+ 2892 726
= 10021 10022
+ 2721 2720
= 190 10024
imp 10025 89
all 10026
imp 10027 89
imp 10028 2454
all 10029
all 10030
+ 3917 2285
s 10032
* 10033 5
s 10034
= 2719 10035
imp 10036 89
all 10037
imp 10038 89
* 1 10035
+ 10040 400
= 17 10041
imp 10042 89
all 10043
imp 10044 89
imp 10045 89
imp 10039 10046
imp 10047 89
imp 10048 89
imp 10031 10049
imp 10050 89
imp 10051 89
imp 2430 10052
imp 10053 89
imp 10054 89
all 10055
imp 10056 89
imp 10057 89
all 10058
imp 10059 89
= 598 4058
imp 10061 89
all 10062
imp 10063 89
+ 4063 148
= 17 10065
imp 10066 89
all 10067
imp 10068 89
imp 10069 89
imp 10064 10070
imp 10071 89
imp 10072 89
imp 4055 10073
imp 10074 89
imp 10075 89
imp 2430 10076
imp 10077 89
imp 10078 89
all 10079
imp 10080 89
imp 10081 89
all 10082
imp 10083 89
imp 10084 3106
imp 10085 89
imp 10086 89
imp 10060 10087
imp 10088 89
imp 10089 89
imp 10023 10090
imp 10091 89
imp 10092 89
all 10093
imp 10094 89
imp 10095 89
all 10096
imp 10097 89
imp 10098 89
all 10099
imp 10100 89
imp 10101 89
all 10102
imp 10103 89
imp 10020 10104
imp 10105 89
imp 10016 10106
imp 10107 89
* 10010 555
s 10109
= 701 10110
imp 10111 89
all 10112
imp 10113 89
* 1 10110
+ 10115 133
= 726 10116
imp 10117 89
all 10118
imp 10119 89
imp 10120 89
imp 10114 10121
imp 10122 89
* 4041 555
s 10124
= 598 10125
imp 10126 89
all 10127
imp 10128 89
* 1 10125
+ 10130 148
= 726 10131
imp 10132 89
all 10133
imp 10134 89
imp 10135 89
imp 10129 10136
imp 10137 89
= 3031 599
imp 10139 89
all 10140
imp 10141 89
= 7432 548
imp 10143 89
all 10144
imp 10145 89
+ 2521 548
+ 10147 1
= 10148 555
imp 10149 89
all 10150
imp 10151 89
= 2704 2521
imp 10153 89
all 10154
imp 10155 89
* 6374 726
s 10157
= 2719 10158
imp 10159 89
all 10160
imp 10161 89
* 1 10158
+ 10163 400
= 908 10164
imp 10165 89
all 10166
imp 10167 89
imp 10168 89
imp 10162 10169
imp 10170 89
s 10147
* 10172 726
s 10173
= 598 10174
imp 10175 89
all 10176
imp 10177 89
* 1 10174
+ 10179 148
= 908 10180
imp 10181 89
all 10182
imp 10183 89
imp 10184 89
imp 10178 10185
imp 10186 89
+ 10172 1
= 10188 2521
imp 10189 89
all 10190
imp 10191 89
imp 10192 212
= 4494 10147
imp 10194 89
all 10195
imp 10196 89
+ 2857 133
= 10198 6287
s 2749
+ 10200 2749
= 190 10201
imp 10202 89
all 10203
imp 10204 89
imp 10205 2454
all 10206
all 10207
+ 2757 2292
s 10209
* 10210 5
s 10211
= 2719 10212
imp 10213 89
all 10214
imp 10215 89
* 1 10212
+ 10217 400
= 17 10218
imp 10219 89
all 10220
imp 10221 89
imp 10222 89
imp 10216 10223
imp 10224 89
imp 10225 89
imp 10208 10226
imp 10227 89
imp 10228 89
imp 2430 10229
imp 10230 89
imp 10231 89
all 10232
imp 10233 89
imp 10234 89
all 10235
imp 10236 89
= 190 10200
imp 10238 89
all 10239
imp 10240 89
imp 10241 2454
all 10242
all 10243
s 2757
* 10245 5
s 10246
= 598 10247
imp 10248 89
all 10249
imp 10250 89
* 1 10247
+ 10252 148
= 17 10253
imp 10254 89
all 10255
imp 10256 89
imp 10257 89
imp 10251 10258
imp 10259 89
imp 10260 89
imp 10244 10261
imp 10262 89
imp 10263 89
imp 2430 10264
imp 10265 89
imp 10266 89
all 10267
imp 10268 89
imp 10269 89
all 10270
imp 10271 89
imp 10272 3106
imp 10273 89
imp 10274 89
imp 10237 10275
imp 10276 89
imp 10277 89
imp 10199 10278
imp 10279 89
imp 10280 89
all 10281
imp 10282 89
imp 10283 89
all 10284
imp 10285 89
imp 10286 89
all 10287
imp 10288 89
imp 10289 89
all 10290
imp 10291 89
imp 10197 10292
imp 10293 89
imp 10193 10294
imp 10295 89
= 149 1118
imp 10297 89
all 10298
imp 10299 89
imp 10296 10300
imp 10187 10301
imp 10171 10302
imp 10156 10303
imp 10152 10304
+ 6295 1
= 10306 726
imp 10307 89
all 10308
imp 10309 89
= 6547 2697
imp 10311 89
all 10312
imp 10313 89
* 6409 908
s 10315
= 4494 10316
imp 10317 89
all 10318
imp 10319 89
* 1 10316
+ 10321 548
= 2357 10322
imp 10323 89
all 10324
imp 10325 89
imp 10326 89
imp 10320 10327
imp 10328 89
* 6296 908
s 10330
= 190 10331
imp 10332 89
all 10333
imp 10334 89
* 1 10331
+ 10336 17
= 2357 10337
imp 10338 89
all 10339
imp 10340 89
imp 10341 89
imp 10335 10342
imp 10343 89
+ 6296 1
= 10345 2697
imp 10346 89
all 10347
imp 10348 89
imp 10349 212
= 2698 6295
imp 10351 89
all 10352
imp 10353 89
+ 3075 133
+ 3075 2357
= 10355 10356
s 2711
+ 10358 2711
= 190 10359
imp 10360 89
all 10361
imp 10362 89
imp 10363 2454
all 10364
all 10365
s 10024
* 10367 5
s 10368
= 2719 10369
imp 10370 89
all 10371
imp 10372 89
* 1 10369
+ 10374 400
= 17 10375
imp 10376 89
all 10377
imp 10378 89
imp 10379 89
imp 10373 10380
imp 10381 89
imp 10382 89
imp 10366 10383
imp 10384 89
imp 10385 89
imp 2430 10386
imp 10387 89
imp 10388 89
all 10389
imp 10390 89
imp 10391 89
all 10392
imp 10393 89
= 190 10358
imp 10395 89
all 10396
imp 10397 89
imp 10398 2454
all 10399
all 10400
s 2721
* 10402 5
s 10403
= 598 10404
imp 10405 89
all 10406
imp 10407 89
* 1 10404
+ 10409 148
= 17 10410
imp 10411 89
all 10412
imp 10413 89
imp 10414 89
imp 10408 10415
imp 10416 89
imp 10417 89
imp 10401 10418
imp 10419 89
imp 10420 89
imp 2430 10421
imp 10422 89
imp 10423 89
all 10424
imp 10425 89
imp 10426 89
all 10427
imp 10428 89
imp 10429 3106
imp 10430 89
imp 10431 89
imp 10394 10432
imp 10433 89
imp 10434 89
imp 10357 10435
imp 10436 89
imp 10437 89
all 10438
imp 10439 89
imp 10440 89
all 10441
imp 10442 89
imp 10443 89
all 10444
imp 10445 89
imp 10446 89
all 10447
imp 10448 89
imp 10354 10449
imp 10450 89
imp 10350 10451
imp 10452 89
= 25 1976
imp 10454 89
all 10455
imp 10456 89
imp 10453 10457
imp 10344 10458
imp 10329 10459
imp 10314 10460
imp 10310 10461
all 10462
+ 10022 1
= 10464 908
imp 10465 89
all 10466
imp 10467 89
= 7571 2892
imp 10469 89
all 10470
imp 10471 89
* 7259 2357
s 10473
= 701 10474
imp 10475 89
all 10476
imp 10477 89
* 1 10474
+ 10479 133
= 2285 10480
imp 10481 89
all 10482
imp 10483 89
imp 10484 89
imp 10478 10485
imp 10486 89
s 10022
* 10488 2357
s 10489
= 190 10490
imp 10491 89
all 10492
imp 10493 89
* 1 10490
+ 10495 17
= 2285 10496
imp 10497 89
all 10498
imp 10499 89
imp 10500 89
imp 10494 10501
imp 10502 89
+ 10488 1
= 10504 2892
imp 10505 89
all 10506
imp 10507 89
imp 10508 212
= 5968 10022
imp 10510 89
all 10511
imp 10512 89
+ 3917 133
= 10514 10032
s 6603
+ 10516 6603
= 190 10517
imp 10518 89
all 10519
imp 10520 89
imp 10521 2454
all 10522
all 10523
s 10201
* 10525 5
s 10526
= 2719 10527
imp 10528 89
all 10529
imp 10530 89
* 1 10527
+ 10532 400
= 17 10533
imp 10534 89
all 10535
imp 10536 89
imp 10537 89
imp 10531 10538
imp 10539 89
imp 10540 89
imp 10524 10541
imp 10542 89
imp 10543 89
imp 2430 10544
imp 10545 89
imp 10546 89
all 10547
imp 10548 89
imp 10549 89
all 10550
imp 10551 89
= 190 10516
imp 10553 89
all 10554
imp 10555 89
imp 10556 2454
all 10557
all 10558
s 10200
* 10560 5
s 10561
= 598 10562
imp 10563 89
all 10564
imp 10565 89
* 1 10562
+ 10567 148
= 17 10568
imp 10569 89
all 10570
imp 10571 89
imp 10572 89
imp 10566 10573
imp 10574 89
imp 10575 89
imp 10559 10576
imp 10577 89
imp 10578 89
imp 2430 10579
imp 10580 89
imp 10581 89
all 10582
imp 10583 89
imp 10584 89
all 10585
imp 10586 89
imp 10587 3106
imp 10588 89
imp 10589 89
imp 10552 10590
imp 10591 89
imp 10592 89
imp 10515 10593
imp 10594 89
imp 10595 89
all 10596
imp 10597 89
imp 10598 89
all 10599
imp 10600 89
imp 10601 89
all 10602
imp 10603 89
imp 10604 89
all 10605
imp 10606 89
imp 10513 10607
imp 10608 89
imp 10509 10609
imp 10610 89
imp 10611 5536
imp 10503 10612
imp 10487 10613
imp 10472 10614
imp 10468 10615
all 10616
all 10617
+ 6445 1
= 10619 2357
imp 10620 89
all 10621
imp 10622 89
= 149 2857
imp 10624 89
all 10625
imp 10626 89
* 4255 2285
s 10628
= 701 10629
imp 10630 89
all 10631
imp 10632 89
* 1 10629
+ 10634 133
= 2292 10635
imp 10636 89
all 10637
imp 10638 89
imp 10639 89
imp 10633 10640
imp 10641 89
* 6446 2285
s 10643
= 190 10644
imp 10645 89
all 10646
imp 10647 89
* 1 10644
+ 10649 17
= 2292 10650
imp 10651 89
all 10652
imp 10653 89
imp 10654 89
imp 10648 10655
imp 10656 89
+ 6446 1
= 10658 2857
imp 10659 89
all 10660
imp 10661 89
imp 10662 212
+ 2857 1
= 10664 6445
imp 10665 89
all 10666
imp 10667 89
+ 2757 133
+ 2757 555
= 10669 10670
s 6647
+ 10672 2292
= 190 10673
imp 10674 89
all 10675
imp 10676 89
imp 10677 2454
all 10678
all 10679
+ 10358 2357
s 10681
* 10682 5
s 10683
= 2719 10684
imp 10685 89
all 10686
imp 10687 89
* 1 10684
+ 10689 400
= 17 10690
imp 10691 89
all 10692
imp 10693 89
imp 10694 89
imp 10688 10695
imp 10696 89
imp 10697 89
imp 10680 10698
imp 10699 89
imp 10700 89
imp 2430 10701
imp 10702 89
imp 10703 89
all 10704
imp 10705 89
imp 10706 89
all 10707
imp 10708 89
= 190 10672
imp 10710 89
all 10711
imp 10712 89
imp 10713 2454
all 10714
all 10715
s 10358
* 10717 5
s 10718
= 598 10719
imp 10720 89
all 10721
imp 10722 89
* 1 10719
+ 10724 148
= 17 10725
imp 10726 89
all 10727
imp 10728 89
imp 10729 89
imp 10723 10730
imp 10731 89
imp 10732 89
imp 10716 10733
imp 10734 89
imp 10735 89
imp 2430 10736
imp 10737 89
imp 10738 89
all 10739
imp 10740 89
imp 10741 89
all 10742
imp 10743 89
imp 10744 3106
imp 10745 89
imp 10746 89
imp 10709 10747
imp 10748 89
imp 10749 89
imp 10671 10750
imp 10751 89
imp 10752 89
all 10753
imp 10754 89
imp 10755 89
all 10756
imp 10757 89
imp 10758 89
all 10759
imp 10760 89
imp 10761 89
all 10762
imp 10763 89
imp 10668 10764
imp 10765 89
imp 10663 10766
imp 10767 89
imp 10768 5536
imp 10657 10769
imp 10642 10770
imp 10627 10771
imp 10623 10772
all 10773
all 10774
all 10775
= 5428 2285
imp 10777 89
all 10778
imp 10779 89
* 599 2292
s 10781
= 701 10782
imp 10783 89
all 10784
imp 10785 89
* 1 10782
+ 10787 133
= 2720 10788
imp 10789 89
all 10790
imp 10791 89
imp 10792 89
imp 10786 10793
imp 10794 89
* 5448 2292
s 10796
= 190 10797
imp 10798 89
all 10799
imp 10800 89
* 1 10797
+ 10802 17
= 2720 10803
imp 10804 89
all 10805
imp 10806 89
imp 10807 89
imp 10801 10808
imp 10809 89
imp 10810 5537
imp 10795 10811
imp 3908 10812
imp 10780 10813
all 10814
all 10815
all 10816
all 10817
spec 10818 597 5750
spec 10776 148 10819
spec 10618 133 10820
spec 10463 17 10821
spec 10305 1 10822
= 6682 1
+ 51 6123
= 1 7427
= 7427 1
+ 6223 148
+ 51 400
+ 10829 1
+ 51 3031
= 10830 10831
spec 6229 148 6230
spec 10832 148 10833
+ 1 400
= 7427 10835
= 599 1
= 3031 10835
spec 15 148 5750
spec 10838 51 10839
+ 400 51
= 1 10841
= 10841 1
+ 400 0
s 10844
= 10845 214
add0 148
law 10847
refl 6240
law 10849
subst 10846 6239 148 10848 10850
addS 148 0
law 10852
subst 10843 6240 597 10851 10853
refl 5125
law 10855
subst 10842 5125 597 10854 10856
subst 10837 5125 6223 10840 10857
refl 6112
law 10859
subst 10836 597 6223 10858 10860
subst 10827 10828 10825 10834 10861
subst 10826 6112 10825 10862 10860
+ 400 400
+ 10864 51
= 10865 1
+ 148 6223
+ 400 252
= 10868 10831
+ 548 8
+ 5 2704
= 10870 10871
all 10872
spec 34 148 5750
spec 10873 51 10874
spec 10869 148 10875
+ 400 10841
= 10877 3031
refl 6140
law 10879
subst 10878 5125 6223 10840 10880
+ 10864 1
+ 400 3031
= 10882 10883
+ 548 5
+ 10885 1
= 10886 10870
all 10887
spec 23 148 5750
spec 10888 148 10889
spec 10884 51 10890
subst 10866 6140 10867 10881 10891
subst 10866 10867 10825 10876 10892
= 6682 6160
= 6681 1
* 6163 400
= 10896 1
* 51 400
+ 10898 10898
= 10899 1
+ 400 10898
= 10901 3031
spec 56 148 5750
refl 6171
law 10904
subst 10902 1511 148 10903 10905
+ 1 10898
= 10899 10907
refl 6168
law 10909
subst 10908 1511 148 10903 10910
subst 10900 6171 6123 10906 10911
spec 6185 148 6192
subst 10897 6168 6123 10912 10913
* 1 400
= 6681 10915
refl 5547
law 10917
subst 10916 753 6163 6212 10918
subst 10895 6165 6123 10914 10919
refl 5548
law 10921
subst 10894 5547 6123 10920 10922
subst 10824 6124 10825 10893 10923
subst 10824 10825 6112 10863 10924
subst 3289 5548 6112 10925 5750
mp 10146 10823 10926
spec 123 148 5750
mp 10142 10927 10928
mp 10138 10929 5750
* 6 726
s 10931
= 598 10932
imp 10933 89
all 10934
imp 10935 89
* 1 10932
+ 10937 148
= 908 10938
imp 10939 89
all 10940
imp 10941 89
imp 10942 89
imp 10936 10943
imp 10944 89
subst 10945 5548 6112 10925 5750
mp 10123 10930 10946
= 7 2521
imp 10948 89
all 10949
imp 10950 89
imp 10951 1051
= 10198 148
imp 10272 3950
imp 10954 89
imp 10955 89
imp 3842 10956
imp 10957 89
imp 10958 89
imp 10953 10959
imp 10960 89
imp 10961 89
all 10962
imp 10963 89
imp 10964 89
all 10965
imp 10966 89
imp 10967 89
all 10968
imp 10969 89
imp 10970 89
all 10971
imp 10972 89
imp 7589 10973
imp 10974 89
imp 10952 10975
imp 10976 89
+ 148 597
= 10978 5548
+ 400 599
= 10980 6682
= 9901 548
imp 10982 89
all 10983
imp 10984 89
imp 10985 212
= 2704 5330
imp 10987 89
all 10988
imp 10989 89
= 2709 5342
imp 9950 3348
imp 10992 89
imp 10993 89
imp 10991 10994
imp 10995 89
imp 10996 89
all 10997
imp 10998 89
imp 10999 89
all 11000
imp 11001 89
imp 11002 89
all 11003
imp 11004 89
imp 11005 89
all 11006
imp 11007 89
imp 10990 11008
imp 11009 89
imp 10986 11010
imp 11011 89
= 9901 2521
imp 11013 89
all 11014
imp 11015 89
imp 11016 212
= 4494 5330
imp 11018 89
all 11019
imp 11020 89
= 10198 5342
imp 9950 10275
imp 11023 89
imp 11024 89
imp 11022 11025
imp 11026 89
imp 11027 89
all 11028
imp 11029 89
imp 11030 89
all 11031
imp 11032 89
imp 11033 89
all 11034
imp 11035 89
imp 11036 89
all 11037
imp 11038 89
imp 11021 11039
imp 11040 89
imp 11017 11041
imp 11042 89
imp 11012 11043
imp 10981 11044
= 10885 5330
+ 6911 1
= 11047 555
imp 11048 89
all 11049
imp 11050 89
imp 11051 212
= 6547 6890
imp 11053 89
all 11054
imp 11055 89
+ 2357 133
* 753 2357
+ 11058 51
= 11057 11059
* 753 2711
+ 11061 51
= 190 11062
imp 11063 89
all 11064
imp 11065 89
imp 11066 2454
all 11067
all 11068
s 9842
* 11070 5
s 11071
= 2719 11072
imp 11073 89
all 11074
imp 11075 89
* 1 11072
+ 11077 400
= 17 11078
imp 11079 89
all 11080
imp 11081 89
imp 11082 89
imp 11076 11083
imp 11084 89
imp 11085 89
imp 11069 11086
imp 11087 89
imp 11088 89
imp 2430 11089
imp 11090 89
imp 11091 89
all 11092
imp 11093 89
imp 11094 89
all 11095
imp 11096 89
= 598 2723
imp 11098 89
all 11099
imp 11100 89
+ 2728 148
= 17 11102
imp 11103 89
all 11104
imp 11105 89
imp 11106 89
imp 11101 11107
imp 11108 89
imp 11109 89
imp 2718 11110
imp 11111 89
imp 11112 89
imp 2430 11113
imp 11114 89
imp 11115 89
all 11116
imp 11117 89
imp 11118 89
all 11119
imp 11120 89
imp 11121 3106
imp 11122 89
imp 11123 89
imp 11097 11124
imp 11125 89
imp 11126 89
imp 11060 11127
imp 11128 89
imp 11129 89
all 11130
imp 11131 89
imp 11132 89
all 11133
imp 11134 89
imp 11135 89
all 11136
imp 11137 89
imp 11138 89
all 11139
imp 11140 89
imp 11056 11141
imp 11142 89
imp 11052 11143
imp 11144 89
= 11047 17
imp 11146 89
all 11147
imp 11148 89
imp 11149 212
= 25 6890
imp 11151 89
all 11152
imp 11153 89
= 2317 11059
imp 11097 3397
imp 11156 89
imp 11157 89
imp 11155 11158
imp 11159 89
imp 11160 89
all 11161
imp 11162 89
imp 11163 89
all 11164
imp 11165 89
imp 11166 89
all 11167
imp 11168 89
imp 11169 89
all 11170
imp 11171 89
imp 11154 11172
imp 11173 89
imp 11150 11174
imp 11175 89
imp 11145 11176
imp 11046 11177
all 11178
= 18 6890
+ 8308 1
= 11181 133
imp 11182 89
all 11183
imp 11184 89
imp 11185 212
= 134 8273
imp 11187 89
all 11188
imp 11189 89
= 3161 5333
* 753 6603
+ 11192 51
= 190 11193
imp 11194 89
all 11195
imp 11196 89
imp 11197 2454
all 11198
all 11199
s 9913
* 11201 5
s 11202
= 2719 11203
imp 11204 89
all 11205
imp 11206 89
* 1 11203
+ 11208 400
= 17 11209
imp 11210 89
all 11211
imp 11212 89
imp 11213 89
imp 11207 11214
imp 11215 89
imp 11216 89
imp 11200 11217
imp 11218 89
imp 11219 89
imp 2430 11220
imp 11221 89
imp 11222 89
all 11223
imp 11224 89
imp 11225 89
all 11226
imp 11227 89
imp 11228 3227
imp 11229 89
imp 11230 89
imp 11191 11231
imp 11232 89
imp 11233 89
all 11234
imp 11235 89
imp 11236 89
all 11237
imp 11238 89
imp 11239 89
all 11240
imp 11241 89
imp 11242 89
all 11243
imp 11244 89
imp 11190 11245
imp 11246 89
imp 11186 11247
imp 11248 89
= 11181 17
imp 11250 89
all 11251
imp 11252 89
imp 11253 212
= 25 8273
imp 11255 89
all 11256
imp 11257 89
= 2317 5333
imp 11228 3397
imp 11260 89
imp 11261 89
imp 11259 11262
imp 11263 89
imp 11264 89
all 11265
imp 11266 89
imp 11267 89
all 11268
imp 11269 89
imp 11270 89
all 11271
imp 11272 89
imp 11273 89
all 11274
imp 11275 89
imp 11258 11276
imp 11277 89
imp 11254 11278
imp 11279 89
imp 11249 11280
imp 11180 11281
all 11282
all 11283
spec 4409 5548 5750
spec 11284 148 11285
spec 11179 597 11286
spec 11045 1 11287
= 10980 1
= 1 6682
subst 11290 5548 10825 10924 10922
= 10980 3031
refl 10978
law 11293
subst 11292 597 6223 10858 11294
subst 11289 10867 10825 10876 11295
subst 11289 10825 5548 11291 11296
mp 10979 11288 11297
mp 9898 11298 5750
subst 10977 5548 6112 10925 11299
mp 10108 10947 11300
mp 9988 10009 11301
= 149 148
imp 11303 89
all 11304
imp 11305 89
= 3031 400
imp 11307 89
all 11308
imp 11309 89
= 9993 1118
imp 11311 89
all 11312
imp 11313 89
imp 129 11314
imp 11310 11315
= 2704 548
imp 11317 89
all 11318
imp 11319 89
+ 7218 1
= 11321 1976
imp 11322 89
all 11323
imp 11324 89
imp 129 11325
imp 11320 11326
all 11327
= 6547 133
imp 11329 89
all 11330
imp 11331 89
* 555 17
+ 11333 1
= 11334 169
imp 11335 89
all 11336
imp 11337 89
imp 129 11338
imp 11332 11339
all 11340
all 11341
spec 178 133 5750
spec 11342 133 11343
spec 11328 1 11344
spec 11316 5 11345
spec 107 133 5750
mp 11306 11346 11347
imp 10985 1051
imp 2784 3950
imp 11350 89
imp 11351 89
imp 9950 11352
imp 11353 89
imp 11354 89
imp 10991 11355
imp 11356 89
imp 11357 89
all 11358
imp 11359 89
imp 11360 89
all 11361
imp 11362 89
imp 11363 89
all 11364
imp 11365 89
imp 11366 89
all 11367
imp 11368 89
imp 10990 11369
imp 11370 89
imp 11349 11371
imp 11372 89
imp 6834 129
imp 11373 11374
imp 11051 1051
imp 11121 3950
imp 11377 89
imp 11378 89
imp 11097 11379
imp 11380 89
imp 11381 89
imp 11060 11382
imp 11383 89
imp 11384 89
all 11385
imp 11386 89
imp 11387 89
all 11388
imp 11389 89
imp 11390 89
all 11391
imp 11392 89
imp 11393 89
all 11394
imp 11395 89
imp 11056 11396
imp 11397 89
imp 11376 11398
imp 11399 89
imp 6950 129
imp 11400 11401
all 11402
spec 5426 148 5750
spec 11403 1 11404
spec 11375 5 11405
imp 7781 1051
= 2704 5
imp 11408 89
all 11409
imp 11410 89
= 2709 148
imp 3842 11352
imp 11413 89
imp 11414 89
imp 11412 11415
imp 11416 89
imp 11417 89
all 11418
imp 11419 89
imp 11420 89
all 11421
imp 11422 89
imp 11423 89
all 11424
imp 11425 89
imp 11426 89
all 11427
imp 11428 89
imp 11411 11429
imp 11430 89
imp 11407 11431
imp 11432 89
subst 11433 5548 5548 10922 5750
mp 9898 11406 11434
mp 8924 11435 5750
mp 225 11348 11436
mp 9984 11302 11437
mp 9980 5750 11438
intro 11439
gen 11440
mp 9900 9976 11441
intro 11442
dne 11443
intro 11444
intro 11445
intro 11446
intro 11447
intro 11448
gen 11449
gen 11450
gen 11451
gen 11452
gen 11453
gen 11454
gen 11455
mp 5610 9830 11456
intro 11457
= 190 6889
imp 11459 89
all 11460
imp 11461 89
imp 11462 5104
all 11463
all 11464
s 6681
* 11466 5
s 11467
= 701 11468
imp 11469 89
all 11470
imp 11471 89
* 1 11468
+ 11473 133
= 17 11474
imp 11475 89
all 11476
imp 11477 89
imp 11478 89
imp 11472 11479
imp 11480 89
imp 11481 89
imp 11465 11482
imp 11483 89
imp 11484 89
imp 2430 11485
imp 11486 89
imp 11487 89
all 11488
imp 11489 89
imp 11490 89
all 11491
imp 11492 89
= 7824 148
imp 11494 89
all 11495
imp 11496 89
imp 11497 1031
= 149 5548
imp 11499 89
all 11500
imp 11501 89
= 3042 6890
= 190 9922
imp 11504 89
all 11505
imp 11506 89
imp 11507 2454
all 11508
all 11509
s 11059
* 11511 5
s 11512
= 2719 11513
imp 11514 89
all 11515
imp 11516 89
* 1 11513
+ 11518 400
= 17 11519
imp 11520 89
all 11521
imp 11522 89
imp 11523 89
imp 11517 11524
imp 11525 89
imp 11526 89
imp 11510 11527
imp 11528 89
imp 11529 89
imp 2430 11530
imp 11531 89
imp 11532 89
all 11533
imp 11534 89
imp 11535 89
all 11536
imp 11537 89
imp 11538 4689
imp 11539 89
imp 11540 89
imp 11503 11541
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
imp 11552 89
all 11553
imp 11554 89
imp 11502 11555
imp 11556 89
imp 11498 11557
imp 11558 89
= 190 8272
imp 11560 89
all 11561
imp 11562 89
imp 11563 5104
all 11564
all 11565
s 5329
* 11567 5
s 11568
= 701 11569
imp 11570 89
all 11571
imp 11572 89
* 1 11569
+ 11574 133
= 17 11575
imp 11576 89
all 11577
imp 11578 89
imp 11579 89
imp 11573 11580
imp 11581 89
imp 11582 89
imp 11566 11583
imp 11584 89
imp 11585 89
imp 2430 11586
imp 11587 89
imp 11588 89
all 11589
imp 11590 89
imp 11591 89
all 11592
imp 11593 89
imp 11594 142
imp 11559 11595
imp 9834 1051
imp 4549 3950
imp 11598 89
imp 11599 89
imp 9877 11600
imp 11601 89
imp 11602 89
imp 9840 11603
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
imp 11614 89
all 11615
imp 11616 89
imp 9839 11617
imp 11618 89
imp 11597 11619
imp 11620 89
= 190 5341
imp 11622 89
all 11623
imp 11624 89
imp 11625 5104
all 11626
all 11627
s 6889
* 11629 5
s 11630
= 701 11631
imp 11632 89
all 11633
imp 11634 89
* 1 11631
+ 11636 133
= 17 11637
imp 11638 89
all 11639
imp 11640 89
imp 11641 89
imp 11635 11642
imp 11643 89
imp 11644 89
imp 11628 11645
imp 11646 89
imp 11647 89
imp 2430 11648
imp 11649 89
imp 11650 89
all 11651
imp 11652 89
imp 11653 89
all 11654
imp 11655 89
imp 11656 129
imp 11621 11657
all 11658
= 9901 133
imp 11660 89
all 11661
imp 11662 89
imp 11663 1051
= 134 5330
imp 11665 89
all 11666
imp 11667 89
= 3161 5342
imp 9950 4160
imp 11670 89
imp 11671 89
imp 11669 11672
imp 11673 89
imp 11674 89
all 11675
imp 11676 89
imp 11677 89
all 11678
imp 11679 89
imp 11680 89
all 11681
imp 11682 89
imp 11683 89
all 11684
imp 11685 89
imp 11668 11686
imp 11687 89
imp 11664 11688
imp 11689 89
= 190 11058
imp 11691 89
all 11692
imp 11693 89
imp 11694 5104
all 11695
all 11696
s 8272
* 11698 5
s 11699
= 701 11700
imp 11701 89
all 11702
imp 11703 89
* 1 11700
+ 11705 133
= 17 11706
imp 11707 89
all 11708
imp 11709 89
imp 11710 89
imp 11704 11711
imp 11712 89
imp 11713 89
imp 11697 11714
imp 11715 89
imp 11716 89
imp 2430 11717
imp 11718 89
imp 11719 89
all 11720
imp 11721 89
imp 11722 89
all 11723
imp 11724 89
imp 11725 129
imp 11690 11726
all 11727
all 11728
spec 5198 5626 5750
spec 11729 17 11730
spec 11659 5 11731
spec 11596 1 11732
mp 5391 11733 5750
imp 5598 11594
= 190 5329
imp 11736 89
all 11737
imp 11738 89
imp 11739 5104
all 11740
all 11741
s 5547
* 11743 5
s 11744
= 701 11745
imp 11746 89
all 11747
imp 11748 89
* 1 11745
+ 11750 133
= 17 11751
imp 11752 89
all 11753
imp 11754 89
imp 11755 89
imp 11749 11756
imp 11757 89
imp 11758 89
imp 11742 11759
imp 11760 89
imp 11761 89
imp 2430 11762
imp 11763 89
imp 11764 89
all 11765
imp 11766 89
imp 11767 89
all 11768
imp 11769 89
imp 5899 11770
all 11771
imp 5281 5104
all 11773
all 11774
= 9694 5289
imp 11776 89
all 11777
imp 11778 89
+ 5294 5392
= 17 11780
imp 11781 89
all 11782
imp 11783 89
imp 11784 89
imp 11779 11785
imp 11786 89
imp 11787 89
imp 11775 11788
imp 11789 89
imp 11790 89
imp 2430 11791
imp 11792 89
imp 11793 89
all 11794
imp 11795 89
imp 11796 89
all 11797
imp 11798 89
imp 11775 8971
imp 11800 89
imp 11801 89
imp 2430 11802
imp 11803 89
imp 11804 89
all 11805
imp 11806 89
imp 11807 89
all 11808
imp 11809 89
imp 3518 11770
all 11811
all 11812
imp 11810 11813
imp 719 5104
all 11815
all 11816
imp 11817 2509
imp 11818 89
imp 11819 89
imp 2430 11820
imp 11821 89
imp 11822 89
all 11823
imp 11824 89
imp 11825 89
all 11826
imp 11827 89
imp 5204 5104
all 11829
all 11830
imp 11831 5225
imp 11832 89
imp 11833 89
imp 2430 11834
imp 11835 89
imp 11836 89
all 11837
imp 11838 89
imp 11839 89
all 11840
imp 11841 89
imp 3518 11842
all 11843
all 11844
imp 11828 11845
all 11846
spec 5242 753 5750
spec 11847 753 11848
spec 11814 5392 11849
* 753 753
= 11851 1
* 6163 6163
= 11853 1
+ 9517 9517
= 11855 1
+ 6163 9517
= 11857 8613
refl 11857
law 11859
subst 11858 9517 6163 9537 11860
= 11855 9541
refl 11855
law 11863
subst 11862 9517 6163 9537 11864
subst 11856 11857 9755 11861 11865
spec 6185 6163 6192
subst 11854 11855 9755 11866 11867
subst 11854 9755 8605 9756 11868
* 6163 753
= 11870 6183
refl 11870
law 11872
subst 11871 753 6163 6212 11873
* 1 753
= 11851 11875
refl 11851
law 11877
subst 11876 753 6163 6212 11878
subst 11852 11870 11853 11874 11879
subst 11852 11853 8605 11869 11880
subst 11852 8605 5392 8673 11881
spec 5314 753 5750
subst 11810 11851 5392 11882 11883
mp 11799 11850 11884
spec 11772 17 11885
spec 11735 1 11886
mp 5422 11887 5750
mp 11493 11734 11888
intro 11889
intro 11890
gen 11891
gen 11892
gen 11893
mp 5427 11458 11894
intro 11895
imp 5247 3573
all 11897
all 11898
imp 11899 5265
imp 11900 89
imp 11901 89
imp 2430 11902
imp 11903 89
imp 11904 89
all 11905
imp 11906 89
imp 11907 89
all 11908
imp 11909 89
imp 5281 3573
all 11911
all 11912
* 133 148
s 11914
+ 11915 1
= 11916 5289
imp 11917 89
all 11918
imp 11919 89
+ 5294 11914
= 17 11921
imp 11922 89
all 11923
imp 11924 89
imp 11925 89
imp 11920 11926
imp 11927 89
imp 11928 89
imp 11913 11929
imp 11930 89
imp 11931 89
imp 2430 11932
imp 11933 89
imp 11934 89
all 11935
imp 11936 89
imp 11937 89
all 11938
imp 11939 89
imp 11910 11940
spec 3551 1 5750
spec 3550 51 11942
spec 11941 1 11943
spec 5276 1 5750
mp 5276 11944 11945
gen 11946
mp 5315 11896 11947
intro 11948
spec 56 1 5750
= 11916 5251
imp 11951 89
all 11952
imp 11953 89
+ 5256 11914
= 17 11955
imp 11956 89
all 11957
imp 11958 89
imp 11959 89
imp 11954 11960
imp 11961 89
imp 11962 89
imp 11899 11963
imp 11964 89
imp 11965 89
imp 2430 11966
imp 11967 89
imp 11968 89
all 11969
imp 11970 89
imp 11971 89
all 11972
imp 11973 89
imp 3587 11974
spec 3550 0 11942
spec 11975 51 11976
spec 3487 1 5750
mp 3487 11977 11978
subst 11910 55 1 11950 11979
gen 11980
mp 5277 11949 11981
intro 11982
* 726 2521
= 190 11984
imp 11985 89
all 11986
imp 11987 89
imp 11988 3676
all 11989
all 11990
* 548 597
s 11992
* 11993 5
s 11994
= 701 11995
imp 11996 89
all 11997
imp 11998 89
* 1 11995
+ 12000 133
= 17 12001
imp 12002 89
all 12003
imp 12004 89
imp 12005 89
imp 11999 12006
imp 12007 89
imp 12008 89
imp 11991 12009
imp 12010 89
imp 12011 89
imp 2430 12012
imp 12013 89
imp 12014 89
all 12015
imp 12016 89
imp 12017 89
all 12018
imp 12019 89
imp 3601 12020
all 12021
imp 5238 12022
all 12023
* 555 0
= 190 12025
imp 12026 89
all 12027
imp 12028 89
imp 12029 3617
all 12030
all 12031
* 400 0
s 12033
* 12034 5
s 12035
= 701 12036
imp 12037 89
all 12038
imp 12039 89
* 1 12036
+ 12041 133
= 17 12042
imp 12043 89
all 12044
imp 12045 89
imp 12046 89
imp 12040 12047
imp 12048 89
imp 12049 89
imp 12032 12050
imp 12051 89
imp 12052 89
imp 2430 12053
imp 12054 89
imp 12055 89
all 12056
imp 12057 89
imp 12058 89
all 12059
imp 12060 89
imp 3587 12061
all 12062
ind 5238
* 726 0
= 190 12065
imp 12066 89
all 12067
imp 12068 89
imp 12069 3676
all 12070
all 12071
* 548 0
s 12073
* 12074 5
s 12075
= 701 12076
imp 12077 89
all 12078
imp 12079 89
* 1 12076
+ 12081 133
= 17 12082
imp 12083 89
all 12084
imp 12085 89
imp 12086 89
imp 12080 12087
imp 12088 89
imp 12089 89
imp 12072 12090
imp 12091 89
imp 12092 89
imp 2430 12093
imp 12094 89
imp 12095 89
all 12096
imp 12097 89
imp 12098 89
all 12099
imp 12100 89
imp 2434 3504
all 12102
all 12103
imp 12104 2579
imp 12105 89
imp 12106 89
imp 2430 12107
imp 12108 89
imp 12109 89
all 12110
imp 12111 89
imp 12112 89
all 12113
imp 12114 89
imp 12115 763
spec 3589 5 5750
spec 12116 1 12117
mp 3587 12118 5750
subst 776 1 51 12119 9621
imp 547 3676
all 12121
all 12122
imp 12123 5006
imp 12124 89
imp 12125 89
imp 2430 12126
imp 12127 89
imp 12128 89
all 12129
imp 12130 89
imp 12131 89
all 12132
imp 12133 89
* 17 0
* 133 0
= 1 12136
mul0 17
law 12138
refl 12135
law 12140
subst 12137 12135 0 12139 12141
spec 3487 133 5750
subst 12134 0 12135 12142 12143
subst 12101 51 1 12120 12144
intro 12145
gen 12146
mp 12063 12064 12147
imp 2788 3676
all 12149
all 12150
imp 12151 2807
imp 12152 89
imp 12153 89
imp 2430 12154
imp 12155 89
imp 12156 89
all 12157
imp 12158 89
imp 12159 89
all 12160
imp 12161 89
= 5 6195
imp 12163 89
imp 12162 12164
imp 12165 89
imp 12166 89
all 12167
imp 12168 89
imp 4940 12169
imp 2525 3676
all 12171
all 12172
imp 12173 2605
imp 12174 89
imp 12175 89
imp 2430 12176
imp 12177 89
imp 12178 89
all 12179
imp 12180 89
imp 12181 89
all 12182
imp 12183 89
* 5 2357
s 12185
+ 12186 1
= 12187 2440
imp 12188 89
all 12189
imp 12190 89
+ 2445 12185
= 148 12192
imp 12193 89
all 12194
imp 12195 89
imp 12196 89
imp 12191 12197
imp 12198 89
imp 361 12199
imp 2620 12200
all 12201
all 12202
imp 12203 2639
imp 12204 89
imp 12205 89
imp 2430 12206
imp 12207 89
imp 12208 89
all 12209
imp 12210 89
imp 12211 89
all 12212
imp 12213 89
= 5 10915
imp 12215 89
imp 12214 12216
imp 12217 89
imp 12218 89
all 12219
imp 12220 89
imp 12184 12221
all 12222
spec 3642 17 5750
spec 12223 5 12224
spec 12170 1 12225
mp 3601 12226 5750
* 908 2697
= 190 12228
imp 12229 89
all 12230
imp 12231 89
imp 12232 12200
all 12233
all 12234
* 555 599
s 12236
* 12237 5
s 12238
= 598 12239
imp 12240 89
all 12241
imp 12242 89
* 1 12239
+ 12244 148
= 17 12245
imp 12246 89
all 12247
imp 12248 89
imp 12249 89
imp 12243 12250
imp 12251 89
imp 12252 89
imp 12235 12253
imp 12254 89
imp 12255 89
imp 2430 12256
imp 12257 89
imp 12258 89
all 12259
imp 12260 89
imp 12261 89
all 12262
imp 12263 89
* 2357 2892
= 190 12265
imp 12266 89
all 12267
imp 12268 89
* 5 2285
s 12270
+ 12271 1
= 12272 2440
imp 12273 89
all 12274
imp 12275 89
+ 2445 12270
= 148 12277
imp 12278 89
all 12279
imp 12280 89
imp 12281 89
imp 12276 12282
imp 12283 89
imp 361 12284
imp 12269 12285
all 12286
all 12287
s 11984
* 12289 5
s 12290
= 701 12291
imp 12292 89
all 12293
imp 12294 89
* 1 12291
+ 12296 133
= 17 12297
imp 12298 89
all 12299
imp 12300 89
imp 12301 89
imp 12295 12302
imp 12303 89
imp 12304 89
imp 12288 12305
imp 12306 89
imp 12307 89
imp 2430 12308
imp 12309 89
imp 12310 89
all 12311
imp 12312 89
imp 12313 89
all 12314
imp 12315 89
subst 986 5 3632 5750 8857
imp 547 12285
all 12318
all 12319
* 148 555
s 12321
+ 12322 1
= 12323 4992
imp 12324 89
all 12325
imp 12326 89
+ 4997 12321
= 17 12328
imp 12329 89
all 12330
imp 12331 89
imp 12332 89
imp 12327 12333
imp 12334 89
imp 12335 89
imp 12320 12336
imp 12337 89
imp 12338 89
imp 2430 12339
imp 12340 89
imp 12341 89
all 12342
imp 12343 89
imp 12344 89
all 12345
imp 12346 89
+ 167 148
* 148 189
+ 3694 400
= 12350 1
+ 1379 148
* 400 319
= 1 12353
= 12353 1
* 148 7991
* 400 6126
= 12357 1
+ 148 1379
spec 10838 1379 10839
* 148 51
+ 12361 167
* 400 51
+ 12363 3694
= 12364 1
+ 148 167
+ 400 3694
= 12367 3031
= 1120 10915
spec 66 148 5750
spec 12369 17 12370
refl 12366
law 12372
subst 12368 167 1379 12371 12373
+ 1 3694
= 12364 12375
spec 53 148 5750
refl 12362
law 12378
subst 12376 12361 148 12377 12379
subst 12365 12366 12359 12374 12380
* 400 252
+ 12363 1120
= 12382 12383
* 548 8
+ 1976 1978
= 12385 12386
all 12387
spec 74 148 5750
spec 12388 51 12389
spec 12384 17 12390
subst 12358 12362 12359 12381 12391
subst 12358 12359 12352 12360 12392
= 12353 1120
refl 12349
law 12395
subst 12394 189 7991 8173 12396
subst 12355 12356 12352 12393 12397
subst 12354 12349 12352 12398 12396
= 12350 10835
refl 12348
law 12401
subst 12400 167 1379 12371 12402
subst 12351 12352 12349 12399 12403
imp 3735 12200
all 12405
all 12406
= 4494 3740
imp 12408 89
all 12409
imp 12410 89
+ 3745 548
= 17 12412
imp 12413 89
all 12414
imp 12415 89
imp 12416 89
imp 12411 12417
imp 12418 89
imp 12419 89
imp 12407 12420
imp 12421 89
imp 12422 89
imp 2430 12423
imp 12424 89
imp 12425 89
all 12426
imp 12427 89
imp 12428 89
all 12429
imp 12430 89
imp 2888 12285
all 12432
all 12433
imp 12434 6823
imp 12435 89
imp 12436 89
imp 2430 12437
imp 12438 89
imp 12439 89
all 12440
imp 12441 89
imp 12442 89
all 12443
imp 12444 89
* 2357 726
+ 12446 2357
= 190 12447
imp 12448 89
all 12449
imp 12450 89
imp 12451 12285
all 12452
all 12453
+ 5200 726
s 12455
* 12456 5
s 12457
= 5916 12458
imp 12459 89
all 12460
imp 12461 89
* 1 12458
+ 12463 1243
= 17 12464
imp 12465 89
all 12466
imp 12467 89
imp 12468 89
imp 12462 12469
imp 12470 89
imp 12471 89
imp 12454 12472
imp 12473 89
imp 12474 89
imp 2430 12475
imp 12476 89
imp 12477 89
all 12478
imp 12479 89
imp 12480 89
all 12481
imp 12482 89
imp 12445 12483
* 5 2292
s 12485
+ 12486 1
= 12487 2440
imp 12488 89
all 12489
imp 12490 89
+ 2445 12485
= 148 12492
imp 12493 89
all 12494
imp 12495 89
imp 12496 89
imp 12491 12497
imp 12498 89
imp 361 12499
imp 719 12500
all 12501
all 12502
imp 12503 2509
imp 12504 89
imp 12505 89
imp 2430 12506
imp 12507 89
imp 12508 89
all 12509
imp 12510 89
imp 12511 89
all 12512
imp 12513 89
* 2285 908
+ 12515 548
= 190 12516
imp 12517 89
all 12518
imp 12519 89
imp 12520 12500
all 12521
all 12522
* 908 555
+ 12524 148
s 12525
* 12526 5
s 12527
= 3696 12528
imp 12529 89
all 12530
imp 12531 89
* 1 12528
+ 12533 3694
= 17 12534
imp 12535 89
all 12536
imp 12537 89
imp 12538 89
imp 12532 12539
imp 12540 89
imp 12541 89
imp 12523 12542
imp 12543 89
imp 12544 89
imp 2430 12545
imp 12546 89
imp 12547 89
all 12548
imp 12549 89
imp 12550 89
all 12551
imp 12552 89
imp 12514 12553
all 12554
= 190 12524
imp 12556 89
all 12557
imp 12558 89
imp 12559 12200
all 12560
all 12561
* 555 400
s 12563
* 12564 5
s 12565
= 701 12566
imp 12567 89
all 12568
imp 12569 89
* 1 12566
+ 12571 133
= 17 12572
imp 12573 89
all 12574
imp 12575 89
imp 12576 89
imp 12570 12577
imp 12578 89
imp 12579 89
imp 12562 12580
imp 12581 89
imp 12582 89
imp 2430 12583
imp 12584 89
imp 12585 89
all 12586
imp 12587 89
imp 12588 89
all 12589
imp 12590 89
= 190 12446
imp 12592 89
all 12593
imp 12594 89
imp 12595 12285
all 12596
all 12597
s 5200
* 12599 5
s 12600
= 701 12601
imp 12602 89
all 12603
imp 12604 89
* 1 12601
+ 12606 133
= 17 12607
imp 12608 89
all 12609
imp 12610 89
imp 12611 89
imp 12605 12612
imp 12613 89
imp 12614 89
imp 12598 12615
imp 12616 89
imp 12617 89
imp 2430 12618
imp 12619 89
imp 12620 89
all 12621
imp 12622 89
imp 12623 89
all 12624
imp 12625 89
* 5 2720
s 12627
+ 12628 1
= 12629 2440
imp 12630 89
all 12631
imp 12632 89
+ 2445 12627
= 148 12634
imp 12635 89
all 12636
imp 12637 89
imp 12638 89
imp 12633 12639
imp 12640 89
imp 361 12641
imp 719 12642
all 12643
all 12644
imp 12645 2509
imp 12646 89
imp 12647 89
imp 2430 12648
imp 12649 89
imp 12650 89
all 12651
imp 12652 89
imp 12653 89
all 12654
imp 12655 89
* 2292 2357
+ 12657 548
= 190 12658
imp 12659 89
all 12660
imp 12661 89
imp 12662 12642
all 12663
all 12664
+ 12446 148
s 12666
* 12667 5
s 12668
= 3696 12669
imp 12670 89
all 12671
imp 12672 89
* 1 12669
+ 12674 3694
= 17 12675
imp 12676 89
all 12677
imp 12678 89
imp 12679 89
imp 12673 12680
imp 12681 89
imp 12682 89
imp 12665 12683
imp 12684 89
imp 12685 89
imp 2430 12686
imp 12687 89
imp 12688 89
all 12689
imp 12690 89
imp 12691 89
all 12692
imp 12693 89
imp 12656 12694
all 12695
all 12696
imp 12626 12697
* 5 2749
s 12699
+ 12700 1
= 12701 2440
imp 12702 89
all 12703
imp 12704 89
+ 2445 12699
= 148 12706
imp 12707 89
all 12708
imp 12709 89
imp 12710 89
imp 12705 12711
imp 12712 89
imp 361 12713
imp 719 12714
all 12715
all 12716
imp 12717 2509
imp 12718 89
imp 12719 89
imp 2430 12720
imp 12721 89
imp 12722 89
all 12723
imp 12724 89
imp 12725 89
all 12726
imp 12727 89
imp 2942 12714
all 12729
all 12730
imp 12731 3709
imp 12732 89
imp 12733 89
imp 2430 12734
imp 12735 89
imp 12736 89
all 12737
imp 12738 89
imp 12739 89
all 12740
imp 12741 89
imp 12728 12742
all 12743
all 12744
imp 12514 12745
all 12746
spec 3726 400 5750
spec 12747 167 12748
spec 12698 1 12749
imp 12162 12626
spec 12751 1 5750
mp 3631 12752 5750
mp 12591 12750 12753
spec 12555 148 12754
spec 12484 133 12755
mp 12431 12756 5750
subst 12347 12348 12349 12404 12757
subst 12316 3632 5 12317 12758
intro 12759
mp 3633 5750 5750
intro 12761
intro 12762
mp 3635 5750 12763
intro 12764
dne 12765
mp 3633 12760 12766
intro 12767
mp 3631 5750 5750
intro 12769
intro 12770
mp 3635 5750 12771
intro 12772
dne 12773
mp 3631 12768 12774
intro 12775
mp 3636 12776 5750
mp 12264 5750 12777
intro 12778
gen 12779
mp 3638 12227 12780
intro 12781
dne 12782
intro 12783
gen 12784
intro 12785
gen 12786
mp 12024 12148 12787
intro 12788
gen 12789
gen 12790
gen 12791
mp 5243 11983 12792
intro 12793
= 4042 148
imp 12795 89
all 12796
imp 12797 89
imp 12798 1031
= 149 599
imp 12800 89
all 12801
imp 12802 89
= 3042 2892
imp 4083 4689
imp 12805 89
imp 12806 89
imp 12804 12807
imp 12808 89
imp 12809 89
all 12810
imp 12811 89
imp 12812 89
all 12813
imp 12814 89
imp 12815 89
all 12816
imp 12817 89
imp 12818 89
all 12819
imp 12820 89
imp 12803 12821
imp 12822 89
imp 12799 12823
imp 12824 89
imp 3735 5104
all 12826
all 12827
imp 12828 6275
imp 12829 89
imp 12830 89
imp 2430 12831
imp 12832 89
imp 12833 89
all 12834
imp 12835 89
imp 12836 89
all 12837
imp 12838 89
imp 12839 142
imp 12825 12840
= 7354 400
imp 12842 89
all 12843
imp 12844 89
imp 12845 1051
= 3031 2521
imp 12847 89
all 12848
imp 12849 89
= 4500 2857
= 2719 10247
imp 12852 89
all 12853
imp 12854 89
+ 10252 400
= 17 12856
imp 12857 89
all 12858
imp 12859 89
imp 12860 89
imp 12855 12861
imp 12862 89
imp 12863 89
imp 10244 12864
imp 12865 89
imp 12866 89
imp 2430 12867
imp 12868 89
imp 12869 89
all 12870
imp 12871 89
imp 12872 89
all 12873
imp 12874 89
imp 12875 11600
imp 12876 89
imp 12877 89
imp 12851 12878
imp 12879 89
imp 12880 89
all 12881
imp 12882 89
imp 12883 89
all 12884
imp 12885 89
imp 12886 89
all 12887
imp 12888 89
imp 12889 89
all 12890
imp 12891 89
imp 12850 12892
imp 12893 89
imp 12846 12894
imp 12895 89
imp 2888 5104
all 12897
all 12898
imp 12899 6823
imp 12900 89
imp 12901 89
imp 2430 12902
imp 12903 89
imp 12904 89
all 12905
imp 12906 89
imp 12907 89
all 12908
imp 12909 89
imp 12910 129
imp 12896 12911
all 12912
+ 6409 1
= 12914 133
imp 12915 89
all 12916
imp 12917 89
imp 12918 1051
= 134 2697
imp 12920 89
all 12921
imp 12922 89
= 3161 3075
= 2719 10404
imp 12925 89
all 12926
imp 12927 89
+ 10409 400
= 17 12929
imp 12930 89
all 12931
imp 12932 89
imp 12933 89
imp 12928 12934
imp 12935 89
imp 12936 89
imp 10401 12937
imp 12938 89
imp 12939 89
imp 2430 12940
imp 12941 89
imp 12942 89
all 12943
imp 12944 89
imp 12945 89
all 12946
imp 12947 89
imp 12948 4160
imp 12949 89
imp 12950 89
imp 12924 12951
imp 12952 89
imp 12953 89
all 12954
imp 12955 89
imp 12956 89
all 12957
imp 12958 89
imp 12959 89
all 12960
imp 12961 89
imp 12962 89
all 12963
imp 12964 89
imp 12923 12965
imp 12966 89
imp 12919 12967
imp 12968 89
imp 2853 5104
all 12970
all 12971
imp 12972 6939
imp 12973 89
imp 12974 89
imp 2430 12975
imp 12976 89
imp 12977 89
all 12978
imp 12979 89
imp 12980 89
all 12981
imp 12982 89
imp 12983 129
imp 12969 12984
all 12985
all 12986
spec 5123 133 5750
spec 12987 17 12988
spec 12913 5 12989
spec 12841 1 12990
imp 1215 1031
= 3042 148
imp 3842 4689
imp 12994 89
imp 12995 89
imp 12993 12996
imp 12997 89
imp 12998 89
all 12999
imp 13000 89
imp 13001 89
all 13002
imp 13003 89
imp 13004 89
all 13005
imp 13006 89
imp 13007 89
all 13008
imp 13009 89
imp 671 13010
imp 13011 89
imp 12992 13012
imp 13013 89
refl 319
law 13015
subst 1480 319 6126 6253 13016
subst 6236 6126 319 13017 6145
subst 13014 6138 319 13018 5750
mp 5088 12991 13019
mp 5118 13020 5750
intro 13021
intro 13022
gen 13023
gen 13024
gen 13025
gen 13026
mp 5199 12794 13027
intro 13028
s 2532
+ 13030 1
= 13031 133
imp 13032 89
all 13033
imp 13034 89
imp 13035 1051
= 134 2532
imp 13037 89
all 13038
imp 13039 89
= 3161 6409
= 190 10245
imp 13042 89
all 13043
imp 13044 89
imp 13045 2454
all 13046
all 13047
s 3989
* 13049 5
s 13050
= 2719 13051
imp 13052 89
all 13053
imp 13054 89
* 1 13051
+ 13056 400
= 17 13057
imp 13058 89
all 13059
imp 13060 89
imp 13061 89
imp 13055 13062
imp 13063 89
imp 13064 89
imp 13048 13065
imp 13066 89
imp 13067 89
imp 2430 13068
imp 13069 89
imp 13070 89
all 13071
imp 13072 89
imp 13073 89
all 13074
imp 13075 89
imp 13076 4160
imp 13077 89
imp 13078 89
imp 13041 13079
imp 13080 89
imp 13081 89
all 13082
imp 13083 89
imp 13084 89
all 13085
imp 13086 89
imp 13087 89
all 13088
imp 13089 89
imp 13090 89
all 13091
imp 13092 89
imp 13040 13093
imp 13094 89
imp 13036 13095
imp 13096 89
imp 6370 5104
all 13098
all 13099
= 701 6376
imp 13101 89
all 13102
imp 13103 89
+ 6381 133
= 17 13105
imp 13106 89
all 13107
imp 13108 89
imp 13109 89
imp 13104 13110
imp 13111 89
imp 13112 89
imp 13100 13113
imp 13114 89
imp 13115 89
imp 2430 13116
imp 13117 89
imp 13118 89
all 13119
imp 13120 89
imp 13121 89
all 13122
imp 13123 89
imp 13124 129
imp 13097 13125
all 13126
all 13127
all 13128
imp 5123 13129
all 13130
imp 1449 1051
= 134 51
imp 13133 89
all 13134
imp 13135 89
= 3161 51
imp 5247 2454
all 13138
all 13139
= 2719 5251
imp 13141 89
all 13142
imp 13143 89
+ 5256 400
= 17 13145
imp 13146 89
all 13147
imp 13148 89
imp 13149 89
imp 13144 13150
imp 13151 89
imp 13152 89
imp 13140 13153
imp 13154 89
imp 13155 89
imp 2430 13156
imp 13157 89
imp 13158 89
all 13159
imp 13160 89
imp 13161 89
all 13162
imp 13163 89
imp 13164 4160
imp 13165 89
imp 13166 89
imp 13137 13167
imp 13168 89
imp 13169 89
all 13170
imp 13171 89
imp 13172 89
all 13173
imp 13174 89
imp 13175 89
all 13176
imp 13177 89
imp 13178 89
all 13179
imp 13180 89
imp 13136 13181
imp 13182 89
imp 13132 13183
imp 13184 89
imp 2434 5104
all 13186
all 13187
imp 13188 2579
imp 13189 89
imp 13190 89
imp 2430 13191
imp 13192 89
imp 13193 89
all 13194
imp 13195 89
imp 13196 89
all 13197
imp 13198 89
imp 13199 129
imp 13185 13200
all 13201
all 13202
all 13203
ind 5123
= 25 51
imp 13206 89
all 13207
imp 13208 89
imp 265 142
imp 13136 13210
imp 129 671
imp 3041 13212
all 13213
spec 146 5 5750
spec 13214 51 13215
spec 13211 1 13216
imp 2620 4988
all 13218
all 13219
= 754 2625
imp 13221 89
all 13222
imp 13223 89
+ 2630 51
= 17 13225
imp 13226 89
all 13227
imp 13228 89
imp 13229 89
imp 13224 13230
imp 13231 89
imp 13232 89
imp 13220 13233
imp 13234 89
imp 13235 89
imp 2430 13236
imp 13237 89
imp 13238 89
all 13239
imp 13240 89
imp 13241 89
all 13242
imp 13243 89
= 754 148
imp 13245 89
all 13246
imp 13247 89
imp 13248 1031
= 149 51
imp 13250 89
all 13251
imp 13252 89
= 3042 51
imp 13164 4689
imp 13255 89
imp 13256 89
imp 13254 13257
imp 13258 89
imp 13259 89
all 13260
imp 13261 89
imp 13262 89
all 13263
imp 13264 89
imp 13265 89
all 13266
imp 13267 89
imp 13268 89
all 13269
imp 13270 89
imp 13253 13271
imp 13272 89
imp 13249 13273
imp 13274 89
imp 2788 4988
all 13276
all 13277
imp 13278 2807
imp 13279 89
imp 13280 89
imp 2430 13281
imp 13282 89
imp 13283 89
all 13284
imp 13285 89
imp 13286 89
all 13287
imp 13288 89
imp 13289 142
imp 13275 13290
imp 3019 1051
= 3031 51
imp 13293 89
all 13294
imp 13295 89
= 4500 51
imp 13164 11600
imp 13298 89
imp 13299 89
imp 13297 13300
imp 13301 89
imp 13302 89
all 13303
imp 13304 89
imp 13305 89
all 13306
imp 13307 89
imp 13308 89
all 13309
imp 13310 89
imp 13311 89
all 13312
imp 13313 89
imp 13296 13314
imp 13315 89
imp 13292 13316
imp 13317 89
imp 3735 4988
all 13319
all 13320
imp 13321 6275
imp 13322 89
imp 13323 89
imp 2430 13324
imp 13325 89
imp 13326 89
all 13327
imp 13328 89
imp 13329 89
all 13330
imp 13331 89
imp 13332 129
imp 13318 13333
all 13334
imp 13220 2639
imp 13336 89
imp 13337 89
imp 2430 13338
imp 13339 89
imp 13340 89
all 13341
imp 13342 89
imp 13343 89
all 13344
imp 13345 89
imp 13346 129
imp 13185 13347
all 13348
all 13349
spec 4971 51 5750
spec 13350 17 13351
spec 13335 5 13352
spec 13291 51 13353
mp 13185 13354 5750
spec 5017 17 5750
mp 13244 13355 13356
mp 13209 13217 13357
= 51 1
imp 13359 265
spec 131 51 5750
spec 13360 1 13361
imp 13199 763
spec 3589 753 5750
spec 13363 1 13364
mp 13199 13365 5750
subst 776 1 51 13366 9621
mp 13359 13362 13367
mp 265 13358 13368
intro 13369
intro 13370
gen 13371
gen 13372
gen 13373
mp 13204 13205 13374
= 5 11875
imp 13376 89
imp 12839 13377
imp 13378 89
imp 13379 89
all 13380
imp 6405 5104
all 13382
all 13383
imp 13384 6425
imp 13385 89
imp 13386 89
imp 2430 13387
imp 13388 89
imp 13389 89
all 13390
imp 13391 89
imp 13392 89
all 13393
imp 13394 89
imp 12910 13377
imp 13396 89
imp 13397 89
all 13398
imp 13399 89
imp 13395 13400
imp 2525 5104
all 13402
all 13403
imp 13404 2605
imp 13405 89
imp 13406 89
imp 2430 13407
imp 13408 89
imp 13409 89
all 13410
imp 13411 89
imp 13412 89
all 13413
imp 13414 89
imp 2620 5104
all 13416
all 13417
imp 13418 2639
imp 13419 89
imp 13420 89
imp 2430 13421
imp 13422 89
imp 13423 89
all 13424
imp 13425 89
imp 13426 89
all 13427
imp 13428 89
imp 13429 13377
imp 13430 89
imp 13431 89
all 13432
imp 13433 89
imp 13415 13434
all 13435
spec 3642 753 5750
spec 13436 133 13437
spec 13401 1 13438
mp 13124 13439 5750
imp 1296 89
= 148 214
imp 13442 89
all 13443
spec 219 133 5750
mp 13441 13445 5750
= 12914 17
imp 13447 89
all 13448
imp 13449 89
imp 13450 212
= 25 2697
imp 13452 89
all 13453
imp 13454 89
= 2317 3075
imp 12948 3397
imp 13457 89
imp 13458 89
imp 13456 13459
imp 13460 89
imp 13461 89
all 13462
imp 13463 89
imp 13464 89
all 13465
imp 13466 89
imp 13467 89
all 13468
imp 13469 89
imp 13470 89
all 13471
imp 13472 89
imp 13455 13473
imp 13474 89
imp 13451 13475
imp 13476 89
imp 13477 89
all 13478
+ 7259 1
= 13480 17
imp 13481 89
all 13482
imp 13483 89
imp 13484 212
= 25 2892
imp 13486 89
all 13487
imp 13488 89
= 2317 3917
= 2719 10562
imp 13491 89
all 13492
imp 13493 89
+ 10567 400
= 17 13495
imp 13496 89
all 13497
imp 13498 89
imp 13499 89
imp 13494 13500
imp 13501 89
imp 13502 89
imp 10559 13503
imp 13504 89
imp 13505 89
imp 2430 13506
imp 13507 89
imp 13508 89
all 13509
imp 13510 89
imp 13511 89
all 13512
imp 13513 89
imp 13514 3397
imp 13515 89
imp 13516 89
imp 13490 13517
imp 13518 89
imp 13519 89
all 13520
imp 13521 89
imp 13522 89
all 13523
imp 13524 89
imp 13525 89
all 13526
imp 13527 89
imp 13528 89
all 13529
imp 13530 89
imp 13489 13531
imp 13532 89
imp 13485 13533
imp 13534 89
imp 13535 89
all 13536
imp 13537 89
spec 4375 599 5750
spec 13538 1 13539
= 13480 319
imp 13541 89
all 13542
imp 13543 89
imp 13544 212
= 701 2892
imp 13546 89
all 13547
imp 13548 89
= 4246 3917
imp 13514 4285
imp 13551 89
imp 13552 89
imp 13550 13553
imp 13554 89
imp 13555 89
all 13556
imp 13557 89
imp 13558 89
all 13559
imp 13560 89
imp 13561 89
all 13562
imp 13563 89
imp 13564 89
all 13565
imp 13566 89
imp 13549 13567
imp 13568 89
imp 13545 13569
imp 13570 89
imp 13571 89
all 13572
+ 4255 1
= 13574 17
imp 13575 89
all 13576
imp 13577 89
imp 13578 212
= 25 2857
imp 13580 89
all 13581
imp 13582 89
= 2317 2757
= 2719 10719
imp 13585 89
all 13586
imp 13587 89
+ 10724 400
= 17 13589
imp 13590 89
all 13591
imp 13592 89
imp 13593 89
imp 13588 13594
imp 13595 89
imp 13596 89
imp 10716 13597
imp 13598 89
imp 13599 89
imp 2430 13600
imp 13601 89
imp 13602 89
all 13603
imp 13604 89
imp 13605 89
all 13606
imp 13607 89
imp 13608 3397
imp 13609 89
imp 13610 89
imp 13584 13611
imp 13612 89
imp 13613 89
all 13614
imp 13615 89
imp 13616 89
all 13617
imp 13618 89
imp 13619 89
all 13620
imp 13621 89
imp 13622 89
all 13623
imp 13624 89
imp 13583 13625
imp 13626 89
imp 13579 13627
imp 13628 89
imp 13629 89
all 13630
imp 13631 89
spec 4375 2521 5750
spec 13632 6 13633
= 2704 400
imp 13635 89
all 13636
imp 13637 89
= 8 548
imp 13639 89
all 13640
imp 13641 89
= 13480 133
imp 13643 89
all 13644
imp 13645 89
imp 13646 1051
= 134 2892
imp 13648 89
all 13649
imp 13650 89
= 3161 3917
imp 13514 4160
imp 13653 89
imp 13654 89
imp 13652 13655
imp 13656 89
imp 13657 89
all 13658
imp 13659 89
imp 13660 89
all 13661
imp 13662 89
imp 13663 89
all 13664
imp 13665 89
imp 13666 89
all 13667
imp 13668 89
imp 13651 13669
imp 13670 89
imp 13647 13671
imp 13672 89
s 7259
+ 13674 1
= 13675 319
imp 13676 89
all 13677
imp 13678 89
= 400 0
imp 13679 13680
= 701 7259
imp 13682 89
all 13683
imp 13684 89
= 4246 4056
s 10516
= 190 13687
imp 13688 89
all 13689
imp 13690 89
imp 13691 2454
all 13692
all 13693
s 10560
* 13695 5
s 13696
= 2719 13697
imp 13698 89
all 13699
imp 13700 89
* 1 13697
+ 13702 400
= 17 13703
imp 13704 89
all 13705
imp 13706 89
imp 13707 89
imp 13701 13708
imp 13709 89
imp 13710 89
imp 13694 13711
imp 13712 89
imp 13713 89
imp 2430 13714
imp 13715 89
imp 13716 89
all 13717
imp 13718 89
imp 13719 89
all 13720
imp 13721 89
* 59 908
= 13723 17
imp 13724 89
imp 2818 13725
imp 13726 89
imp 13727 89
imp 4282 13728
imp 13729 89
imp 13730 89
imp 13722 13731
imp 13732 89
imp 13733 89
imp 13686 13734
imp 13735 89
imp 13736 89
all 13737
imp 13738 89
imp 13739 89
all 13740
imp 13741 89
imp 13742 89
all 13743
imp 13744 89
imp 13745 89
all 13746
imp 13747 89
imp 13685 13748
imp 13749 89
imp 13681 13750
imp 13751 89
s 4255
+ 13753 1
= 13754 597
imp 13755 89
all 13756
imp 13757 89
= 548 0
imp 13758 13759
= 598 4255
imp 13761 89
all 13762
imp 13763 89
= 3980 10245
s 10672
= 190 13766
imp 13767 89
all 13768
imp 13769 89
imp 13770 2454
all 13771
all 13772
s 10717
* 13774 5
s 13775
= 2719 13776
imp 13777 89
all 13778
imp 13779 89
* 1 13776
+ 13781 400
= 17 13782
imp 13783 89
all 13784
imp 13785 89
imp 13786 89
imp 13780 13787
imp 13788 89
imp 13789 89
imp 13773 13790
imp 13791 89
imp 13792 89
imp 2430 13793
imp 13794 89
imp 13795 89
all 13796
imp 13797 89
imp 13798 89
all 13799
imp 13800 89
* 59 2357
= 13802 17
imp 13803 89
imp 2818 13804
imp 13805 89
imp 13806 89
imp 4016 13807
imp 13808 89
imp 13809 89
imp 13801 13810
imp 13811 89
imp 13812 89
imp 13765 13813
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
imp 13824 89
all 13825
imp 13826 89
imp 13764 13827
imp 13828 89
imp 13760 13829
imp 13830 89
= 13574 148
imp 13832 89
all 13833
imp 13834 89
imp 13835 1031
= 3042 2757
imp 13608 4689
imp 13838 89
imp 13839 89
imp 13837 13840
imp 13841 89
imp 13842 89
all 13843
imp 13844 89
imp 13845 89
all 13846
imp 13847 89
imp 13848 89
all 13849
imp 13850 89
imp 13851 89
all 13852
imp 13853 89
imp 10627 13854
imp 13855 89
imp 13836 13856
imp 13857 89
= 13574 597
imp 13859 89
all 13860
imp 13861 89
imp 13862 212
= 598 2857
imp 13864 89
all 13865
imp 13866 89
= 3980 2757
imp 13608 4019
imp 13869 89
imp 13870 89
imp 13868 13871
imp 13872 89
imp 13873 89
all 13874
imp 13875 89
imp 13876 89
all 13877
imp 13878 89
imp 13879 89
all 13880
imp 13881 89
imp 13882 89
all 13883
imp 13884 89
imp 13867 13885
imp 13886 89
imp 13863 13887
imp 13888 89
= 548 25
imp 13889 13890
imp 13858 13891
imp 13831 13892
+ 13049 1
= 13894 599
imp 13895 89
all 13896
imp 13897 89
= 555 0
imp 13898 13899
= 2719 3989
imp 13901 89
all 13902
imp 13903 89
= 10021 10402
s 6738
s 13906
= 190 13907
imp 13908 89
all 13909
imp 13910 89
imp 13911 2454
all 13912
all 13913
s 13687
* 13915 5
s 13916
= 2719 13917
imp 13918 89
all 13919
imp 13920 89
* 1 13917
+ 13922 400
= 17 13923
imp 13924 89
all 13925
imp 13926 89
imp 13927 89
imp 13921 13928
imp 13929 89
imp 13930 89
imp 13914 13931
imp 13932 89
imp 13933 89
imp 2430 13934
imp 13935 89
imp 13936 89
all 13937
imp 13938 89
imp 13939 89
all 13940
imp 13941 89
* 59 2285
= 13943 17
imp 13944 89
imp 2818 13945
imp 13946 89
imp 13947 89
imp 10084 13948
imp 13949 89
imp 13950 89
imp 13942 13951
imp 13952 89
imp 13953 89
imp 13905 13954
imp 13955 89
imp 13956 89
all 13957
imp 13958 89
imp 13959 89
all 13960
imp 13961 89
imp 13962 89
all 13963
imp 13964 89
imp 13965 89
all 13966
imp 13967 89
imp 13904 13968
imp 13969 89
imp 13900 13970
imp 13971 89
+ 3989 1
= 13973 400
imp 13974 89
all 13975
imp 13976 89
imp 13977 1051
= 3031 3075
imp 13979 89
all 13980
imp 13981 89
= 4500 2721
= 190 13906
imp 13984 89
all 13985
imp 13986 89
imp 13987 2454
all 13988
all 13989
* 13687 5
s 13991
= 2719 13992
imp 13993 89
all 13994
imp 13995 89
* 1 13992
+ 13997 400
= 17 13998
imp 13999 89
all 14000
imp 14001 89
imp 14002 89
imp 13996 14003
imp 14004 89
imp 14005 89
imp 13990 14006
imp 14007 89
imp 14008 89
imp 2430 14009
imp 14010 89
imp 14011 89
all 14012
imp 14013 89
imp 14014 89
all 14015
imp 14016 89
imp 14017 11600
imp 14018 89
imp 14019 89
imp 13983 14020
imp 14021 89
imp 14022 89
all 14023
imp 14024 89
imp 14025 89
all 14026
imp 14027 89
imp 14028 89
all 14029
imp 14030 89
imp 14031 89
all 14032
imp 14033 89
imp 13982 14034
imp 14035 89
imp 13978 14036
imp 14037 89
= 13973 599
imp 14039 89
all 14040
imp 14041 89
imp 14042 212
= 2719 3075
imp 14044 89
all 14045
imp 14046 89
= 10021 2721
imp 14017 10087
imp 14049 89
imp 14050 89
imp 14048 14051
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
imp 14062 89
all 14063
imp 14064 89
imp 14047 14065
imp 14066 89
imp 14043 14067
imp 14068 89
= 555 8
imp 14069 14070
imp 14038 14071
imp 13972 14072
all 14073
s 4056
+ 14075 1
= 14076 2521
imp 14077 89
all 14078
imp 14079 89
imp 14080 1031
= 4494 4056
imp 14082 89
all 14083
imp 14084 89
= 10198 10560
s 6855
s 14087
= 190 14088
imp 14089 89
all 14090
imp 14091 89
imp 14092 2454
all 14093
all 14094
s 13766
* 14096 5
s 14097
= 2719 14098
imp 14099 89
all 14100
imp 14101 89
* 1 14098
+ 14103 400
= 17 14104
imp 14105 89
all 14106
imp 14107 89
imp 14108 89
imp 14102 14109
imp 14110 89
imp 14111 89
imp 14095 14112
imp 14113 89
imp 14114 89
imp 2430 14115
imp 14116 89
imp 14117 89
all 14118
imp 14119 89
imp 14120 89
all 14121
imp 14122 89
imp 10272 4686
imp 14124 89
imp 14125 89
imp 14123 14126
imp 14127 89
imp 14128 89
imp 14086 14129
imp 14130 89
imp 14131 89
all 14132
imp 14133 89
imp 14134 89
all 14135
imp 14136 89
imp 14137 89
all 14138
imp 14139 89
imp 14140 89
all 14141
imp 14142 89
imp 14085 14143
imp 14144 89
imp 14081 14145
imp 14146 89
+ 4056 1
= 14148 548
imp 14149 89
all 14150
imp 14151 89
imp 14152 1051
= 2704 3917
imp 14154 89
all 14155
imp 14156 89
= 2709 10200
= 190 14087
imp 14159 89
all 14160
imp 14161 89
imp 14162 2454
all 14163
all 14164
* 13766 5
s 14166
= 2719 14167
imp 14168 89
all 14169
imp 14170 89
* 1 14167
+ 14172 400
= 17 14173
imp 14174 89
all 14175
imp 14176 89
imp 14177 89
imp 14171 14178
imp 14179 89
imp 14180 89
imp 14165 14181
imp 14182 89
imp 14183 89
imp 2430 14184
imp 14185 89
imp 14186 89
all 14187
imp 14188 89
imp 14189 89
all 14190
imp 14191 89
imp 14192 11352
imp 14193 89
imp 14194 89
imp 14158 14195
imp 14196 89
imp 14197 89
all 14198
imp 14199 89
imp 14200 89
all 14201
imp 14202 89
imp 14203 89
all 14204
imp 14205 89
imp 14206 89
all 14207
imp 14208 89
imp 14157 14209
imp 14210 89
imp 14153 14211
imp 14212 89
= 14148 2521
imp 14214 89
all 14215
imp 14216 89
imp 14217 212
= 4494 3917
imp 14219 89
all 14220
imp 14221 89
= 10198 10200
imp 14192 10275
imp 14224 89
imp 14225 89
imp 14223 14226
imp 14227 89
imp 14228 89
all 14229
imp 14230 89
imp 14231 89
all 14232
imp 14233 89
imp 14234 89
all 14235
imp 14236 89
imp 14237 89
all 14238
imp 14239 89
imp 14222 14240
imp 14241 89
imp 14218 14242
imp 14243 89
imp 14244 5044
imp 14213 14245
imp 14147 14246
all 14247
all 14248
s 10245
+ 14250 1
= 14251 597
imp 14252 89
all 14253
imp 14254 89
imp 14255 1031
= 598 10245
imp 14257 89
all 14258
imp 14259 89
= 3980 10717
s 6968
s 14262
= 190 14263
imp 14264 89
all 14265
imp 14266 89
imp 14267 2454
all 14268
all 14269
s 13907
* 14271 5
s 14272
= 2719 14273
imp 14274 89
all 14275
imp 14276 89
* 1 14273
+ 14278 400
= 17 14279
imp 14280 89
all 14281
imp 14282 89
imp 14283 89
imp 14277 14284
imp 14285 89
imp 14286 89
imp 14270 14287
imp 14288 89
imp 14289 89
imp 2430 14290
imp 14291 89
imp 14292 89
all 14293
imp 14294 89
imp 14295 89
all 14296
imp 14297 89
imp 14298 5022
imp 14299 89
imp 14300 89
imp 14261 14301
imp 14302 89
imp 14303 89
all 14304
imp 14305 89
imp 14306 89
all 14307
imp 14308 89
imp 14309 89
all 14310
imp 14311 89
imp 14312 89
all 14313
imp 14314 89
imp 14260 14315
imp 14316 89
imp 14256 14317
imp 14318 89
+ 10245 1
= 14320 148
imp 14321 89
all 14322
imp 14323 89
imp 14324 1051
= 149 2757
imp 14326 89
all 14327
imp 14328 89
= 3042 10358
= 190 14262
imp 14331 89
all 14332
imp 14333 89
imp 14334 2454
all 14335
all 14336
* 13907 5
s 14338
= 2719 14339
imp 14340 89
all 14341
imp 14342 89
* 1 14339
+ 14344 400
= 17 14345
imp 14346 89
all 14347
imp 14348 89
imp 14349 89
imp 14343 14350
imp 14351 89
imp 14352 89
imp 14337 14353
imp 14354 89
imp 14355 89
imp 2430 14356
imp 14357 89
imp 14358 89
all 14359
imp 14360 89
imp 14361 89
all 14362
imp 14363 89
imp 14364 3953
imp 14365 89
imp 14366 89
imp 14330 14367
imp 14368 89
imp 14369 89
all 14370
imp 14371 89
imp 14372 89
all 14373
imp 14374 89
imp 14375 89
all 14376
imp 14377 89
imp 14378 89
all 14379
imp 14380 89
imp 14329 14381
imp 14382 89
imp 14325 14383
imp 14384 89
= 14320 597
imp 14386 89
all 14387
imp 14388 89
imp 14389 212
= 598 2757
imp 14391 89
all 14392
imp 14393 89
= 3980 10358
imp 14364 4019
imp 14396 89
imp 14397 89
imp 14395 14398
imp 14399 89
imp 14400 89
all 14401
imp 14402 89
imp 14403 89
all 14404
imp 14405 89
imp 14406 89
all 14407
imp 14408 89
imp 14409 89
all 14410
imp 14411 89
imp 14394 14412
imp 14413 89
imp 14390 14414
imp 14415 89
imp 14416 5044
imp 14385 14417
imp 14319 14418
all 14419
all 14420
all 14421
spec 5051 2697 5750
spec 14422 17 14423
spec 14249 400 14424
spec 14074 5 14425
spec 13893 1 14426
= 13754 5
imp 14428 89
all 14429
imp 14430 89
imp 14431 13759
= 8 4255
imp 14433 89
all 14434
imp 14435 89
= 3730 10245
imp 3765 13807
imp 14438 89
imp 14439 89
imp 13801 14440
imp 14441 89
imp 14442 89
imp 14437 14443
imp 14444 89
imp 14445 89
all 14446
imp 14447 89
imp 14448 89
all 14449
imp 14450 89
imp 14451 89
all 14452
imp 14453 89
imp 14454 89
all 14455
imp 14456 89
imp 14436 14457
imp 14458 89
imp 14432 14459
imp 14460 89
subst 14461 548 189 5750 5750
mp 13752 14427 14462
mp 13673 14463 5750
mp 13571 14464 5750
subst 7782 400 8 14465 8213
+ 1870 1
= 14467 5
imp 14468 89
all 14469
imp 14470 89
* 133 753
subst 3020 148 14472 5750 6507
* 148 753
= 19 14474
imp 14475 89
all 14476
imp 14477 89
= 19 18
imp 14479 89
all 14480
imp 14481 89
= 14467 1870
imp 14483 89
all 14484
imp 14485 89
imp 14471 14471
imp 14486 14487
+ 3730 1
= 14489 17
imp 14490 89
all 14491
imp 14492 89
= 14489 5
imp 14494 89
all 14495
imp 14496 89
imp 129 14497
imp 14493 14498
all 14499
spec 146 8 5750
spec 14500 8 14501
spec 14488 14472 14502
= 8 8
= 18 1
imp 14505 14471
spec 131 8 5750
spec 14506 8 14507
refl 8
law 14509
mp 14504 14508 14510
mp 14482 14503 14511
= 6149 14474
imp 14513 89
all 14514
imp 14515 89
= 19 6123
imp 14517 89
all 14518
imp 14519 89
= 14467 10864
imp 14521 89
all 14522
imp 14523 89
= 10882 5
imp 14525 89
all 14526
imp 14527 89
imp 14528 14471
imp 14524 14529
spec 14500 6118 14501
spec 14530 14472 14531
= 134 400
imp 14533 89
all 14534
imp 14535 89
= 14467 511
imp 14537 89
all 14538
imp 14539 89
imp 129 14540
imp 14536 14541
= 149 548
imp 14543 89
all 14544
imp 14545 89
= 155 10885
imp 14547 89
all 14548
imp 14549 89
imp 129 14550
imp 14546 14551
all 14552
= 3031 133
imp 14554 89
all 14555
imp 14556 89
+ 400 17
+ 14558 1
= 14559 156
imp 14560 89
all 14561
imp 14562 89
imp 129 14563
imp 14557 14564
all 14565
all 14566
spec 165 5 5750
spec 14567 133 14568
spec 14553 1 14569
spec 14542 133 14570
imp 3071 5104
all 14572
all 14573
= 4494 3077
imp 14575 89
all 14576
imp 14577 89
+ 3082 548
= 17 14579
imp 14580 89
all 14581
imp 14582 89
imp 14583 89
imp 14578 14584
imp 14585 89
imp 14586 89
imp 14574 14587
imp 14588 89
imp 14589 89
imp 2430 14590
imp 14591 89
imp 14592 89
all 14593
imp 14594 89
imp 14595 89
all 14596
imp 14597 89
imp 3913 5104
all 14599
all 14600
imp 14601 6046
imp 14602 89
imp 14603 89
imp 2430 14604
imp 14605 89
imp 14606 89
all 14607
imp 14608 89
imp 14609 89
all 14610
imp 14611 89
imp 14612 142
imp 13858 14613
imp 2753 5104
all 14615
all 14616
= 701 2759
imp 14618 89
all 14619
imp 14620 89
+ 2764 133
= 17 14622
imp 14623 89
all 14624
imp 14625 89
imp 14626 89
imp 14621 14627
imp 14628 89
imp 14629 89
imp 14617 14630
imp 14631 89
imp 14632 89
imp 2430 14633
imp 14634 89
imp 14635 89
all 14636
imp 14637 89
imp 14638 89
all 14639
imp 14640 89
imp 14641 129
imp 14038 14642
all 14643
= 14148 133
imp 14645 89
all 14646
imp 14647 89
imp 14648 1051
= 134 3917
imp 14650 89
all 14651
imp 14652 89
= 3161 10200
imp 14192 4160
imp 14655 89
imp 14656 89
imp 14654 14657
imp 14658 89
imp 14659 89
all 14660
imp 14661 89
imp 14662 89
all 14663
imp 14664 89
imp 14665 89
all 14666
imp 14667 89
imp 14668 89
all 14669
imp 14670 89
imp 14653 14671
imp 14672 89
imp 14649 14673
imp 14674 89
imp 2715 5104
all 14676
all 14677
= 701 2723
imp 14679 89
all 14680
imp 14681 89
+ 2728 133
= 17 14683
imp 14684 89
all 14685
imp 14686 89
imp 14687 89
imp 14682 14688
imp 14689 89
imp 14690 89
imp 14678 14691
imp 14692 89
imp 14693 89
imp 2430 14694
imp 14695 89
imp 14696 89
all 14697
imp 14698 89
imp 14699 89
all 14700
imp 14701 89
imp 14702 129
imp 14675 14703
all 14704
all 14705
spec 14706 17 5750
spec 14644 5 14707
spec 14614 133 14708
mp 13673 14709 5750
mp 14598 14710 5750
mp 897 14571 14711
imp 13862 1051
imp 13608 4714
imp 14714 89
imp 14715 89
imp 13868 14716
imp 14717 89
imp 14718 89
all 14719
imp 14720 89
imp 14721 89
all 14722
imp 14723 89
imp 14724 89
all 14725
imp 14726 89
imp 14727 89
all 14728
imp 14729 89
imp 13867 14730
imp 14731 89
imp 14713 14732
imp 14733 89
imp 14612 129
imp 14734 14735
imp 14042 1051
imp 10084 3950
imp 14738 89
imp 14739 89
imp 14017 14740
imp 14741 89
imp 14742 89
imp 14048 14743
imp 14744 89
imp 14745 89
all 14746
imp 14747 89
imp 14748 89
all 14749
imp 14750 89
imp 14751 89
all 14752
imp 14753 89
imp 14754 89
all 14755
imp 14756 89
imp 14047 14757
imp 14758 89
imp 14737 14759
imp 14760 89
imp 14761 14642
all 14762
spec 14706 189 5750
spec 14763 1 14764
spec 14736 133 14765
mp 13571 14766 5750
mp 14598 14767 5750
mp 399 14712 14768
mp 14520 14532 14769
= 6118 14472
= 6123 1
imp 14772 14528
spec 131 6118 5750
spec 14773 14472 14774
= 1 14474
= 14474 1
* 133 6163
* 148 6163
= 14779 1
+ 8558 8558
+ 12361 12361
= 14782 1
+ 133 8558
+ 148 12361
= 14785 149
spec 53 133 5750
refl 14784
law 14788
subst 14786 8558 133 14787 14789
+ 1 12361
= 14782 14791
refl 14781
law 14793
subst 14792 8558 133 14787 14794
subst 14783 14784 6118 14790 14795
* 148 252
+ 12361 1153
= 14797 14798
* 400 8
+ 1118 1120
= 14800 14801
all 14802
spec 74 133 5750
spec 14803 51 14804
spec 14799 51 14805
subst 14780 14781 6118 14796 14806
= 14474 1153
refl 14472
law 14809
subst 14808 753 6163 6212 14810
subst 14777 14778 6118 14807 14811
subst 14776 14472 6118 14812 14810
mp 14771 14775 14813
mp 14516 14770 14814
mp 14478 14512 14815
subst 14471 14472 148 14473 14816
subst 13642 8 400 14466 14817
mp 13638 5750 14818
intro 14819
gen 14820
mp 13573 13634 14821
intro 14822
dne 14823
mp 4740 5750 14824
intro 14825
gen 14826
mp 13479 13540 14827
intro 14828
dne 14829
mp 153 5750 14830
intro 14831
gen 14832
mp 13444 13446 14833
intro 14834
dne 14835
mp 138 5750 14836
intro 14837
s 4041
+ 14839 1
= 14840 0
imp 14841 89
all 14842
imp 14843 89
imp 14844 3815
= 2 4041
imp 14846 89
all 14847
imp 14848 89
= 3817 7259
= 190 10402
imp 14851 89
all 14852
imp 14853 89
imp 14854 2454
all 14855
all 14856
* 14075 5
s 14858
= 2719 14859
imp 14860 89
all 14861
imp 14862 89
* 1 14859
+ 14864 400
= 17 14865
imp 14866 89
all 14867
imp 14868 89
imp 14869 89
imp 14863 14870
imp 14871 89
imp 14872 89
imp 14857 14873
imp 14874 89
imp 14875 89
imp 2430 14876
imp 14877 89
imp 14878 89
all 14879
imp 14880 89
imp 14881 89
all 14882
imp 14883 89
imp 14884 3875
imp 14885 89
imp 14886 89
imp 14850 14887
imp 14888 89
imp 14889 89
all 14890
imp 14891 89
imp 14892 89
all 14893
imp 14894 89
imp 14895 89
all 14896
imp 14897 89
imp 14898 89
all 14899
imp 14900 89
imp 14849 14901
imp 14902 89
imp 14845 14903
imp 14904 89
imp 14844 1031
imp 3866 4686
imp 14907 89
imp 14908 89
imp 14884 14909
imp 14910 89
imp 14911 89
imp 14850 14912
imp 14913 89
imp 14914 89
all 14915
imp 14916 89
imp 14917 89
all 14918
imp 14919 89
imp 14920 89
all 14921
imp 14922 89
imp 14923 89
all 14924
imp 14925 89
imp 14849 14926
imp 14927 89
imp 14906 14928
imp 14929 89
s 6374
+ 14931 1
= 14932 0
imp 14933 89
all 14934
imp 14935 89
imp 14936 1296
= 2 6374
imp 14938 89
all 14939
imp 14940 89
= 3817 4255
= 190 10560
imp 14943 89
all 14944
imp 14945 89
imp 14946 2454
all 14947
all 14948
* 14250 5
s 14950
= 2719 14951
imp 14952 89
all 14953
imp 14954 89
* 1 14951
+ 14956 400
= 17 14957
imp 14958 89
all 14959
imp 14960 89
imp 14961 89
imp 14955 14962
imp 14963 89
imp 14964 89
imp 14949 14965
imp 14966 89
imp 14967 89
imp 2430 14968
imp 14969 89
imp 14970 89
all 14971
imp 14972 89
imp 14973 89
all 14974
imp 14975 89
* 59 555
= 14977 17
imp 14978 89
imp 2818 14979
imp 14980 89
imp 14981 89
imp 3866 14982
imp 14983 89
imp 14984 89
imp 14976 14985
imp 14986 89
imp 14987 89
imp 14942 14988
imp 14989 89
imp 14990 89
all 14991
imp 14992 89
imp 14993 89
all 14994
imp 14995 89
imp 14996 89
all 14997
imp 14998 89
imp 14999 89
all 15000
imp 15001 89
imp 14941 15002
imp 15003 89
imp 14937 15004
imp 15005 89
imp 14936 212
imp 14976 4603
imp 15008 89
imp 15009 89
imp 14942 15010
imp 15011 89
imp 15012 89
all 15013
imp 15014 89
imp 15015 89
all 15016
imp 15017 89
imp 15018 89
all 15019
imp 15020 89
imp 15021 89
all 15022
imp 15023 89
imp 14941 15024
imp 15025 89
imp 15007 15026
imp 15027 89
= 133 1
imp 15028 15029
imp 15006 15030
s 6409
+ 15032 1
= 15033 0
imp 15034 89
all 15035
imp 15036 89
imp 15037 1051
= 2 6409
imp 15039 89
all 15040
imp 15041 89
= 3817 3989
= 190 10717
imp 15044 89
all 15045
imp 15046 89
imp 15047 2454
all 15048
all 15049
s 10402
* 15051 5
s 15052
= 2719 15053
imp 15054 89
all 15055
imp 15056 89
* 1 15053
+ 15058 400
= 17 15059
imp 15060 89
all 15061
imp 15062 89
imp 15063 89
imp 15057 15064
imp 15065 89
imp 15066 89
imp 15050 15067
imp 15068 89
imp 15069 89
imp 2430 15070
imp 15071 89
imp 15072 89
all 15073
imp 15074 89
imp 15075 89
all 15076
imp 15077 89
imp 3866 3950
imp 15079 89
imp 15080 89
imp 15078 15081
imp 15082 89
imp 15083 89
imp 15043 15084
imp 15085 89
imp 15086 89
all 15087
imp 15088 89
imp 15089 89
all 15090
imp 15091 89
imp 15092 89
all 15093
imp 15094 89
imp 15095 89
all 15096
imp 15097 89
imp 15042 15098
imp 15099 89
imp 15038 15100
imp 15101 89
imp 15037 212
imp 15078 4603
imp 15104 89
imp 15105 89
imp 15043 15106
imp 15107 89
imp 15108 89
all 15109
imp 15110 89
imp 15111 89
all 15112
imp 15113 89
imp 15114 89
all 15115
imp 15116 89
imp 15117 89
all 15118
imp 15119 89
imp 15042 15120
imp 15121 89
imp 15103 15122
imp 15123 89
imp 15124 125
imp 15102 15125
all 15126
= 13675 133
imp 15128 89
all 15129
imp 15130 89
imp 15131 1051
= 134 7259
imp 15133 89
all 15134
imp 15135 89
= 3161 4056
imp 13722 4160
imp 15138 89
imp 15139 89
imp 15137 15140
imp 15141 89
imp 15142 89
all 15143
imp 15144 89
imp 15145 89
all 15146
imp 15147 89
imp 15148 89
all 15149
imp 15150 89
imp 15151 89
all 15152
imp 15153 89
imp 15136 15154
imp 15155 89
imp 15132 15156
imp 15157 89
imp 15131 212
imp 13722 3227
imp 15160 89
imp 15161 89
imp 15137 15162
imp 15163 89
imp 15164 89
all 15165
imp 15166 89
imp 15167 89
all 15168
imp 15169 89
imp 15170 89
all 15171
imp 15172 89
imp 15173 89
all 15174
imp 15175 89
imp 15136 15176
imp 15177 89
imp 15159 15178
imp 15179 89
imp 15180 125
imp 15158 15181
all 15182
all 15183
spec 4208 2532 5750
spec 15184 0 15185
spec 15127 17 15186
spec 15031 51 15187
= 14932 5
imp 15189 89
all 15190
imp 15191 89
imp 15192 1296
= 8 6374
imp 15194 89
all 15195
imp 15196 89
= 3730 4255
imp 3765 14982
imp 15199 89
imp 15200 89
imp 14976 15201
imp 15202 89
imp 15203 89
imp 15198 15204
imp 15205 89
imp 15206 89
all 15207
imp 15208 89
imp 15209 89
all 15210
imp 15211 89
imp 15212 89
all 15213
imp 15214 89
imp 15215 89
all 15216
imp 15217 89
imp 15197 15218
imp 15219 89
imp 15193 15220
imp 15221 89
subst 15222 133 0 5750 5750
mp 14930 15188 15223
spec 3896 2532 5750
mp 14905 15224 15225
subst 1032 17 51 15226 8852
= 598 6411
imp 15228 89
all 15229
imp 15230 89
+ 6416 148
= 17 15232
imp 15233 89
all 15234
imp 15235 89
imp 15236 89
imp 15231 15237
imp 15238 89
imp 15239 89
imp 13384 15240
imp 15241 89
imp 15242 89
imp 2430 15243
imp 15244 89
imp 15245 89
all 15246
imp 15247 89
imp 15248 89
all 15249
imp 15250 89
imp 7255 5104
all 15252
all 15253
imp 15254 7275
imp 15255 89
imp 15256 89
imp 2430 15257
imp 15258 89
imp 15259 89
all 15260
imp 15261 89
imp 15262 89
all 15263
imp 15264 89
imp 15265 265
imp 11828 265
all 15267
spec 5056 753 5750
spec 256 51 5750
mp 1828 15269 15270
spec 15268 597 15271
spec 15266 5 15272
mp 15251 15273 5750
subst 300 51 17 15227 15274
mp 138 5750 15275
intro 15276
mp 13441 14838 15277
intro 15278
dne 15279
intro 15280
mp 13376 5750 5750
intro 15282
intro 15283
mp 13378 5750 15284
intro 15285
dne 15286
mp 13376 15281 15287
intro 15288
mp 12839 5750 5750
intro 15290
intro 15291
mp 13378 5750 15292
intro 15293
dne 15294
mp 12839 15289 15295
intro 15296
mp 13379 15297 5750
mp 138 5750 15298
intro 15299
gen 15300
mp 13381 13440 15301
intro 15302
dne 15303
intro 15304
intro 15305
gen 15306
gen 15307
gen 15308
intro 15309
gen 15310
mp 13131 13375 15311
mp 5124 13029 15312
intro 15313
imp 3601 265
all 15315
imp 5054 15316
all 15317
imp 3587 265
all 15319
ind 5054
spec 107 51 5750
subst 265 51 1 12120 15322
intro 15323
gen 15324
mp 15320 15321 15325
subst 986 5 3632 12766 8857
spec 272 1 5750
spec 271 133 15328
imp 12162 265
spec 15330 1 5750
mp 3631 15331 12774
mp 265 15329 15332
mp 395 15333 5750
subst 265 3632 5 15327 15334
mp 261 5750 15335
intro 15336
gen 15337
mp 3638 12227 15338
intro 15339
dne 15340
intro 15341
gen 15342
intro 15343
gen 15344
mp 15318 15326 15345
intro 15346
gen 15347
mp 5057 15314 15348
intro 15349
= 7354 599
imp 15351 89
all 15352
imp 15353 89
imp 15354 1296
= 2719 2521
imp 15356 89
all 15357
imp 15358 89
= 10021 2857
imp 10084 14982
imp 15361 89
imp 15362 89
imp 12875 15363
imp 15364 89
imp 15365 89
imp 15360 15366
imp 15367 89
imp 15368 89
all 15369
imp 15370 89
imp 15371 89
all 15372
imp 15373 89
imp 15374 89
all 15375
imp 15376 89
imp 15377 89
all 15378
imp 15379 89
imp 15359 15380
imp 15381 89
imp 15355 15382
imp 15383 89
imp 15354 212
imp 12875 10087
imp 15386 89
imp 15387 89
imp 15360 15388
imp 15389 89
imp 15390 89
all 15391
imp 15392 89
imp 15393 89
all 15394
imp 15395 89
imp 15396 89
all 15397
imp 15398 89
imp 15399 89
all 15400
imp 15401 89
imp 15359 15402
imp 15403 89
imp 15385 15404
imp 15405 89
imp 15406 15029
imp 15384 15407
= 12914 2521
imp 15409 89
all 15410
imp 15411 89
imp 15412 1051
= 4494 2697
imp 15414 89
all 15415
imp 15416 89
= 10198 3075
imp 12948 10956
imp 15419 89
imp 15420 89
imp 15418 15421
imp 15422 89
imp 15423 89
all 15424
imp 15425 89
imp 15426 89
all 15427
imp 15428 89
imp 15429 89
all 15430
imp 15431 89
imp 15432 89
all 15433
imp 15434 89
imp 15417 15435
imp 15436 89
imp 15413 15437
imp 15438 89
imp 15412 212
imp 12948 10275
imp 15441 89
imp 15442 89
imp 15418 15443
imp 15444 89
imp 15445 89
all 15446
imp 15447 89
imp 15448 89
all 15449
imp 15450 89
imp 15451 89
all 15452
imp 15453 89
imp 15454 89
all 15455
imp 15456 89
imp 15417 15457
imp 15458 89
imp 15440 15459
imp 15460 89
imp 15461 125
imp 15439 15462
all 15463
imp 13646 212
imp 13514 3227
imp 15466 89
imp 15467 89
imp 13652 15468
imp 15469 89
imp 15470 89
all 15471
imp 15472 89
imp 15473 89
all 15474
imp 15475 89
imp 15476 89
all 15477
imp 15478 89
imp 15479 89
all 15480
imp 15481 89
imp 13651 15482
imp 15483 89
imp 15465 15484
imp 15485 89
imp 15486 125
imp 13673 15487
all 15488
all 15489
spec 4208 597 5750
spec 15490 319 15491
spec 15464 17 15492
spec 15408 8 15493
mp 5043 15494 5750
imp 4498 1031
imp 4549 4686
imp 15497 89
imp 15498 89
imp 4525 15499
imp 15500 89
imp 15501 89
imp 4501 15502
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
imp 15513 89
all 15514
imp 15515 89
imp 3265 15516
imp 15517 89
imp 15496 15518
imp 15519 89
= 4494 599
imp 15521 89
all 15522
imp 15523 89
imp 15524 212
= 2719 548
imp 15526 89
all 15527
imp 15528 89
= 10021 908
imp 4525 10087
imp 15531 89
imp 15532 89
imp 15530 15533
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
imp 15544 89
all 15545
imp 15546 89
imp 15529 15547
imp 15548 89
imp 15525 15549
imp 15550 89
= 25 0
imp 15354 15552
* 59 2323
= 15554 17
imp 15555 89
imp 2818 15556
imp 15557 89
imp 15558 89
imp 10084 15559
imp 15560 89
imp 15561 89
imp 12875 15562
imp 15563 89
imp 15564 89
imp 15360 15565
imp 15566 89
imp 15567 89
all 15568
imp 15569 89
imp 15570 89
all 15571
imp 15572 89
imp 15573 89
all 15574
imp 15575 89
imp 15576 89
all 15577
imp 15578 89
imp 15359 15579
imp 15580 89
imp 15553 15581
imp 15582 89
imp 15551 15583
imp 15520 15584
imp 2702 1051
imp 2748 11352
imp 15587 89
imp 15588 89
imp 2710 15589
imp 15590 89
imp 15591 89
all 15592
imp 15593 89
imp 15594 89
all 15595
imp 15596 89
imp 15597 89
all 15598
imp 15599 89
imp 15600 89
all 15601
imp 15602 89
imp 2708 15603
imp 15604 89
imp 15586 15605
imp 15606 89
= 2698 2521
imp 15608 89
all 15609
imp 15610 89
imp 15611 212
= 4494 555
imp 15613 89
all 15614
imp 15615 89
= 10198 2357
imp 2748 10275
imp 15618 89
imp 15619 89
imp 15617 15620
imp 15621 89
imp 15622 89
all 15623
imp 15624 89
imp 15625 89
all 15626
imp 15627 89
imp 15628 89
all 15629
imp 15630 89
imp 15631 89
all 15632
imp 15633 89
imp 15616 15634
imp 15635 89
imp 15612 15636
imp 15637 89
imp 15412 237
imp 10272 4090
imp 15640 89
imp 15641 89
imp 12948 15642
imp 15643 89
imp 15644 89
imp 15418 15645
imp 15646 89
imp 15647 89
all 15648
imp 15649 89
imp 15650 89
all 15651
imp 15652 89
imp 15653 89
all 15654
imp 15655 89
imp 15656 89
all 15657
imp 15658 89
imp 15417 15659
imp 15660 89
imp 15639 15661
imp 15662 89
imp 15638 15663
imp 15607 15664
all 15665
= 5968 133
imp 15667 89
all 15668
imp 15669 89
imp 15670 1051
= 134 726
imp 15672 89
all 15673
imp 15674 89
= 3161 2285
= 190 6603
imp 15677 89
all 15678
imp 15679 89
imp 15680 2454
all 15681
all 15682
* 10200 5
s 15684
= 2719 15685
imp 15686 89
all 15687
imp 15688 89
* 1 15685
+ 15690 400
= 17 15691
imp 15692 89
all 15693
imp 15694 89
imp 15695 89
imp 15689 15696
imp 15697 89
imp 15698 89
imp 15683 15699
imp 15700 89
imp 15701 89
imp 2430 15702
imp 15703 89
imp 15704 89
all 15705
imp 15706 89
imp 15707 89
all 15708
imp 15709 89
imp 15710 4160
imp 15711 89
imp 15712 89
imp 15676 15713
imp 15714 89
imp 15715 89
all 15716
imp 15717 89
imp 15718 89
all 15719
imp 15720 89
imp 15721 89
all 15722
imp 15723 89
imp 15724 89
all 15725
imp 15726 89
imp 15675 15727
imp 15728 89
imp 15671 15729
imp 15730 89
= 5968 319
imp 15732 89
all 15733
imp 15734 89
imp 15735 212
= 4246 2285
imp 15710 4285
imp 15738 89
imp 15739 89
imp 15737 15740
imp 15741 89
imp 15742 89
all 15743
imp 15744 89
imp 15745 89
all 15746
imp 15747 89
imp 15748 89
all 15749
imp 15750 89
imp 15751 89
all 15752
imp 15753 89
imp 2284 15754
imp 15755 89
imp 15736 15756
imp 15757 89
imp 13544 237
imp 13514 4344
imp 15760 89
imp 15761 89
imp 13550 15762
imp 15763 89
imp 15764 89
all 15765
imp 15766 89
imp 15767 89
all 15768
imp 15769 89
imp 15770 89
all 15771
imp 15772 89
imp 15773 89
all 15774
imp 15775 89
imp 13549 15776
imp 15777 89
imp 15759 15778
imp 15779 89
imp 15758 15780
imp 15731 15781
all 15782
all 15783
spec 4370 148 5750
spec 15784 133 15785
spec 15666 5 15786
spec 15585 1 15787
mp 3974 15788 5750
mp 4040 15789 5750
mp 4114 15495 15790
intro 15791
intro 15792
intro 15793
gen 15794
gen 15795
gen 15796
gen 15797
gen 15798
mp 5052 15350 15799
intro 15800
= 190 599
imp 15802 89
all 15803
imp 15804 89
imp 15805 4988
all 15806
all 15807
* 820 5
s 15809
= 754 15810
imp 15811 89
all 15812
imp 15813 89
* 1 15810
+ 15815 51
= 17 15816
imp 15817 89
all 15818
imp 15819 89
imp 15820 89
imp 15814 15821
imp 15822 89
imp 15823 89
imp 15808 15824
imp 15825 89
imp 15826 89
imp 2430 15827
imp 15828 89
imp 15829 89
all 15830
imp 15831 89
imp 15832 89
all 15833
imp 15834 89
imp 5017 15835
all 15836
imp 2434 4988
all 15838
all 15839
imp 15840 2458
imp 15841 89
imp 15842 89
imp 2430 15843
imp 15844 89
imp 15845 89
all 15846
imp 15847 89
imp 15848 89
all 15849
imp 15850 89
ind 5017
spec 3487 51 5750
mp 15851 15852 15853
imp 2525 4988
all 15855
all 15856
imp 15857 2605
imp 15858 89
imp 15859 89
imp 2430 15860
imp 15861 89
imp 15862 89
all 15863
imp 15864 89
imp 15865 89
all 15866
imp 15867 89
imp 719 4988
all 15869
all 15870
imp 15871 2509
imp 15872 89
imp 15873 89
imp 2430 15874
imp 15875 89
imp 15876 89
all 15877
imp 15878 89
imp 15879 89
all 15880
imp 15881 89
s 8558
+ 15883 1
= 15884 2534
imp 15885 89
all 15886
imp 15887 89
+ 2539 8558
= 17 15889
imp 15890 89
all 15891
imp 15892 89
imp 15893 89
imp 15888 15894
imp 15895 89
imp 15896 89
imp 15857 15897
imp 15898 89
imp 15899 89
imp 2430 15900
imp 15901 89
imp 15902 89
all 15903
imp 15904 89
imp 15905 89
all 15906
imp 15907 89
imp 15882 15908
all 15909
spec 3551 51 5750
spec 15910 1 15911
spec 15909 51 15912
mp 5017 15913 5750
subst 15868 1601 51 8125 15914
intro 15915
gen 15916
mp 15837 15854 15917
mp 5018 15801 15918
intro 15919
imp 4894 89
all 15921
= 5968 148
imp 15923 89
all 15924
imp 15925 89
imp 15926 212
= 149 726
imp 15928 89
all 15929
imp 15930 89
= 3042 2285
imp 15710 3109
imp 15933 89
imp 15934 89
imp 15932 15935
imp 15936 89
imp 15937 89
all 15938
imp 15939 89
imp 15940 89
all 15941
imp 15942 89
imp 15943 89
all 15944
imp 15945 89
imp 15946 89
all 15947
imp 15948 89
imp 15931 15949
imp 15950 89
imp 15927 15951
imp 15952 89
imp 15953 4434
imp 15954 89
imp 15955 89
imp 3002 15956
imp 15957 89
imp 15958 89
all 15959
imp 15960 89
imp 15961 89
all 15962
imp 15963 89
imp 15964 89
all 15965
imp 15966 89
spec 4449 133 5750
spec 15967 17 15968
spec 10006 1 10007
spec 13213 5 15970
imp 4498 1296
imp 4549 14982
imp 15973 89
imp 15974 89
imp 4525 15975
imp 15976 89
imp 15977 89
imp 4501 15978
imp 15979 89
imp 15980 89
all 15981
imp 15982 89
imp 15983 89
all 15984
imp 15985 89
imp 15986 89
all 15987
imp 15988 89
imp 15989 89
all 15990
imp 15991 89
imp 3265 15992
imp 15993 89
imp 15972 15994
imp 15995 89
= 5968 555
imp 15997 89
all 15998
imp 15999 89
imp 16000 212
= 6547 726
imp 16002 89
all 16003
imp 16004 89
= 11057 2285
imp 15710 11124
imp 16007 89
imp 16008 89
imp 16006 16009
imp 16010 89
imp 16011 89
all 16012
imp 16013 89
imp 16014 89
all 16015
imp 16016 89
imp 16017 89
all 16018
imp 16019 89
imp 16020 89
all 16021
imp 16022 89
imp 16005 16023
imp 16024 89
imp 16001 16025
imp 16026 89
imp 16027 4434
imp 16028 89
imp 16029 89
imp 3224 16030
imp 16031 89
imp 16032 89
all 16033
imp 16034 89
imp 16035 89
all 16036
imp 16037 89
imp 16038 671
imp 15996 16039
= 10664 726
imp 16041 89
all 16042
imp 16043 89
imp 16044 212
= 7571 908
imp 16046 89
all 16047
imp 16048 89
+ 2285 133
= 16050 2292
= 190 6647
imp 16052 89
all 16053
imp 16054 89
imp 16055 2454
all 16056
all 16057
* 10358 5
s 16059
= 2719 16060
imp 16061 89
all 16062
imp 16063 89
* 1 16060
+ 16065 400
= 17 16066
imp 16067 89
all 16068
imp 16069 89
imp 16070 89
imp 16064 16071
imp 16072 89
imp 16073 89
imp 16058 16074
imp 16075 89
imp 16076 89
imp 2430 16077
imp 16078 89
imp 16079 89
all 16080
imp 16081 89
imp 16082 89
all 16083
imp 16084 89
= 598 15685
imp 16086 89
all 16087
imp 16088 89
+ 15690 148
= 17 16090
imp 16091 89
all 16092
imp 16093 89
imp 16094 89
imp 16089 16095
imp 16096 89
imp 16097 89
imp 15683 16098
imp 16099 89
imp 16100 89
imp 2430 16101
imp 16102 89
imp 16103 89
all 16104
imp 16105 89
imp 16106 89
all 16107
imp 16108 89
imp 16109 3106
imp 16110 89
imp 16111 89
imp 16085 16112
imp 16113 89
imp 16114 89
imp 16051 16115
imp 16116 89
imp 16117 89
all 16118
imp 16119 89
imp 16120 89
all 16121
imp 16122 89
imp 16123 89
all 16124
imp 16125 89
imp 16126 89
all 16127
imp 16128 89
imp 16049 16129
imp 16130 89
imp 16045 16131
imp 16132 89
imp 16133 4434
imp 16134 89
imp 16135 89
imp 3102 16136
imp 16137 89
imp 16138 89
all 16139
imp 16140 89
imp 16141 89
all 16142
imp 16143 89
imp 16144 129
imp 15607 16145
all 16146
+ 3075 1
= 16148 400
imp 16149 89
all 16150
imp 16151 89
imp 16152 212
= 3031 2357
imp 16154 89
all 16155
imp 16156 89
= 4500 2720
= 190 6738
imp 16159 89
all 16160
imp 16161 89
imp 16162 2454
all 16163
all 16164
* 10516 5
s 16166
= 2719 16167
imp 16168 89
all 16169
imp 16170 89
* 1 16167
+ 16172 400
= 17 16173
imp 16174 89
all 16175
imp 16176 89
imp 16177 89
imp 16171 16178
imp 16179 89
imp 16180 89
imp 16165 16181
imp 16182 89
imp 16183 89
imp 2430 16184
imp 16185 89
imp 16186 89
all 16187
imp 16188 89
imp 16189 89
all 16190
imp 16191 89
imp 16192 4552
imp 16193 89
imp 16194 89
imp 16158 16195
imp 16196 89
imp 16197 89
all 16198
imp 16199 89
imp 16200 89
all 16201
imp 16202 89
imp 16203 89
all 16204
imp 16205 89
imp 16206 89
all 16207
imp 16208 89
imp 16157 16209
imp 16210 89
imp 16153 16211
imp 16212 89
imp 16213 4434
imp 16214 89
imp 16215 89
imp 3765 16216
imp 16217 89
imp 16218 89
all 16219
imp 16220 89
imp 16221 89
all 16222
imp 16223 89
imp 16224 129
imp 15731 16225
all 16226
all 16227
spec 4589 148 5750
spec 16228 133 16229
spec 16147 17 16230
spec 16040 1 16231
mp 4710 16232 5750
mp 4894 16233 5750
mp 142 15971 16234
imp 12151 2991
imp 16236 89
imp 16237 89
imp 2430 16238
imp 16239 89
imp 16240 89
all 16241
imp 16242 89
imp 16243 89
all 16244
imp 16245 89
imp 16027 4950
imp 16247 89
imp 16248 89
imp 3224 16249
imp 16250 89
imp 16251 89
all 16252
imp 16253 89
imp 16254 89
all 16255
imp 16256 89
imp 12407 6275
imp 16258 89
imp 16259 89
imp 2430 16260
imp 16261 89
imp 16262 89
all 16263
imp 16264 89
imp 16265 89
all 16266
imp 16267 89
imp 16268 129
imp 16257 16269
imp 16133 4950
imp 16271 89
imp 16272 89
imp 3102 16273
imp 16274 89
imp 16275 89
all 16276
imp 16277 89
imp 16278 89
all 16279
imp 16280 89
imp 12445 129
imp 16281 16282
all 16283
imp 16213 4950
imp 16285 89
imp 16286 89
imp 3765 16287
imp 16288 89
imp 16289 89
all 16290
imp 16291 89
imp 16292 89
all 16293
imp 16294 89
imp 2620 12500
all 16296
all 16297
imp 16298 2639
imp 16299 89
imp 16300 89
imp 2430 16301
imp 16302 89
imp 16303 89
all 16304
imp 16305 89
imp 16306 89
all 16307
imp 16308 89
imp 16309 129
imp 16295 16310
all 16311
all 16312
spec 4966 148 5750
spec 16313 133 16314
spec 16284 1 16315
spec 16270 5 16316
mp 4894 16317 5750
mp 16246 16318 5750
mp 225 16235 16319
mp 138 5750 16320
intro 16321
gen 16322
mp 15922 15969 16323
intro 16324
dne 16325
intro 16326
intro 16327
gen 16328
gen 16329
gen 16330
gen 16331
mp 4972 15920 16332
intro 16333
imp 6405 2454
all 16335
all 16336
imp 16337 15240
imp 16338 89
imp 16339 89
imp 2430 16340
imp 16341 89
imp 16342 89
all 16343
imp 16344 89
imp 16345 89
all 16346
imp 16347 89
imp 15551 4950
imp 16349 89
imp 16350 89
imp 16348 16351
imp 16352 89
imp 16353 89
all 16354
imp 16355 89
imp 16356 89
all 16357
imp 16358 89
imp 4940 129
imp 16359 16360
all 16361
all 16362
imp 4965 16363
all 16364
= 2719 0
imp 16366 89
all 16367
imp 16368 89
imp 16369 212
= 2 400
imp 16371 89
all 16372
imp 16373 89
= 3817 726
imp 3944 4603
imp 16376 89
imp 16377 89
imp 16375 16378
imp 16379 89
imp 16380 89
all 16381
imp 16382 89
imp 16383 89
all 16384
imp 16385 89
imp 16386 89
all 16387
imp 16388 89
imp 16389 89
all 16390
imp 16391 89
imp 16374 16392
imp 16393 89
imp 16370 16394
imp 16395 89
imp 16396 4950
imp 16397 89
imp 16398 89
imp 3866 16399
imp 16400 89
imp 16401 89
all 16402
imp 16403 89
imp 16404 89
all 16405
imp 16406 89
imp 12115 129
imp 16407 16408
all 16409
all 16410
ind 4965
imp 1259 142
spec 131 5 5750
spec 16413 1 16414
imp 2434 3617
all 16416
all 16417
imp 16418 2579
imp 16419 89
imp 16420 89
imp 2430 16421
imp 16422 89
imp 16423 89
all 16424
imp 16425 89
imp 16426 89
all 16427
imp 16428 89
imp 16429 763
spec 3589 17 5750
spec 16430 1 16431
mp 12115 16432 5750
subst 776 1 51 16433 9621
= 4494 0
imp 16435 89
all 16436
imp 16437 89
imp 16438 212
= 2 548
imp 16440 89
all 16441
imp 16442 89
= 3817 908
imp 4525 4603
imp 16445 89
imp 16446 89
imp 16444 16447
imp 16448 89
imp 16449 89
all 16450
imp 16451 89
imp 16452 89
all 16453
imp 16454 89
imp 16455 89
all 16456
imp 16457 89
imp 16458 89
all 16459
imp 16460 89
imp 16443 16461
imp 16462 89
imp 16439 16463
imp 16464 89
imp 16465 4434
imp 16466 89
imp 16467 89
imp 3866 16468
imp 16469 89
imp 16470 89
all 16471
imp 16472 89
imp 16473 89
all 16474
imp 16475 89
imp 16476 763
spec 4637 17 5750
spec 16477 5 16478
mp 16407 16479 5750
subst 1259 51 1 16434 16480
mp 125 16415 16481
intro 16482
intro 16483
gen 16484
gen 16485
mp 16411 16412 16486
imp 12162 89
all 16488
imp 719 12200
all 16490
all 16491
imp 16492 2509
imp 16493 89
imp 16494 89
imp 2430 16495
imp 16496 89
imp 16497 89
all 16498
imp 16499 89
imp 16500 89
all 16501
imp 16502 89
imp 16503 89
all 16504
imp 16505 89
spec 3556 133 5750
spec 16506 17 16507
imp 16038 89
all 16509
= 10664 148
imp 16511 89
all 16512
imp 16513 89
imp 16514 212
= 149 908
imp 16516 89
all 16517
imp 16518 89
= 3042 2292
imp 16085 3109
imp 16521 89
imp 16522 89
imp 16520 16523
imp 16524 89
imp 16525 89
all 16526
imp 16527 89
imp 16528 89
all 16529
imp 16530 89
imp 16531 89
all 16532
imp 16533 89
imp 16534 89
all 16535
imp 16536 89
imp 16519 16537
imp 16538 89
imp 16515 16539
imp 16540 89
imp 16541 4434
imp 16542 89
imp 16543 89
imp 3002 16544
imp 16545 89
imp 16546 89
all 16547
imp 16548 89
imp 16549 89
all 16550
imp 16551 89
imp 16552 89
all 16553
imp 16554 89
spec 4449 148 5750
spec 16555 133 16556
imp 2708 3262
= 6547 548
imp 16559 89
all 16560
imp 16561 89
imp 16562 212
imp 16563 89
imp 16558 16564
imp 16565 89
imp 16566 89
all 16567
= 25 726
imp 16569 89
all 16570
imp 16571 89
imp 16572 3286
= 7571 17
imp 16574 89
all 16575
imp 16576 89
imp 16577 212
imp 16578 89
imp 16573 16579
imp 16580 89
imp 16581 89
all 16582
imp 16583 89
spec 4647 400 5750
spec 16584 148 16585
* 5 17
+ 16587 1
= 16588 148
imp 16589 89
all 16590
imp 16591 89
= 3031 16587
imp 16593 89
all 16594
imp 16595 89
= 2704 1384
imp 16597 89
all 16598
imp 16599 89
+ 1384 1
= 16601 5
imp 16602 89
all 16603
imp 16604 89
imp 16605 11411
imp 16600 16606
= 6547 17
imp 16608 89
all 16609
imp 16610 89
imp 129 6551
imp 16611 16612
all 16613
spec 146 148 5750
spec 16614 64 16615
spec 16607 133 16616
= 148 64
imp 6017 11411
spec 131 148 5750
spec 16619 64 16620
= 598 5148
imp 16622 89
all 16623
imp 16624 89
+ 5153 148
= 17 16626
imp 16627 89
all 16628
imp 16629 89
imp 16630 89
imp 16625 16631
imp 16632 89
imp 16633 89
imp 5145 16634
imp 16635 89
imp 16636 89
imp 2430 16637
imp 16638 89
imp 16639 89
all 16640
imp 16641 89
imp 16642 89
all 16643
imp 16644 89
= 10664 4763
imp 16646 89
all 16647
imp 16648 89
imp 16649 212
+ 4763 1
= 16651 908
imp 16652 89
all 16653
imp 16654 89
+ 2285 51
+ 16656 133
= 16657 2292
+ 6603 51
= 190 16659
imp 16660 89
all 16661
imp 16662 89
imp 16663 2454
all 16664
all 16665
s 4806
* 16667 5
s 16668
= 598 16669
imp 16670 89
all 16671
imp 16672 89
* 1 16669
+ 16674 148
= 17 16675
imp 16676 89
all 16677
imp 16678 89
imp 16679 89
imp 16673 16680
imp 16681 89
imp 16682 89
imp 16666 16683
imp 16684 89
imp 16685 89
imp 2430 16686
imp 16687 89
imp 16688 89
all 16689
imp 16690 89
imp 16691 89
all 16692
imp 16693 89
imp 16694 3106
imp 16695 89
imp 16696 89
imp 16085 16697
imp 16698 89
imp 16699 89
imp 16658 16700
imp 16701 89
imp 16702 89
all 16703
imp 16704 89
imp 16705 89
all 16706
imp 16707 89
imp 16708 89
all 16709
imp 16710 89
imp 16711 89
all 16712
imp 16713 89
imp 16655 16714
imp 16715 89
imp 16650 16716
imp 16717 89
= 548 59
imp 16719 89
imp 16718 16720
imp 16721 89
imp 16722 89
imp 16645 16723
imp 16724 89
imp 16725 89
all 16726
imp 16727 89
imp 16728 89
all 16729
imp 16730 89
+ 2720 51
= 190 16732
imp 16733 89
all 16734
imp 16735 89
imp 16736 2454
all 16737
all 16738
s 16656
* 16740 5
s 16741
= 598 16742
imp 16743 89
all 16744
imp 16745 89
* 1 16742
+ 16747 148
= 17 16748
imp 16749 89
all 16750
imp 16751 89
imp 16752 89
imp 16746 16753
imp 16754 89
imp 16755 89
imp 16739 16756
imp 16757 89
imp 16758 89
imp 2430 16759
imp 16760 89
imp 16761 89
all 16762
imp 16763 89
imp 16764 89
all 16765
imp 16766 89
= 16148 4803
imp 16768 89
all 16769
imp 16770 89
imp 16771 212
+ 4803 1
= 16773 2357
imp 16774 89
all 16775
imp 16776 89
+ 4814 133
= 16778 2720
+ 6647 51
= 190 16780
imp 16781 89
all 16782
imp 16783 89
imp 16784 2454
all 16785
all 16786
+ 2711 51
s 16788
* 16789 5
s 16790
= 598 16791
imp 16792 89
all 16793
imp 16794 89
* 1 16791
+ 16796 148
= 17 16797
imp 16798 89
all 16799
imp 16800 89
imp 16801 89
imp 16795 16802
imp 16803 89
imp 16804 89
imp 16787 16805
imp 16806 89
imp 16807 89
imp 2430 16808
imp 16809 89
imp 16810 89
all 16811
imp 16812 89
imp 16813 89
all 16814
imp 16815 89
imp 16816 3106
imp 16817 89
imp 16818 89
imp 16192 16819
imp 16820 89
imp 16821 89
imp 16779 16822
imp 16823 89
imp 16824 89
all 16825
imp 16826 89
imp 16827 89
all 16828
imp 16829 89
imp 16830 89
all 16831
imp 16832 89
imp 16833 89
all 16834
imp 16835 89
imp 16777 16836
imp 16837 89
imp 16772 16838
imp 16839 89
= 555 59
imp 16841 89
imp 16840 16842
imp 16843 89
imp 16844 89
imp 16767 16845
imp 16846 89
imp 16847 89
all 16848
imp 16849 89
imp 16850 89
all 16851
imp 16852 89
= 10885 555
imp 16005 16854
= 7571 555
imp 16856 89
all 16857
imp 16858 89
imp 16859 1051
imp 16860 89
imp 16855 16861
imp 16862 89
= 16148 908
imp 16864 89
all 16865
imp 16866 89
imp 16867 212
+ 908 1
= 16869 2357
imp 16870 89
all 16871
imp 16872 89
+ 2292 133
= 16874 2720
= 598 16060
imp 16876 89
all 16877
imp 16878 89
+ 16065 148
= 17 16880
imp 16881 89
all 16882
imp 16883 89
imp 16884 89
imp 16879 16885
imp 16886 89
imp 16887 89
imp 16058 16888
imp 16889 89
imp 16890 89
imp 2430 16891
imp 16892 89
imp 16893 89
all 16894
imp 16895 89
imp 16896 89
all 16897
imp 16898 89
imp 16899 3106
imp 16900 89
imp 16901 89
imp 16192 16902
imp 16903 89
imp 16904 89
imp 16875 16905
imp 16906 89
imp 16907 89
all 16908
imp 16909 89
imp 16910 89
all 16911
imp 16912 89
imp 16913 89
all 16914
imp 16915 89
imp 16916 89
all 16917
imp 16918 89
imp 16873 16919
imp 16920 89
imp 16868 16921
imp 16922 89
imp 16923 4434
imp 16924 89
imp 16925 89
imp 4549 16926
imp 16927 89
imp 16928 89
all 16929
imp 16930 89
imp 16931 89
all 16932
imp 16933 89
= 400 59
imp 16934 16935
imp 16863 16936
imp 16853 16937
+ 3917 1
= 16939 4755
imp 16940 89
all 16941
imp 16942 89
imp 16943 212
+ 4755 1
= 16945 2285
imp 16946 89
all 16947
imp 16948 89
+ 16732 133
= 16950 2749
= 190 6855
imp 16952 89
all 16953
imp 16954 89
imp 16955 2454
all 16956
all 16957
* 10672 5
s 16959
= 2719 16960
imp 16961 89
all 16962
imp 16963 89
* 1 16960
+ 16965 400
= 17 16966
imp 16967 89
all 16968
imp 16969 89
imp 16970 89
imp 16964 16971
imp 16972 89
imp 16973 89
imp 16958 16974
imp 16975 89
imp 16976 89
imp 2430 16977
imp 16978 89
imp 16979 89
all 16980
imp 16981 89
imp 16982 89
all 16983
imp 16984 89
+ 6738 51
= 190 16986
imp 16987 89
all 16988
imp 16989 89
imp 16990 2454
all 16991
all 16992
s 16659
* 16994 5
s 16995
= 598 16996
imp 16997 89
all 16998
imp 16999 89
* 1 16996
+ 17001 148
= 17 17002
imp 17003 89
all 17004
imp 17005 89
imp 17006 89
imp 17000 17007
imp 17008 89
imp 17009 89
imp 16993 17010
imp 17011 89
imp 17012 89
imp 2430 17013
imp 17014 89
imp 17015 89
all 17016
imp 17017 89
imp 17018 89
all 17019
imp 17020 89
imp 17021 3106
imp 17022 89
imp 17023 89
imp 16985 17024
imp 17025 89
imp 17026 89
imp 16951 17027
imp 17028 89
imp 17029 89
all 17030
imp 17031 89
imp 17032 89
all 17033
imp 17034 89
imp 17035 89
all 17036
imp 17037 89
imp 17038 89
all 17039
imp 17040 89
imp 16949 17041
imp 17042 89
imp 16944 17043
imp 17044 89
= 726 59
imp 17046 89
imp 17045 17047
imp 17048 89
imp 17049 89
imp 4842 17050
imp 17051 89
imp 17052 89
all 17053
imp 17054 89
imp 17055 89
all 17056
imp 17057 89
+ 555 5
= 17059 726
imp 16049 17060
= 16869 726
imp 17062 89
all 17063
imp 17064 89
imp 17065 1051
imp 17066 89
imp 17061 17067
imp 17068 89
= 16939 2357
imp 17070 89
all 17071
imp 17072 89
imp 17073 212
+ 2357 1
= 17075 2285
imp 17076 89
all 17077
imp 17078 89
+ 2720 133
= 17080 2749
= 598 16167
imp 17082 89
all 17083
imp 17084 89
+ 16172 148
= 17 17086
imp 17087 89
all 17088
imp 17089 89
imp 17090 89
imp 17085 17091
imp 17092 89
imp 17093 89
imp 16165 17094
imp 17095 89
imp 17096 89
imp 2430 17097
imp 17098 89
imp 17099 89
all 17100
imp 17101 89
imp 17102 89
all 17103
imp 17104 89
imp 17105 3106
imp 17106 89
imp 17107 89
imp 16985 17108
imp 17109 89
imp 17110 89
imp 17081 17111
imp 17112 89
imp 17113 89
all 17114
imp 17115 89
imp 17116 89
all 17117
imp 17118 89
imp 17119 89
all 17120
imp 17121 89
imp 17122 89
all 17123
imp 17124 89
imp 17079 17125
imp 17126 89
imp 17074 17127
imp 17128 89
imp 17129 4434
imp 17130 89
imp 17131 89
imp 2784 17132
imp 17133 89
imp 17134 89
all 17135
imp 17136 89
imp 17137 89
all 17138
imp 17139 89
imp 17140 16719
imp 17069 17141
imp 17058 17142
all 17143
= 190 16788
imp 17145 89
all 17146
imp 17147 89
imp 17148 2454
all 17149
all 17150
s 16732
* 17152 5
s 17153
= 598 17154
imp 17155 89
all 17156
imp 17157 89
* 1 17154
+ 17159 148
= 17 17160
imp 17161 89
all 17162
imp 17163 89
imp 17164 89
imp 17158 17165
imp 17166 89
imp 17167 89
imp 17151 17168
imp 17169 89
imp 17170 89
imp 2430 17171
imp 17172 89
imp 17173 89
all 17174
imp 17175 89
imp 17176 89
all 17177
imp 17178 89
+ 2757 1
= 17180 16656
imp 17181 89
all 17182
imp 17183 89
imp 17184 212
+ 16656 1
= 17186 2292
imp 17187 89
all 17188
imp 17189 89
+ 4806 133
= 17191 2711
= 190 6968
imp 17193 89
all 17194
imp 17195 89
imp 17196 2454
all 17197
all 17198
* 13906 5
s 17200
= 2719 17201
imp 17202 89
all 17203
imp 17204 89
* 1 17201
+ 17206 400
= 17 17207
imp 17208 89
all 17209
imp 17210 89
imp 17211 89
imp 17205 17212
imp 17213 89
imp 17214 89
imp 17199 17215
imp 17216 89
imp 17217 89
imp 2430 17218
imp 17219 89
imp 17220 89
all 17221
imp 17222 89
imp 17223 89
all 17224
imp 17225 89
+ 6855 51
= 190 17227
imp 17228 89
all 17229
imp 17230 89
imp 17231 2454
all 17232
all 17233
s 16780
* 17235 5
s 17236
= 598 17237
imp 17238 89
all 17239
imp 17240 89
* 1 17237
+ 17242 148
= 17 17243
imp 17244 89
all 17245
imp 17246 89
imp 17247 89
imp 17241 17248
imp 17249 89
imp 17250 89
imp 17234 17251
imp 17252 89
imp 17253 89
imp 2430 17254
imp 17255 89
imp 17256 89
all 17257
imp 17258 89
imp 17259 89
all 17260
imp 17261 89
imp 17262 3106
imp 17263 89
imp 17264 89
imp 17226 17265
imp 17266 89
imp 17267 89
imp 17192 17268
imp 17269 89
imp 17270 89
all 17271
imp 17272 89
imp 17273 89
all 17274
imp 17275 89
imp 17276 89
all 17277
imp 17278 89
imp 17279 89
all 17280
imp 17281 89
imp 17190 17282
imp 17283 89
imp 17185 17284
imp 17285 89
imp 17286 4474
imp 17287 89
imp 17288 89
imp 17179 17289
imp 17290 89
imp 17291 89
all 17292
imp 17293 89
imp 17294 89
all 17295
imp 17296 89
+ 726 5
= 17298 908
imp 16873 17299
= 17075 908
imp 17301 89
all 17302
imp 17303 89
imp 17304 1051
imp 17305 89
imp 17300 17306
imp 17307 89
= 17180 2285
imp 17309 89
all 17310
imp 17311 89
imp 17312 212
+ 2285 1
= 17314 2292
imp 17315 89
all 17316
imp 17317 89
+ 2749 133
= 17319 2711
= 598 16960
imp 17321 89
all 17322
imp 17323 89
+ 16965 148
= 17 17325
imp 17326 89
all 17327
imp 17328 89
imp 17329 89
imp 17324 17330
imp 17331 89
imp 17332 89
imp 16958 17333
imp 17334 89
imp 17335 89
imp 2430 17336
imp 17337 89
imp 17338 89
all 17339
imp 17340 89
imp 17341 89
all 17342
imp 17343 89
imp 17344 3106
imp 17345 89
imp 17346 89
imp 17226 17347
imp 17348 89
imp 17349 89
imp 17320 17350
imp 17351 89
imp 17352 89
all 17353
imp 17354 89
imp 17355 89
all 17356
imp 17357 89
imp 17358 89
all 17359
imp 17360 89
imp 17361 89
all 17362
imp 17363 89
imp 17318 17364
imp 17365 89
imp 17313 17366
imp 17367 89
imp 17368 4434
imp 17369 89
imp 17370 89
imp 11121 17371
imp 17372 89
imp 17373 89
all 17374
imp 17375 89
imp 17376 89
all 17377
imp 17378 89
imp 17379 4433
imp 17308 17380
imp 17297 17381
all 17382
all 17383
+ 2721 1
= 17385 4792
imp 17386 89
all 17387
imp 17388 89
imp 17389 212
= 4798 2720
imp 17391 89
all 17392
imp 17393 89
= 4804 6603
= 190 7049
imp 17396 89
all 17397
imp 17398 89
imp 17399 2454
all 17400
all 17401
* 14087 5
s 17403
= 2719 17404
imp 17405 89
all 17406
imp 17407 89
* 1 17404
+ 17409 400
= 17 17410
imp 17411 89
all 17412
imp 17413 89
imp 17414 89
imp 17408 17415
imp 17416 89
imp 17417 89
imp 17402 17418
imp 17419 89
imp 17420 89
imp 2430 17421
imp 17422 89
imp 17423 89
all 17424
imp 17425 89
imp 17426 89
all 17427
imp 17428 89
imp 17429 4845
imp 17430 89
imp 17431 89
imp 17395 17432
imp 17433 89
imp 17434 89
all 17435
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
imp 17394 17446
imp 17447 89
imp 17390 17448
imp 17449 89
imp 17450 4474
imp 17451 89
imp 17452 89
imp 4791 17453
imp 17454 89
imp 17455 89
all 17456
imp 17457 89
imp 17458 89
all 17459
imp 17460 89
= 149 2285
imp 17462 89
all 17463
imp 17464 89
= 156 2357
imp 17465 17466
= 17314 148
imp 17468 89
all 17469
imp 17470 89
imp 17471 1051
imp 17472 89
imp 17467 17473
imp 17474 89
= 17385 548
imp 17476 89
all 17477
imp 17478 89
imp 17479 212
= 2704 2720
imp 17481 89
all 17482
imp 17483 89
= 2709 6603
imp 17429 3348
imp 17486 89
imp 17487 89
imp 17485 17488
imp 17489 89
imp 17490 89
all 17491
imp 17492 89
imp 17493 89
all 17494
imp 17495 89
imp 17496 89
all 17497
imp 17498 89
imp 17499 89
all 17500
imp 17501 89
imp 17484 17502
imp 17503 89
imp 17480 17504
imp 17505 89
imp 17506 4434
imp 17507 89
imp 17508 89
imp 2919 17509
imp 17510 89
imp 17511 89
all 17512
imp 17513 89
imp 17514 89
all 17515
imp 17516 89
imp 17517 4433
imp 17475 17518
imp 17461 17519
all 17520
all 17521
all 17522
spec 4901 548 5750
spec 17523 400 17524
spec 17384 148 17525
spec 17144 1 17526
spec 16938 5 17527
= 16148 133
imp 17529 89
all 17530
imp 17531 89
imp 17532 212
= 134 2357
imp 17534 89
all 17535
imp 17536 89
= 3161 2720
imp 16192 3227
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
imp 17559 16842
imp 17560 89
imp 17561 89
imp 2691 17562
imp 17563 89
imp 17564 89
all 17565
imp 17566 89
imp 17567 89
all 17568
imp 17569 89
= 2521 1
= 1 4792
+ 1 548
= 2704 17573
spec 15 400 5750
spec 17574 51 17575
refl 10841
law 17577
subst 17572 10841 10829 17576 17578
= 4792 1
+ 548 0
s 17581
= 17582 214
add0 400
law 17584
refl 10845
law 17586
subst 17583 10844 400 17585 17587
addS 400 0
law 17589
subst 17580 10845 599 17588 17590
subst 17572 10841 599 17591 17578
subst 17571 10841 10829 17576 17592
subst 17571 10829 10841 17579 17593
subst 17570 599 10841 17594 5750
mp 16731 17528 17595
mp 16566 17596 5750
mp 16281 17597 5750
mp 16618 16621 17598
mp 16596 16617 17599
* 555 133
+ 17601 1
= 17602 148
imp 17603 89
all 17604
imp 17605 89
= 16588 17601
imp 17607 89
all 17608
imp 17609 89
* 726 148
= 16601 17611
imp 17612 89
all 17613
imp 17614 89
+ 17611 1
= 17616 5
imp 17617 89
all 17618
imp 17619 89
imp 17620 16605
imp 17615 17621
+ 11914 1
= 17623 17
imp 17624 89
all 17625
imp 17626 89
= 17623 5
imp 17628 89
all 17629
imp 17630 89
imp 129 17631
imp 17627 17632
all 17633
spec 146 64 5750
spec 17634 7218 17635
spec 17622 133 17636
* 726 5
= 16601 17638
imp 17639 89
all 17640
imp 17641 89
imp 142 17642
imp 16572 17643
= 134 908
imp 17645 89
all 17646
imp 17647 89
* 908 5
= 1216 17649
imp 17650 89
all 17651
imp 17652 89
imp 129 17653
imp 17648 17654
all 17655
spec 177 548 8595
spec 17656 5 17657
spec 17644 17 17658
imp 16005 2705
imp 16859 212
imp 17661 89
imp 17660 17662
imp 17663 89
= 8 726
imp 17665 89
all 17666
imp 17667 89
imp 17664 17668
= 25 908
imp 17670 89
all 17671
imp 17672 89
imp 17673 17665
= 16869 17
imp 17675 89
all 17676
imp 17677 89
imp 17678 212
imp 17679 89
imp 17674 17680
imp 17681 89
= 8 908
imp 17683 89
all 17684
imp 17685 89
imp 17682 17686
all 17687
spec 4905 548 5750
spec 17688 400 17689
spec 17669 1 17690
mp 16566 17691 5750
mp 3289 17659 17692
imp 12434 3056
imp 17694 89
imp 17695 89
imp 2430 17696
imp 17697 89
imp 17698 89
all 17699
imp 17700 89
imp 17701 89
all 17702
imp 17703 89
imp 16923 4474
imp 17705 89
imp 17706 89
imp 4549 17707
imp 17708 89
imp 17709 89
all 17710
imp 17711 89
imp 17712 89
all 17713
imp 17714 89
imp 2853 12500
all 17716
all 17717
imp 17718 6939
imp 17719 89
imp 17720 89
imp 2430 17721
imp 17722 89
imp 17723 89
all 17724
imp 17725 89
imp 17726 89
all 17727
imp 17728 89
imp 17729 142
imp 17715 17730
imp 17129 4950
imp 17732 89
imp 17733 89
imp 2784 17734
imp 17735 89
imp 17736 89
all 17737
imp 17738 89
imp 17739 89
all 17740
imp 17741 89
imp 3071 12642
all 17743
all 17744
imp 17745 6005
imp 17746 89
imp 17747 89
imp 2430 17748
imp 17749 89
imp 17750 89
all 17751
imp 17752 89
imp 17753 89
all 17754
imp 17755 89
imp 17756 129
imp 17742 17757
all 17758
spec 17759 5 5750
spec 17731 17 17760
mp 16281 17761 5750
mp 17704 17762 5750
mp 411 17693 17763
mp 17610 17637 17764
= 7218 133
= 17601 1
imp 17767 17620
spec 131 7218 5750
spec 17768 133 17769
* 17 548
= 1 17601
* 555 1
* 1 555
= 17773 17774
spec 66 548 5750
spec 17775 17 17776
refl 7218
law 17778
subst 17772 7218 17771 17777 17779
imp 7255 12285
all 17781
all 17782
= 4494 7261
imp 17784 89
all 17785
imp 17786 89
+ 7266 548
= 17 17788
imp 17789 89
all 17790
imp 17791 89
imp 17792 89
imp 17787 17793
imp 17794 89
imp 17795 89
imp 17783 17796
imp 17797 89
imp 17798 89
imp 2430 17799
imp 17800 89
imp 17801 89
all 17802
imp 17803 89
imp 17804 89
all 17805
imp 17806 89
= 4494 2859
imp 17808 89
all 17809
imp 17810 89
+ 2864 548
= 17 17812
imp 17813 89
all 17814
imp 17815 89
imp 17816 89
imp 17811 17817
imp 17818 89
imp 17819 89
imp 17718 17820
imp 17821 89
imp 17822 89
imp 2430 17823
imp 17824 89
imp 17825 89
all 17826
imp 17827 89
imp 17828 89
all 17829
imp 17830 89
imp 4251 12500
all 17832
all 17833
= 701 4257
imp 17835 89
all 17836
imp 17837 89
+ 4262 133
= 17 17839
imp 17840 89
all 17841
imp 17842 89
imp 17843 89
imp 17838 17844
imp 17845 89
imp 17846 89
imp 17834 17847
imp 17848 89
imp 17849 89
imp 2430 17850
imp 17851 89
imp 17852 89
all 17853
imp 17854 89
imp 17855 89
all 17856
imp 17857 89
* 133 555
= 1 17859
imp 17858 17860
imp 17831 17861
imp 17745 3091
imp 17863 89
imp 17864 89
imp 2430 17865
imp 17866 89
imp 17867 89
all 17868
imp 17869 89
imp 17870 89
all 17871
imp 17872 89
imp 3985 12642
all 17874
all 17875
= 701 3991
imp 17877 89
all 17878
imp 17879 89
+ 3996 133
= 17 17881
imp 17882 89
all 17883
imp 17884 89
imp 17885 89
imp 17880 17886
imp 17887 89
imp 17888 89
imp 17876 17889
imp 17890 89
imp 17891 89
imp 2430 17892
imp 17893 89
imp 17894 89
all 17895
imp 17896 89
imp 17897 89
all 17898
imp 17899 89
= 1 3602
imp 17900 17901
imp 17873 17902
all 17903
imp 2620 12714
all 17905
all 17906
imp 17907 2680
imp 17908 89
imp 17909 89
imp 2430 17910
imp 17911 89
imp 17912 89
all 17913
imp 17914 89
imp 17915 89
all 17916
imp 17917 89
imp 4910 12714
all 17919
all 17920
imp 17921 4929
imp 17922 89
imp 17923 89
imp 2430 17924
imp 17925 89
imp 17926 89
all 17927
imp 17928 89
imp 17929 89
all 17930
imp 17931 89
= 1 3661
imp 17932 17933
imp 17918 17934
all 17935
all 17936
spec 4947 548 5750
spec 17937 400 17938
spec 17904 17 17939
spec 17862 133 17940
mp 17704 17941 5750
mp 17807 17942 5750
subst 7675 17771 7218 17780 17943
subst 7669 133 7218 17944 7671
mp 17766 17770 17945
mp 17606 17765 17946
mp 16592 17600 17947
mp 4740 5750 17948
intro 17949
gen 17950
mp 16568 16586 17951
intro 17952
dne 17953
mp 153 5750 17954
intro 17955
gen 17956
mp 16510 16557 17957
intro 17958
dne 17959
mp 138 5750 17960
intro 17961
gen 17962
mp 16489 16508 17963
intro 17964
dne 17965
intro 17966
intro 17967
gen 17968
gen 17969
intro 17970
gen 17971
mp 16365 16487 17972
gen 17973
mp 4967 16334 17974
intro 17975
* 148 548
s 17977
+ 17978 1
= 17979 4915
imp 17980 89
all 17981
imp 17982 89
+ 4920 17977
= 17 17984
imp 17985 89
all 17986
imp 17987 89
imp 17988 89
imp 17983 17989
imp 17990 89
imp 17991 89
imp 4913 17992
imp 17993 89
imp 17994 89
imp 2430 17995
imp 17996 89
imp 17997 89
all 17998
imp 17999 89
imp 18000 89
all 18001
imp 18002 89
imp 6370 3676
all 18004
all 18005
imp 18006 6390
imp 18007 89
imp 18008 89
imp 2430 18009
imp 18010 89
imp 18011 89
all 18012
imp 18013 89
imp 18014 89
all 18015
imp 18016 89
imp 18006 13113
imp 18018 89
imp 18019 89
imp 2430 18020
imp 18021 89
imp 18022 89
all 18023
imp 18024 89
imp 18025 89
all 18026
imp 18027 89
imp 18028 125
imp 18017 18029
imp 6405 12200
all 18031
all 18032
imp 18033 15240
imp 18034 89
imp 18035 89
imp 2430 18036
imp 18037 89
imp 18038 89
all 18039
imp 18040 89
imp 18041 89
all 18042
imp 18043 89
imp 18033 6425
imp 18045 89
imp 18046 89
imp 2430 18047
imp 18048 89
imp 18049 89
all 18050
imp 18051 89
imp 18052 89
all 18053
imp 18054 89
imp 18055 125
imp 18044 18056
all 18057
imp 2620 12285
all 18059
all 18060
imp 18061 2680
imp 18062 89
imp 18063 89
imp 2430 18064
imp 18065 89
imp 18066 89
all 18067
imp 18068 89
imp 18069 89
all 18070
imp 18071 89
imp 18061 2639
imp 18073 89
imp 18074 89
imp 2430 18075
imp 18076 89
imp 18077 89
all 18078
imp 18079 89
imp 18080 89
all 18081
imp 18082 89
imp 18083 125
imp 18072 18084
all 18085
all 18086
spec 3659 133 5750
spec 18087 189 18088
spec 18058 1 18089
spec 18030 4941 18090
mp 4940 18091 5750
s 17859
+ 18093 1
= 18094 6376
imp 18095 89
all 18096
imp 18097 89
+ 6381 17859
= 17 18099
imp 18100 89
all 18101
imp 18102 89
imp 18103 89
imp 18098 18104
imp 18105 89
imp 18106 89
imp 18006 18107
imp 18108 89
imp 18109 89
imp 2430 18110
imp 18111 89
imp 18112 89
all 18113
imp 18114 89
imp 18115 89
all 18116
imp 18117 89
imp 12162 18118
imp 2525 12200
all 18120
all 18121
* 133 726
s 18123
+ 18124 1
= 18125 2534
imp 18126 89
all 18127
imp 18128 89
+ 2539 18123
= 17 18130
imp 18131 89
all 18132
imp 18133 89
imp 18134 89
imp 18129 18135
imp 18136 89
imp 18137 89
imp 18122 18138
imp 18139 89
imp 18140 89
imp 2430 18141
imp 18142 89
imp 18143 89
all 18144
imp 18145 89
imp 18146 89
all 18147
imp 18148 89
imp 16503 18149
all 18150
spec 3551 133 5750
spec 18151 17 18152
spec 18119 5 18153
mp 3654 18154 5750
mp 18003 18092 18155
intro 18156
intro 18157
gen 18158
gen 18159
gen 18160
gen 18161
mp 4948 17976 18162
intro 18163
imp 138 89
= 13 17
spec 298 5 5750
+ 5 17
= 18168 1
mp 4639 5750 5750
intro 18170
intro 18171
mp 4642 5750 18172
intro 18173
dne 18174
imp 671 89
imp 18176 399
spec 227 17 5750
spec 18177 5 18178
mp 18165 18179 5750
mp 411 18175 18180
spec 15 1 5750
spec 14 5 18182
subst 18169 8 17 18181 18183
mp 18166 18167 18184
intro 18185
mp 300 5750 18186
intro 18187
mp 4640 5750 5750
intro 18189
intro 18190
mp 4642 5750 18191
intro 18192
dne 18193
mp 138 18194 5750
subst 776 1 0 18195 9621
spec 112 17 5750
subst 399 0 1 18196 18197
mp 300 5750 18198
intro 18199
mp 18165 18188 18200
intro 18201
dne 18202
intro 18203
gen 18204
gen 18205
gen 18206
mp 4906 18164 18207
intro 18208
imp 3738 6275
imp 18210 89
imp 18211 89
imp 2430 18212
imp 18213 89
imp 18214 89
all 18215
imp 18216 89
imp 18217 89
all 18218
imp 18219 89
imp 18220 89
all 18221
spec 2565 133 5750
= 133 69
imp 4472 89
all 18225
imp 6532 212
= 2317 2285
imp 15710 3397
imp 18229 89
imp 18230 89
imp 18228 18231
imp 18232 89
imp 18233 89
all 18234
imp 18235 89
imp 18236 89
all 18237
imp 18238 89
imp 18239 89
all 18240
imp 18241 89
imp 18242 89
all 18243
imp 18244 89
imp 16572 18245
imp 18246 89
imp 18227 18247
imp 18248 89
imp 18249 89
all 18250
imp 18251 89
spec 4375 400 5750
spec 18252 148 18253
= 148 384
= 5968 5137
imp 18256 89
all 18257
imp 18258 89
imp 18259 212
+ 5137 1
= 18261 726
imp 18262 89
all 18263
imp 18264 89
+ 4755 133
= 18266 2285
imp 17179 3106
imp 18268 89
imp 18269 89
imp 15710 18270
imp 18271 89
imp 18272 89
imp 18267 18273
imp 18274 89
imp 18275 89
all 18276
imp 18277 89
imp 18278 89
all 18279
imp 18280 89
imp 18281 89
all 18282
imp 18283 89
imp 18284 89
all 18285
imp 18286 89
imp 18265 18287
imp 18288 89
imp 18260 18289
imp 18290 89
imp 18291 89
all 18292
= 10664 17
imp 18294 89
all 18295
imp 18296 89
imp 18297 212
= 2317 2292
imp 16085 3397
imp 18300 89
imp 18301 89
imp 18299 18302
imp 18303 89
imp 18304 89
all 18305
imp 18306 89
imp 18307 89
all 18308
imp 18309 89
imp 18310 89
all 18311
imp 18312 89
imp 18313 89
all 18314
imp 18315 89
imp 17673 18316
imp 18317 89
imp 18298 18318
imp 18319 89
imp 18320 89
all 18321
imp 18322 89
spec 4375 548 5750
spec 18323 10841 18324
= 400 1243
= 548 1
* 2521 17
* 18328 1
* 2697 133
* 18330 5
= 18331 1
* 1 2521
* 17 18333
* 5 2697
* 133 18335
= 18336 1
* 5 148
* 17 18338
= 1 6084
* 133 1374
= 1120 18341
imp 16000 1051
imp 15710 11379
imp 18344 89
imp 18345 89
imp 16006 18346
imp 18347 89
imp 18348 89
all 18349
imp 18350 89
imp 18351 89
all 18352
imp 18353 89
imp 18354 89
all 18355
imp 18356 89
imp 18357 89
all 18358
imp 18359 89
imp 16005 18360
imp 18361 89
imp 18343 18362
imp 18363 89
imp 16935 89
imp 16923 18365
imp 18366 89
imp 18367 89
imp 4549 18368
imp 18369 89
imp 18370 89
all 18371
imp 18372 89
imp 18373 89
all 18374
imp 18375 89
imp 17129 16720
imp 18377 89
imp 18378 89
imp 2784 18379
imp 18380 89
imp 18381 89
all 18382
imp 18383 89
imp 18384 89
all 18385
imp 18386 89
imp 3074 14587
imp 18388 89
imp 18389 89
imp 2430 18390
imp 18391 89
imp 18392 89
all 18393
imp 18394 89
imp 18395 89
all 18396
imp 18397 89
= 148 274
imp 16133 18399
imp 18398 18400
imp 18387 18401
imp 17368 16842
imp 18403 89
imp 18404 89
imp 11121 18405
imp 18406 89
imp 18407 89
all 18408
imp 18409 89
imp 18410 89
all 18411
imp 18412 89
imp 16923 16935
imp 4549 18414
imp 18413 18415
all 18416
= 17385 2292
imp 18418 89
all 18419
imp 18420 89
imp 18421 212
+ 2292 1
= 18423 2720
imp 18424 89
all 18425
imp 18426 89
+ 2711 133
= 18428 6603
= 598 17201
imp 18430 89
all 18431
imp 18432 89
+ 17206 148
= 17 18434
imp 18435 89
all 18436
imp 18437 89
imp 18438 89
imp 18433 18439
imp 18440 89
imp 18441 89
imp 17199 18442
imp 18443 89
imp 18444 89
imp 2430 18445
imp 18446 89
imp 18447 89
all 18448
imp 18449 89
imp 18450 89
all 18451
imp 18452 89
imp 18453 3106
imp 18454 89
imp 18455 89
imp 17429 18456
imp 18457 89
imp 18458 89
imp 18429 18459
imp 18460 89
imp 18461 89
all 18462
imp 18463 89
imp 18464 89
all 18465
imp 18466 89
imp 18467 89
all 18468
imp 18469 89
imp 18470 89
all 18471
imp 18472 89
imp 18427 18473
imp 18474 89
imp 18422 18475
imp 18476 89
imp 18477 4474
imp 18478 89
imp 18479 89
imp 16109 18480
imp 18481 89
imp 18482 89
all 18483
imp 18484 89
imp 18485 89
all 18486
imp 18487 89
imp 17129 4433
imp 2784 18489
imp 18488 18490
all 18491
all 18492
+ 10200 1
= 18494 548
imp 18495 89
all 18496
imp 18497 89
imp 18498 212
= 2704 2749
imp 18500 89
all 18501
imp 18502 89
= 2709 6647
= 190 7121
imp 18505 89
all 18506
imp 18507 89
imp 18508 2454
all 18509
all 18510
* 14262 5
s 18512
= 2719 18513
imp 18514 89
all 18515
imp 18516 89
* 1 18513
+ 18518 400
= 17 18519
imp 18520 89
all 18521
imp 18522 89
imp 18523 89
imp 18517 18524
imp 18525 89
imp 18526 89
imp 18511 18527
imp 18528 89
imp 18529 89
imp 2430 18530
imp 18531 89
imp 18532 89
all 18533
imp 18534 89
imp 18535 89
all 18536
imp 18537 89
imp 18538 3348
imp 18539 89
imp 18540 89
imp 18504 18541
imp 18542 89
imp 18543 89
all 18544
imp 18545 89
imp 18546 89
all 18547
imp 18548 89
imp 18549 89
all 18550
imp 18551 89
imp 18552 89
all 18553
imp 18554 89
imp 18503 18555
imp 18556 89
imp 18499 18557
imp 18558 89
imp 18559 4474
imp 18560 89
imp 18561 89
imp 2919 18562
imp 18563 89
imp 18564 89
all 18565
imp 18566 89
imp 18567 89
all 18568
imp 18569 89
= 17180 148
imp 18571 89
all 18572
imp 18573 89
imp 18574 212
= 149 2292
imp 18576 89
all 18577
imp 18578 89
= 3042 2711
imp 17226 3109
imp 18581 89
imp 18582 89
imp 18580 18583
imp 18584 89
imp 18585 89
all 18586
imp 18587 89
imp 18588 89
all 18589
imp 18590 89
imp 18591 89
all 18592
imp 18593 89
imp 18594 89
all 18595
imp 18596 89
imp 18579 18597
imp 18598 89
imp 18575 18599
imp 18600 89
imp 18601 4433
imp 3002 18602
imp 18570 18603
all 18604
all 18605
all 18606
spec 4492 555 5750
spec 18607 548 18608
spec 18493 133 18609
spec 18417 17 18610
spec 18402 5 18611
mp 18376 18612 5750
mp 2884 18613 5750
mp 18364 18614 5750
subst 7669 133 69 18615 7671
* 400 384
= 18617 1
* 5 1379
= 1 18341
= 18341 1
* 16587 148
* 1384 1
* 17 274
= 18623 18624
* 169 1
* 133 59
= 18626 18627
all 18628
spec 86 5 5750
spec 18629 17 18630
spec 18625 148 18631
* 69 148
* 384 400
= 18634 10915
= 274 3632
spec 66 17 5750
spec 18636 5 18637
refl 18633
law 18639
subst 18635 69 16587 18638 18640
= 1 18634
* 133 70
= 1338 18643
* 1151 1
* 148 59
= 18645 18646
all 18647
spec 86 17 5750
spec 18648 5 18649
spec 18644 148 18650
subst 18642 18633 18339 18651 18640
subst 18621 18633 18622 18641 18652
subst 18621 18622 18619 18632 18653
refl 18339
law 18655
subst 18620 18339 18619 18654 18656
* 148 16587
* 400 1384
= 18659 1
* 5 167
* 17 3694
= 18662 70
refl 18661
law 18664
subst 18663 167 1379 12371 18665
* 18338 17
* 1374 1
* 17 1120
= 18668 18669
spec 18629 148 18630
spec 18670 17 18671
* 1151 17
* 7203 133
= 18674 3632
spec 12369 5 12370
refl 18673
law 18677
subst 18675 1151 18338 18676 18678
= 1 18674
* 7203 1
* 400 70
= 18681 18682
* 1976 1
* 548 59
= 18684 18685
all 18686
spec 86 148 5750
spec 18687 5 18688
spec 18683 17 18689
subst 18680 18673 18658 18690 18678
subst 18660 18673 18667 18679 18691
subst 18660 18667 18661 18672 18692
subst 18660 18661 18619 18666 18693
= 18617 1120
* 148 69
refl 18696
law 18697
subst 18695 69 16587 18638 18698
subst 18618 18658 18619 18694 18699
subst 18618 18619 18339 18657 18700
subst 18342 69 133 18616 18701
refl 1243
law 18703
subst 18340 1243 18339 18702 18704
= 18336 274
= 2323 555
imp 16005 18707
imp 16859 1944
imp 18709 89
imp 18708 18710
imp 18711 89
= 5968 2697
imp 18713 89
all 18714
imp 18715 89
imp 18716 212
= 2698 726
imp 18718 89
all 18719
imp 18720 89
= 10355 2285
imp 15710 10432
imp 18723 89
imp 18724 89
imp 18722 18725
imp 18726 89
imp 18727 89
all 18728
imp 18729 89
imp 18730 89
all 18731
imp 18732 89
imp 18733 89
all 18734
imp 18735 89
imp 18736 89
all 18737
imp 18738 89
imp 18721 18739
imp 18740 89
imp 18717 18741
imp 18742 89
imp 16044 1031
imp 16109 4686
imp 18745 89
imp 18746 89
imp 16085 18747
imp 18748 89
imp 18749 89
imp 16051 18750
imp 18751 89
imp 18752 89
all 18753
imp 18754 89
imp 18755 89
all 18756
imp 18757 89
imp 18758 89
all 18759
imp 18760 89
imp 18761 89
all 18762
imp 18763 89
imp 16049 18764
imp 18765 89
imp 18744 18766
imp 18767 89
= 10664 2892
imp 18769 89
all 18770
imp 18771 89
imp 18772 1051
= 5968 908
imp 18774 89
all 18775
imp 18776 89
= 10514 2292
imp 10587 3950
imp 18779 89
imp 18780 89
imp 16085 18781
imp 18782 89
imp 18783 89
imp 18778 18784
imp 18785 89
imp 18786 89
all 18787
imp 18788 89
imp 18789 89
all 18790
imp 18791 89
imp 18792 89
all 18793
imp 18794 89
imp 18795 89
all 18796
imp 18797 89
imp 18777 18798
imp 18799 89
imp 18773 18800
imp 18801 89
imp 16049 16002
imp 17065 212
imp 18804 89
imp 18803 18805
imp 18806 89
= 18335 70
imp 18807 18808
imp 18802 18809
imp 18768 18810
imp 16867 1296
imp 16899 14982
imp 18813 89
imp 18814 89
imp 16192 18815
imp 18816 89
imp 18817 89
imp 16875 18818
imp 18819 89
imp 18820 89
all 18821
imp 18822 89
imp 18823 89
all 18824
imp 18825 89
imp 18826 89
all 18827
imp 18828 89
imp 18829 89
all 18830
imp 18831 89
imp 16873 18832
imp 18833 89
imp 18812 18834
imp 18835 89
= 16148 2857
imp 18837 89
all 18838
imp 18839 89
imp 18840 1051
= 10664 2357
imp 18842 89
all 18843
imp 18844 89
= 10669 2720
imp 10744 3950
imp 18847 89
imp 18848 89
imp 16192 18849
imp 18850 89
imp 18851 89
imp 18846 18852
imp 18853 89
imp 18854 89
all 18855
imp 18856 89
imp 18857 89
all 18858
imp 18859 89
imp 18860 89
all 18861
imp 18862 89
imp 18863 89
all 18864
imp 18865 89
imp 18845 18866
imp 18867 89
imp 18841 18868
imp 18869 89
imp 16873 16046
imp 17304 212
imp 18872 89
imp 18871 18873
imp 18874 89
* 5 2892
= 18876 274
imp 18875 18877
imp 18870 18878
imp 18836 18879
all 18880
imp 17073 1031
imp 17105 4686
imp 18883 89
imp 18884 89
imp 16985 18885
imp 18886 89
imp 18887 89
imp 17081 18888
imp 18889 89
imp 18890 89
all 18891
imp 18892 89
imp 18893 89
all 18894
imp 18895 89
imp 18896 89
all 18897
imp 18898 89
imp 18899 89
all 18900
imp 18901 89
imp 17079 18902
imp 18903 89
imp 18882 18904
imp 18905 89
= 16939 3075
imp 18907 89
all 18908
imp 18909 89
imp 18910 1051
= 16148 2285
imp 18912 89
all 18913
imp 18914 89
+ 2721 133
= 18916 2749
= 598 13992
imp 18918 89
all 18919
imp 18920 89
+ 13997 148
= 17 18922
imp 18923 89
all 18924
imp 18925 89
imp 18926 89
imp 18921 18927
imp 18928 89
imp 18929 89
imp 13990 18930
imp 18931 89
imp 18932 89
imp 2430 18933
imp 18934 89
imp 18935 89
all 18936
imp 18937 89
imp 18938 89
all 18939
imp 18940 89
imp 18941 3950
imp 18942 89
imp 18943 89
imp 16985 18944
imp 18945 89
imp 18946 89
imp 18917 18947
imp 18948 89
imp 18949 89
all 18950
imp 18951 89
imp 18952 89
all 18953
imp 18954 89
imp 18955 89
all 18956
imp 18957 89
imp 18958 89
all 18959
imp 18960 89
imp 18915 18961
imp 18962 89
imp 18911 18963
imp 18964 89
imp 17079 16870
= 17314 2357
imp 18967 89
all 18968
imp 18969 89
imp 18970 212
imp 18971 89
imp 18966 18972
imp 18973 89
* 5 2857
= 18975 70
imp 18974 18976
imp 18965 18977
imp 18906 18978
all 18979
all 18980
imp 18574 1031
imp 17226 4689
imp 18983 89
imp 18984 89
imp 18580 18985
imp 18986 89
imp 18987 89
all 18988
imp 18989 89
imp 18990 89
all 18991
imp 18992 89
imp 18993 89
all 18994
imp 18995 89
imp 18996 89
all 18997
imp 18998 89
imp 18579 18999
imp 19000 89
imp 18982 19001
imp 19002 89
= 17180 597
imp 19004 89
all 19005
imp 19006 89
imp 19007 1051
= 598 2292
imp 19009 89
all 19010
imp 19011 89
= 3980 2711
imp 17226 4714
imp 19014 89
imp 19015 89
imp 19013 19016
imp 19017 89
imp 19018 89
all 19019
imp 19020 89
imp 19021 89
all 19022
imp 19023 89
imp 19024 89
all 19025
imp 19026 89
imp 19027 89
all 19028
imp 19029 89
imp 19012 19030
imp 19031 89
imp 19008 19032
imp 19033 89
= 134 2285
imp 18579 19035
= 18423 148
imp 19037 89
all 19038
imp 19039 89
imp 19040 212
imp 19041 89
imp 19036 19042
imp 19043 89
imp 19044 4746
imp 19034 19045
imp 19003 19046
all 19047
all 19048
all 19049
spec 4753 555 5750
spec 19050 548 19051
spec 18981 5 19052
spec 18881 1 19053
spec 18811 148 19054
mp 18364 19055 5750
= 10664 5
imp 19057 89
all 19058
imp 19059 89
imp 19060 1051
= 3730 2292
imp 3765 3950
imp 19063 89
imp 19064 89
imp 16085 19065
imp 19066 89
imp 19067 89
imp 19062 19068
imp 19069 89
imp 19070 89
all 19071
imp 19072 89
imp 19073 89
all 19074
imp 19075 89
imp 19076 89
all 19077
imp 19078 89
imp 19079 89
all 19080
imp 19081 89
imp 17686 19082
imp 19083 89
imp 19061 19084
imp 19085 89
= 5137 1
+ 51 548
= 1 2697
= 2697 1
+ 1 555
= 6547 19091
spec 15 548 5750
spec 19092 51 19093
= 1 5137
+ 555 0
s 19096
= 19097 214
add0 548
law 19099
refl 17582
law 19101
subst 19098 17581 548 19100 19102
addS 548 0
law 19104
subst 19087 17582 2521 19103 19105
refl 4792
law 19107
subst 19095 4792 2521 19106 19108
subst 19090 4792 19088 19094 19109
refl 2521
law 19111
subst 19089 2521 19088 19110 19112
subst 19087 19088 2521 19113 19094
subst 19086 4792 2521 19114 5750
mp 18743 19056 19115
mp 18712 19116 5750
refl 18334
law 19118
subst 18706 18333 18338 19117 19119
subst 18337 18339 1243 18705 19120
* 1 17771
+ 2388 19122
= 1 18336
* 1 548
+ 1 19125
* 17 19126
+ 5 3489
* 133 19128
= 19129 1
* 17 19125
+ 70 19131
* 133 3489
+ 169 19133
= 19134 1
+ 2388 19131
+ 4941 19133
+ 4941 1
= 19137 19138
= 19133 1
* 2388 548
* 4941 1
* 5 274
= 19142 19143
spec 86 1 5750
spec 85 17 19145
spec 19144 548 19146
* 70 548
* 169 555
= 19149 17774
spec 18636 1 18637
refl 19148
law 19152
subst 19150 70 2388 19151 19153
= 1 19149
spec 18648 1 18649
spec 18628 548 19156
subst 19155 19148 19131 19157 19153
subst 19140 19148 19141 19154 19158
subst 19140 19141 19122 19147 19159
refl 19136
law 19161
subst 19139 19131 19122 19160 19162
+ 1 19133
= 19134 19164
refl 19132
law 19166
subst 19165 70 2388 19151 19167
subst 19135 19136 19123 19163 19168
* 133 8
+ 169 274
= 19170 19171
* 148 8
+ 1151 1153
= 19173 19174
all 19175
spec 74 17 5750
spec 19176 1 19177
spec 19172 19125 19178
subst 19130 19132 19123 19169 19179
= 18335 1
* 1 19088
+ 51 555
* 5 19183
= 19184 1
+ 52 19125
+ 4973 3489
+ 1 3489
= 19187 19188
refl 19186
law 19190
subst 19189 52 1 8535 19191
* 5 252
+ 4973 59
= 19193 19194
spec 74 1 5750
spec 73 51 19196
spec 19195 548 19197
subst 19185 19186 19126 19192 19198
= 18335 59
refl 18333
law 19201
subst 19200 2521 19088 19110 19202
subst 19181 19182 19126 19199 19203
subst 18706 18333 19126 19204 19119
subst 18337 19127 19123 19180 19205
subst 19124 18334 19123 19206 19119
+ 17 17771
* 19208 1
+ 133 17859
* 19210 5
= 19211 1
* 17771 1
+ 70 19213
* 17859 5
+ 169 19215
= 19216 1
+ 2388 19213
+ 4941 19215
= 19219 19138
= 19215 1
* 17 1978
* 555 5
* 133 19223
= 19224 274
spec 17775 1 17776
refl 19222
law 19227
subst 19225 1978 19125 19226 19228
* 17859 1
* 133 17773
= 19230 19231
spec 18648 548 18649
spec 19232 1 19233
subst 19221 19222 19131 19229 19234
subst 19221 19131 19122 19160 19235
refl 19218
law 19237
subst 19220 19213 19122 19236 19238
+ 1 19215
= 19216 19240
refl 19214
law 19242
subst 19241 70 2388 19151 19243
subst 19217 19218 19123 19239 19244
* 19210 1
+ 274 19230
= 19246 19247
* 8016 1
+ 1153 59
= 19249 19250
all 19251
spec 80 17 5750
spec 19252 17771 19253
spec 19248 1 19254
subst 19212 19214 19123 19245 19255
= 18331 64
= 18330 1
* 19088 17
* 19183 133
= 19260 1
+ 5611 7218
+ 786 17601
= 19263 1
+ 17 7218
+ 133 17601
= 19266 134
refl 19265
law 19268
subst 19267 7218 17771 17777 19269
+ 1 17601
= 19263 19271
refl 19262
law 19273
subst 19272 5611 17 8062 19274
subst 19264 19265 19208 19270 19275
* 19183 1
+ 55 17773
= 19277 19278
spec 6190 548 6191
spec 19279 17 19280
subst 19261 19262 19208 19276 19281
= 18330 3632
refl 18328
law 19284
subst 19283 2521 19088 19110 19285
subst 19258 19259 19208 19282 19286
refl 18329
law 19288
subst 19257 18328 19208 19287 19289
subst 18332 19209 19123 19256 19290
subst 18332 19123 18334 19207 19291
subst 18332 18334 1243 19121 19292
= 190 16656
imp 19294 89
all 19295
imp 19296 89
imp 19297 2454
all 19298
all 19299
* 2857 400
s 19301
+ 19302 1
s 4803
* 19304 5
s 19305
= 19303 19306
imp 19307 89
all 19308
imp 19309 89
* 1 19306
+ 19311 19301
= 17 19312
imp 19313 89
all 19314
imp 19315 89
imp 19316 89
imp 19310 19317
imp 19318 89
imp 19319 89
imp 19300 19320
imp 19321 89
imp 19322 89
imp 2430 19323
imp 19324 89
imp 19325 89
all 19326
imp 19327 89
imp 19328 89
all 19329
imp 19330 89
* 3075 548
s 19332
+ 19333 1
= 19334 5148
imp 19335 89
all 19336
imp 19337 89
+ 5153 19332
= 17 19339
imp 19340 89
all 19341
imp 19342 89
imp 19343 89
imp 19338 19344
imp 19345 89
imp 19346 89
imp 5145 19347
imp 19348 89
imp 19349 89
imp 2430 19350
imp 19351 89
imp 19352 89
all 19353
imp 19354 89
imp 19355 89
all 19356
imp 19357 89
* 18330 1
= 548 19359
imp 16718 19360
imp 19358 19361
imp 17058 19362
= 908 59
imp 19364 89
imp 17286 19365
imp 19366 89
imp 19367 89
imp 17179 19368
imp 19369 89
imp 19370 89
all 19371
imp 19372 89
imp 19373 89
all 19374
imp 19375 89
imp 16840 16841
imp 16767 19377
imp 19376 19378
all 19379
= 17385 4814
imp 19381 89
all 19382
imp 19383 89
imp 19384 212
+ 4814 1
= 19386 2720
imp 19387 89
all 19388
imp 19389 89
+ 16788 133
= 19391 6603
+ 6968 51
= 190 19393
imp 19394 89
all 19395
imp 19396 89
imp 19397 2454
all 19398
all 19399
s 16986
* 19401 5
s 19402
= 598 19403
imp 19404 89
all 19405
imp 19406 89
* 1 19403
+ 19408 148
= 17 19409
imp 19410 89
all 19411
imp 19412 89
imp 19413 89
imp 19407 19414
imp 19415 89
imp 19416 89
imp 19400 19417
imp 19418 89
imp 19419 89
imp 2430 19420
imp 19421 89
imp 19422 89
all 19423
imp 19424 89
imp 19425 89
all 19426
imp 19427 89
imp 19428 3106
imp 19429 89
imp 19430 89
imp 17429 19431
imp 19432 89
imp 19433 89
imp 19392 19434
imp 19435 89
imp 19436 89
all 19437
imp 19438 89
imp 19439 89
all 19440
imp 19441 89
imp 19442 89
all 19443
imp 19444 89
imp 19445 89
all 19446
imp 19447 89
imp 19390 19448
imp 19449 89
imp 19385 19450
imp 19451 89
imp 19452 4474
imp 19453 89
imp 19454 89
imp 16694 19455
imp 19456 89
imp 19457 89
all 19458
imp 19459 89
imp 19460 89
all 19461
imp 19462 89
imp 17045 4433
imp 4842 19464
imp 19463 19465
all 19466
all 19467
spec 18607 4792 18608
spec 19468 400 19469
spec 19380 18328 19470
spec 19363 1 19471
mp 16853 19472 5750
imp 547 2454
all 19474
all 19475
= 19334 4992
imp 19477 89
all 19478
imp 19479 89
+ 4997 19332
= 17 19481
imp 19482 89
all 19483
imp 19484 89
imp 19485 89
imp 19480 19486
imp 19487 89
imp 19488 89
imp 19476 19489
imp 19490 89
imp 19491 89
imp 2430 19492
imp 19493 89
imp 19494 89
all 19495
imp 19496 89
imp 19497 89
all 19498
imp 19499 89
subst 19095 4792 19088 19094 19108
subst 19090 19088 4792 19501 19110
imp 3074 6005
imp 19503 89
imp 19504 89
imp 2430 19505
imp 19506 89
imp 19507 89
all 19508
imp 19509 89
imp 19510 89
all 19511
imp 19512 89
* 3075 133
s 19514
+ 19515 1
= 19516 3991
imp 19517 89
all 19518
imp 19519 89
+ 3996 19514
= 17 19521
imp 19522 89
all 19523
imp 19524 89
imp 19525 89
imp 19520 19526
imp 19527 89
imp 19528 89
imp 3988 19529
imp 19530 89
imp 19531 89
imp 2430 19532
imp 19533 89
imp 19534 89
all 19535
imp 19536 89
imp 19537 89
all 19538
imp 19539 89
imp 19513 19540
spec 2561 548 5750
spec 19541 17 19542
mp 2884 19543 5750
subst 19500 2521 4792 19502 19544
mp 19331 19473 19545
mp 18291 19546 5750
subst 18327 18329 1243 19293 19547
mp 18326 5750 19548
intro 19549
gen 19550
mp 18293 18325 19551
intro 19552
dne 19553
mp 18255 5750 19554
intro 19555
gen 19556
mp 18226 18254 19557
intro 19558
dne 19559
mp 18224 5750 19560
intro 19561
gen 19562
mp 18222 18223 19563
intro 19564
dne 19565
intro 19566
intro 19567
intro 19568
gen 19569
gen 19570
gen 19571
gen 19572
gen 19573
mp 4902 18209 19574
intro 19575
imp 3903 89
+ 4745 1487
+ 70 1487
= 19578 19579
* 17 597
+ 19581 1
+ 169 1
= 19582 19583
= 19581 169
imp 19584 19585
* 133 599
+ 19587 1
= 19588 8
= 19587 5
imp 19589 19590
all 19591
spec 40 4745 5750
spec 19592 70 19593
spec 19586 1487 19594
* 133 597
+ 19581 19596
= 19597 1
* 18 319
* 1870 597
= 19600 1
* 597 17
* 214 133
+ 169 19596
= 19603 19604
= 1 8016
mp 4736 5750 5750
intro 19607
intro 19608
mp 4743 5750 19609
intro 19610
dne 19611
imp 7589 89
imp 19613 13642
spec 1611 148 5750
spec 19614 133 19615
mp 19577 19616 5750
mp 3908 19612 19617
refl 134
law 19619
subst 19606 134 148 19618 19620
subst 3020 148 134 19621 6507
s 8016
* 19623 133
= 19624 1
+ 17 1384
+ 2388 19626
= 1 19604
= 19604 1
+ 2388 1487
+ 4941 19596
= 19631 19138
= 19596 1
* 17 6126
* 133 6223
= 19635 1
+ 8516 1384
+ 8558 11914
+ 1 11914
= 19638 19639
spec 53 17 5750
refl 19637
law 19642
subst 19640 8516 17 19641 19643
* 133 252
+ 8558 274
= 19645 19646
spec 19176 51 19177
spec 19647 133 19648
subst 19636 19637 19626 19644 19649
= 19596 274
refl 1487
law 19652
subst 19651 319 6126 6253 19653
subst 19633 19634 19626 19650 19654
refl 19630
law 19656
subst 19632 1487 19626 19655 19657
+ 1 19596
= 19604 19659
refl 19579
law 19661
subst 19660 70 2388 19151 19662
subst 19629 19630 19627 19658 19663
subst 19628 19579 19627 19664 19662
+ 51 8006
* 19666 17
+ 5 148
+ 51 19668
* 19669 133
= 19670 1
+ 2388 1384
+ 17 19672
+ 133 19138
+ 4941 134
= 19674 19675
spec 7999 2388 8000
spec 19676 1384 19677
* 8006 17
+ 5611 19679
* 19668 133
+ 786 19681
= 19682 1
+ 17 19679
+ 133 19681
= 19685 134
= 19681 1
+ 2388 384
+ 4941 1243
= 19689 19138
= 1153 6195
spec 66 133 5750
spec 19691 17 19692
refl 19688
law 19694
subst 19690 384 1384 19693 19695
* 19668 1
+ 59 1153
= 19697 19698
spec 80 1 5750
spec 79 133 19700
spec 19699 17 19701
subst 19687 19688 19672 19696 19702
refl 19684
law 19704
subst 19686 19679 19672 19703 19705
+ 1 19681
= 19682 19707
refl 19680
law 19709
subst 19708 5611 17 8062 19710
subst 19683 19684 19673 19706 19711
* 19669 1
+ 55 19697
= 19713 19714
spec 6190 8006 6191
spec 19715 17 19716
subst 19671 19680 19673 19712 19717
subst 19671 19673 19627 19678 19718
= 19624 3632
s 134
= 19623 1
+ 8006 51
+ 19668 51
= 19724 1
+ 1 6126
+ 5 252
= 19727 6227
spec 34 1 5750
spec 33 51 19729
spec 19728 133 19730
+ 1 6138
+ 5 5125
= 19733 8
refl 19732
law 19735
subst 19734 6138 6126 6145 19736
+ 19668 1
= 19738 7997
spec 23 1 5750
spec 22 133 19740
spec 19739 51 19741
subst 19725 19732 19726 19737 19742
subst 19725 19726 19666 19731 19743
s 8006
= 1 19724
+ 8006 0
s 19747
+ 19668 0
s 19749
= 19750 214
add0 8006
law 19752
refl 19748
law 19754
subst 19751 19747 8006 19753 19755
addS 8006 0
law 19757
subst 19725 19748 19745 19756 19758
refl 19723
law 19760
subst 19746 19723 19745 19759 19761
= 19623 214
spec 6143 1 6144
refl 19721
law 19765
subst 19763 134 8006 19764 19766
subst 19722 19745 19723 19762 19767
subst 19722 19723 19666 19744 19768
* 19721 17
refl 19770
law 19771
subst 19720 19721 19666 19769 19772
subst 19625 19667 19627 19719 19773
subst 19625 19627 19579 19665 19774
subst 19605 134 148 19622 19775
* 599 133
= 1 19777
= 18 0
imp 4046 19779
* 59 3162
= 19781 17
imp 19782 89
imp 2818 19783
imp 19784 89
imp 19785 89
imp 4016 19786
imp 19787 89
imp 19788 89
imp 4083 19789
imp 19790 89
imp 19791 89
imp 4048 19792
imp 19793 89
imp 19794 89
all 19795
imp 19796 89
imp 19797 89
all 19798
imp 19799 89
imp 19800 89
all 19801
imp 19802 89
imp 19803 89
all 19804
imp 19805 89
imp 603 19806
imp 19807 89
imp 19780 19808
imp 19809 89
* 1 597
= 19777 19811
imp 15406 19812
imp 15996 19813
* 1 599
= 2792 19815
imp 15461 19816
imp 15607 19817
all 19818
= 3739 4672
imp 13571 19820
imp 15731 19821
all 19822
all 19823
spec 4678 148 5750
spec 19824 133 19825
spec 19819 17 19826
spec 19814 18 19827
mp 4710 19828 5750
= 134 0
imp 15354 19830
+ 555 148
* 59 19832
= 19833 17
imp 19834 89
imp 2818 19835
imp 19836 89
imp 19837 89
imp 10084 19838
imp 19839 89
imp 19840 89
imp 12875 19841
imp 19842 89
imp 19843 89
imp 15360 19844
imp 19845 89
imp 19846 89
all 19847
imp 19848 89
imp 19849 89
all 19850
imp 19851 89
imp 19852 89
all 19853
imp 19854 89
imp 19855 89
all 19856
imp 19857 89
imp 15359 19858
imp 19859 89
imp 19831 19860
imp 19861 89
imp 15551 19862
imp 15996 19863
spec 15666 17 15786
spec 19864 5 19865
mp 4710 19866 5750
mp 4735 19867 5750
mp 19810 19829 19868
refl 19602
law 19870
subst 19778 19602 19599 19869 19871
subst 19601 19602 19579 19776 19872
+ 4941 19626
+ 5 19874
= 1 19600
* 18168 6126
* 1851 6223
= 19878 1
+ 5 4941
+ 19880 19626
+ 17 1379
+ 19882 1
+ 1379 1
+ 17 19884
= 19883 19885
+ 133 8
= 180 19887
all 19888
spec 23 5 5750
spec 19889 4941 19890
spec 19886 19626 19891
* 5 6126
+ 19893 19634
* 17 6223
+ 19895 19635
= 19896 1
+ 19880 19634
+ 19882 19635
= 19899 19883
refl 19898
law 19901
subst 19900 19634 19626 19650 19902
+ 1 19635
= 19896 19904
= 19895 1
+ 4973 4941
+ 8516 1379
+ 1 1379
= 19908 19909
spec 53 5 5750
refl 19907
law 19912
subst 19910 4973 5 19911 19913
* 17 252
+ 8516 70
= 19915 19916
all 19172
spec 74 5 5750
spec 19918 51 19919
spec 19917 133 19920
subst 19906 19907 19880 19914 19921
refl 19894
law 19923
subst 19905 19893 19880 19922 19924
subst 19897 19898 19881 19903 19925
* 1851 1
+ 70 274
= 19927 19928
* 156 1
+ 274 59
= 19930 19931
all 19932
spec 80 5 5750
spec 19933 17 19934
spec 19929 6126 19935
subst 19879 19894 19881 19926 19936
subst 19879 19881 19875 19892 19937
* 18168 319
* 1851 597
= 19940 19927
refl 19939
law 19942
subst 19941 319 6126 6253 19943
= 19600 19811
spec 8007 5 8008
refl 19599
law 19947
subst 19945 18 18168 19946 19948
subst 19601 19939 19877 19944 19949
subst 19601 19877 19875 19938 19950
subst 19876 19599 19875 19951 19948
+ 19880 1487
+ 19882 19596
= 19954 19883
refl 19953
law 19956
subst 19955 1487 19626 19655 19957
= 19597 19659
= 19581 1
= 19581 70
refl 4745
law 19962
subst 19961 319 6126 6253 19963
subst 19960 19893 19880 19922 19964
refl 19578
law 19966
subst 19959 4745 19880 19965 19967
subst 19598 19953 19881 19958 19968
subst 19598 19881 19875 19892 19969
subst 19598 19875 19599 19952 19970
subst 19598 19599 19579 19873 19971
mp 19580 19595 19972
mp 4746 5750 19973
intro 19974
= 19581 64
imp 4573 212
imp 4498 19977
= 2698 17
imp 19979 89
all 19980
imp 19981 89
imp 19982 212
= 25 555
imp 19984 89
all 19985
imp 19986 89
= 2317 2357
imp 2748 3397
imp 19989 89
imp 19990 89
imp 19988 19991
imp 19992 89
imp 19993 89
all 19994
imp 19995 89
imp 19996 89
all 19997
imp 19998 89
imp 19999 89
all 20000
imp 20001 89
imp 20002 89
all 20003
imp 20004 89
imp 19987 20005
imp 20006 89
imp 19983 20007
imp 20008 89
imp 20009 212
imp 19982 20010
all 20011
spec 4126 148 5750
spec 20012 133 20013
spec 19978 17 20014
mp 3903 20015 5750
mp 4710 20016 5750
subst 1032 17 0 20017 8852
= 19811 1927
imp 15551 212
imp 15524 20020
spec 20012 319 20013
spec 20021 5 20022
= 149 597
imp 20024 89
all 20025
imp 20026 89
imp 10003 7589
imp 4498 20028
imp 129 5911
imp 19982 20030
all 20031
spec 146 597 5750
spec 20032 133 20033
spec 20029 319 20034
mp 3903 20035 5750
spec 123 133 5750
mp 20027 20036 20037
mp 3978 20023 20038
mp 4735 20039 5750
subst 986 5 0 20040 8857
* 0 597
= 20042 1
= 1 1927
spec 49 1 5750
refl 48
law 20046
subst 20044 48 0 20045 20047
* 0 6126
spec 49 6126 5750
= 20042 48
* 0 319
refl 20052
law 20053
subst 20051 319 6126 6253 20054
subst 20043 20049 0 20050 20055
subst 20043 0 48 20048 20056
subst 20019 0 5 20041 20057
subst 19976 0 17 20018 20058
mp 4746 5750 20059
intro 20060
mp 19577 19975 20061
intro 20062
dne 20063
intro 20064
intro 20065
intro 20066
gen 20067
gen 20068
gen 20069
gen 20070
gen 20071
mp 4754 19576 20072
intro 20073
imp 1679 89
imp 7579 89
imp 20076 9789
spec 1611 133 5750
spec 20077 17 20078
mp 20075 20079 5750
= 19602 4745
imp 2891 6823
imp 20082 89
imp 20083 89
imp 2430 20084
imp 20085 89
imp 20086 89
all 20087
imp 20088 89
imp 20089 89
all 20090
imp 20091 89
imp 20092 89
all 20093
spec 2565 148 5750
= 19777 19581
* 2521 148
= 20097 19587
imp 2818 89
all 20099
spec 2565 17 5750
* 2697 400
* 148 2521
= 20102 20103
= 69 214
imp 20105 89
all 20106
spec 219 59 5750
= 0 59
spec 7665 59 7666
= 252 169
imp 20111 89
all 20112
imp 20113 89
imp 265 20114
imp 529 20115
spec 272 5 5750
spec 20116 1 20117
imp 19513 265
spec 3388 548 5750
spec 20119 5 20120
mp 3224 20121 5750
mp 261 20118 20122
imp 18220 265
spec 3388 133 5750
spec 20124 1 20125
mp 2818 20126 5750
mp 265 20123 20127
mp 269 20110 20128
= 1 69
refl 59
law 20131
subst 20130 59 0 5750 20132
mp 20109 20129 20133
intro 20134
mp 100 20108 20135
* 2892 548
* 400 2697
= 20137 20138
* 20137 214
* 20138 214
= 20140 20141
* 2857 555
* 20143 214
* 548 2892
* 20145 214
= 20144 20146
= 20143 20145
imp 20147 20148
* 3075 726
* 20150 214
= 20151 242
= 20150 5
imp 20152 20153
all 20154
spec 250 20137 5750
spec 20155 20138 20156
spec 20149 1 20157
* 20143 1
* 20145 1
= 20159 20160
* 20143 384
= 20162 1
* 69 548
* 2892 20164
* 20138 69
* 384 555
* 2857 20167
= 20168 1
* 2892 133
* 2857 148
= 20171 1
* 2697 17
* 20173 5
* 20174 400
* 20170 17
* 20176 548
= 20177 1
* 5 1374
* 400 555
* 17 20180
* 5 20181
+ 20179 20182
* 20145 384
= 1 20184
= 20184 1
+ 400 20180
* 20187 16587
* 548 726
+ 548 20189
* 20190 1384
= 20191 1
* 400 16587
* 20180 16587
+ 20193 20194
* 548 1384
* 20189 1384
+ 20196 20197
= 20198 1
+ 20179 20194
* 133 548
* 17 20201
+ 20202 20197
+ 20202 1
= 20203 20204
= 20197 1
* 17 555
* 5 20207
* 400 20208
* 17 18123
* 548 20210
= 20211 1
* 400 20207
* 5 20213
* 548 18123
* 17 20215
= 20216 70
= 20215 1
* 1374 555
* 20201 1
* 133 1978
= 20220 20221
spec 18648 400 18649
spec 20222 555 20223
* 7203 555
* 6333 726
* 1 726
= 20226 20227
= 1978 19125
spec 66 400 5750
spec 20229 17 20230
refl 20225
law 20232
subst 20228 7203 1374 20231 20233
= 1 20226
* 6333 1
* 548 274
= 20236 20237
* 19223 1
* 555 59
= 20239 20240
all 20241
spec 86 400 5750
spec 20242 17 20243
spec 20238 555 20244
subst 20235 20225 20213 20245 20233
subst 20218 20225 20219 20234 20246
subst 20218 20219 20181 20224 20247
refl 20214
law 20249
subst 20217 20213 20181 20248 20250
* 3458 20207
= 19213 19222
spec 18629 400 18630
spec 20253 20207 20254
* 1118 20207
* 7218 18123
* 1 18123
= 20257 20258
spec 20229 5 20230
refl 20256
law 20261
subst 20259 1118 3458 20260 20262
= 1 20257
* 7218 1
* 548 70
= 20265 20266
spec 20242 5 20243
spec 20267 20207 20268
subst 20264 20256 20209 20269 20262
subst 20212 20256 20252 20263 20270
subst 20212 20252 20214 20255 20271
subst 20212 20214 20182 20251 20272
* 555 16587
* 400 20274
* 726 1384
* 548 20276
= 20277 1978
= 20276 1
* 5 11333
* 726 133
* 17 20281
= 20282 70
* 726 1
= 20284 20227
spec 66 555 5750
spec 20285 17 20286
refl 20280
law 20288
subst 20283 11333 20207 20287 20289
* 3489 17
* 17 726
* 20292 1
* 17 20284
= 20293 20294
spec 18629 555 18630
spec 20295 17 20296
* 19223 17
* 726 17
* 20299 133
= 20300 3632
spec 20285 5 20286
refl 20298
law 20303
subst 20301 19223 3489 20302 20304
= 1 20300
* 20299 1
* 726 70
= 20307 20308
* 17649 1
* 908 59
= 20310 20311
all 20312
spec 86 555 5750
spec 20313 5 20314
spec 20309 17 20315
subst 20306 20298 20274 20316 20304
subst 20279 20298 20291 20305 20317
subst 20279 20291 20280 20297 20318
subst 20279 20280 20208 20290 20319
refl 20275
law 20321
subst 20278 20274 20208 20320 20322
* 20189 1
* 548 20284
= 20324 20325
spec 20242 555 20243
spec 20326 16587 20327
subst 20206 20275 20209 20323 20328
subst 20206 20209 20182 20273 20329
refl 20200
law 20331
subst 20205 20194 20182 20330 20332
+ 1 20197
= 20198 20334
= 20196 1
* 5 7203
* 17 6333
= 20338 70
refl 20337
law 20340
subst 20339 7203 1374 20231 20341
* 3458 17
spec 20253 17 20254
* 1118 17
* 7218 133
= 20346 3632
refl 20345
law 20348
subst 20347 1118 3458 20260 20349
= 1 20346
spec 20267 17 20268
subst 20351 20345 20193 20352 20349
subst 20336 20345 20343 20350 20353
subst 20336 20343 20337 20344 20354
subst 20336 20337 20179 20342 20355
refl 20195
law 20357
subst 20335 20193 20179 20356 20358
subst 20199 20200 20183 20333 20359
* 20190 1
+ 1978 20324
= 20361 20362
* 17059 1
+ 17773 59
= 20364 20365
all 20366
spec 80 400 5750
spec 20367 20180 20368
spec 20363 16587 20369
subst 20192 20195 20183 20360 20370
* 20187 69
* 20190 384
= 20373 20361
refl 20372
law 20375
subst 20374 69 16587 18638 20376
* 1 384
= 20184 20378
= 20145 1
* 400 19183
+ 51 726
* 548 20382
= 20383 1
+ 12363 20180
* 548 51
+ 20386 20189
+ 1 20189
= 20387 20388
spec 53 400 5750
refl 20385
law 20391
subst 20389 12363 400 20390 20392
* 548 252
+ 20386 1978
= 20394 20395
* 555 8
+ 19223 17773
= 20397 20398
all 20399
spec 74 400 5750
spec 20400 51 20401
spec 20396 555 20402
subst 20384 20385 20187 20393 20403
= 20145 1978
= 2892 1
+ 1 726
= 7571 20407
spec 15 555 5750
spec 20408 51 20409
= 1 4763
= 4763 1
+ 726 0
s 20413
= 20414 214
add0 555
law 20416
refl 19097
law 20418
subst 20415 19096 555 20417 20419
addS 555 0
law 20421
subst 20412 19097 2697 20420 20422
refl 5137
law 20424
subst 20411 5137 2697 20423 20425
subst 20406 5137 19183 20410 20426
refl 20138
law 20428
subst 20405 2697 19183 20427 20429
subst 20380 20381 20187 20404 20430
refl 20166
law 20432
subst 20379 20138 20187 20431 20433
subst 20186 20372 20188 20377 20434
subst 20186 20188 20183 20371 20435
subst 20185 20166 20183 20436 20433
+ 16587 20208
* 20438 400
+ 1384 20210
* 20440 548
= 20441 1
* 16587 400
* 20208 400
+ 20443 20444
* 1384 548
* 20210 548
+ 20446 20447
= 20448 1
+ 20179 20444
+ 20202 20447
= 20451 20204
= 20447 1
* 20207 400
* 5 20454
* 18123 548
* 17 20456
= 20457 70
= 20456 1
* 17 12563
* 133 5200
= 20461 274
spec 20285 400 20286
refl 20460
law 20464
subst 20462 12563 20180 20463 20465
* 18123 1
* 133 20284
= 20467 20468
spec 18648 555 18649
spec 20469 400 20470
subst 20459 20460 20181 20466 20471
refl 20455
law 20473
subst 20458 20454 20181 20472 20474
* 20210 1
* 17 20467
= 20476 20477
spec 18629 20207 18630
spec 20478 400 20479
subst 20453 20455 20182 20475 20480
refl 20450
law 20482
subst 20452 20444 20182 20481 20483
+ 1 20447
= 20448 20485
spec 18625 400 18631
refl 20445
law 20488
subst 20486 20443 20179 20487 20489
subst 20449 20450 20183 20484 20490
* 20440 1
+ 18623 20476
= 20492 20493
+ 11914 5
* 20495 1
* 11914 1
+ 20497 59
= 20496 20498
all 20499
spec 80 16587 5750
spec 20500 20208 20501
spec 20494 400 20502
subst 20442 20445 20183 20491 20503
= 20177 19125
= 20176 1
+ 17 20207
* 20507 5
+ 133 18123
* 20509 17
= 20510 1
* 20207 5
+ 69 20512
* 18123 17
+ 384 20514
= 20515 1
+ 16587 20512
+ 1384 20514
= 20518 16601
= 20514 1
* 17 3489
* 133 20292
= 20522 1
* 16587 555
spec 18625 555 18631
* 69 555
* 384 726
= 20527 20227
refl 20526
law 20529
subst 20528 69 16587 18638 20530
= 1 20527
spec 18644 555 18650
subst 20532 20526 20521 20533 20530
subst 20523 20526 20524 20531 20534
subst 20523 20524 20208 20525 20535
* 17 19223
* 133 20299
= 20538 274
refl 20537
law 20540
subst 20539 19223 3489 20302 20541
spec 20469 5 20470
subst 20520 20537 20521 20542 20543
subst 20520 20521 20208 20536 20544
refl 20517
law 20546
subst 20519 20512 20208 20545 20547
+ 1 20514
= 20515 20549
refl 20513
law 20551
subst 20550 69 16587 18638 20552
subst 20516 20517 20438 20548 20553
* 20509 1
+ 274 20467
= 20555 20556
spec 19252 20207 19253
spec 20557 5 20558
subst 20511 20513 20438 20554 20559
= 20176 2388
= 20170 1
* 19183 17
* 20382 133
= 20564 1
+ 5611 11333
+ 786 20281
= 20567 1
+ 17 11333
+ 133 20281
= 20570 134
refl 20569
law 20572
subst 20571 11333 20207 20287 20573
+ 1 20281
= 20567 20575
refl 20566
law 20577
subst 20576 5611 17 8062 20578
subst 20568 20569 20507 20574 20579
* 20382 1
+ 55 20284
= 20581 20582
spec 6190 555 6191
spec 20583 17 20584
subst 20565 20566 20507 20580 20585
= 20170 3632
refl 20173
law 20588
subst 20587 2697 19183 20427 20589
subst 20562 20563 20507 20586 20590
refl 20174
law 20592
subst 20561 20173 20507 20591 20593
subst 20506 20508 20438 20560 20594
refl 20175
law 20596
subst 20505 20174 20438 20595 20597
subst 20178 20439 20183 20504 20598
subst 20178 20183 20166 20437 20599
= 1 20177
* 3075 400
s 20602
+ 20603 1
= 20604 3991
imp 20605 89
all 20606
imp 20607 89
+ 3996 20602
= 17 20609
imp 20610 89
all 20611
imp 20612 89
imp 20613 89
imp 20608 20614
imp 20615 89
imp 20616 89
imp 3988 20617
imp 20618 89
imp 20619 89
imp 2430 20620
imp 20621 89
imp 20622 89
all 20623
imp 20624 89
imp 20625 89
all 20626
imp 20627 89
* 3917 548
s 20629
+ 20630 1
= 20631 4058
imp 20632 89
all 20633
imp 20634 89
+ 4063 20629
= 17 20636
imp 20637 89
all 20638
imp 20639 89
imp 20640 89
imp 20635 20641
imp 20642 89
imp 20643 89
imp 4055 20644
imp 20645 89
imp 20646 89
imp 2430 20647
imp 20648 89
imp 20649 89
all 20650
imp 20651 89
imp 20652 89
all 20653
imp 20654 89
+ 2697 148
= 20656 2892
= 13574 2892
imp 20658 89
all 20659
imp 20660 89
imp 20661 13680
= 5968 2857
imp 20663 89
all 20664
imp 20665 89
= 10514 2757
imp 10587 13728
imp 20668 89
imp 20669 89
imp 13608 20670
imp 20671 89
imp 20672 89
imp 20667 20673
imp 20674 89
imp 20675 89
all 20676
imp 20677 89
imp 20678 89
all 20679
imp 20680 89
imp 20681 89
all 20682
imp 20683 89
imp 20684 89
all 20685
imp 20686 89
imp 20666 20687
imp 20688 89
imp 20662 20689
imp 20690 89
= 13973 2857
imp 20692 89
all 20693
imp 20694 89
imp 20695 13759
= 10664 3075
imp 20697 89
all 20698
imp 20699 89
= 10669 2721
imp 10744 13807
imp 20702 89
imp 20703 89
imp 14017 20704
imp 20705 89
imp 20706 89
imp 20701 20707
imp 20708 89
imp 20709 89
all 20710
imp 20711 89
imp 20712 89
all 20713
imp 20714 89
imp 20715 89
all 20716
imp 20717 89
imp 20718 89
all 20719
imp 20720 89
imp 20700 20721
imp 20722 89
imp 20696 20723
imp 20724 89
+ 2892 400
= 20726 2857
* 2757 555
s 20728
+ 20729 1
= 20730 10247
imp 20731 89
all 20732
imp 20733 89
+ 10252 20728
= 17 20735
imp 20736 89
all 20737
imp 20738 89
imp 20739 89
imp 20734 20740
imp 20741 89
imp 20742 89
imp 10244 20743
imp 20744 89
imp 20745 89
imp 2430 20746
imp 20747 89
imp 20748 89
all 20749
imp 20750 89
imp 20751 89
all 20752
imp 20753 89
* 20170 1
* 20755 548
= 20756 20171
imp 20092 20757
imp 20655 20758
imp 20754 20759
imp 20727 20760
imp 20725 20761
= 14148 3075
imp 20763 89
all 20764
imp 20765 89
imp 20766 13899
= 16148 3917
imp 20768 89
all 20769
imp 20770 89
= 18916 10200
imp 18941 13948
imp 20773 89
imp 20774 89
imp 14192 20775
imp 20776 89
imp 20777 89
imp 20772 20778
imp 20779 89
imp 20780 89
all 20781
imp 20782 89
imp 20783 89
all 20784
imp 20785 89
imp 20786 89
all 20787
imp 20788 89
imp 20789 89
all 20790
imp 20791 89
imp 20771 20792
imp 20793 89
imp 20767 20794
imp 20795 89
+ 2857 548
= 20797 3075
* 2721 726
s 20799
+ 20800 1
= 20801 10404
imp 20802 89
all 20803
imp 20804 89
+ 10409 20799
= 17 20806
imp 20807 89
all 20808
imp 20809 89
imp 20810 89
imp 20805 20811
imp 20812 89
imp 20813 89
imp 10401 20814
imp 20815 89
imp 20816 89
imp 2430 20817
imp 20818 89
imp 20819 89
all 20820
imp 20821 89
imp 20822 89
all 20823
imp 20824 89
imp 2856 6939
imp 20826 89
imp 20827 89
imp 2430 20828
imp 20829 89
imp 20830 89
all 20831
imp 20832 89
imp 20833 89
all 20834
imp 20835 89
= 14977 20602
imp 20836 20837
imp 10272 20838
imp 20825 20839
imp 20798 20840
imp 20796 20841
all 20842
= 14320 3917
imp 20844 89
all 20845
imp 20846 89
= 726 0
imp 20847 20848
= 16939 2757
imp 20850 89
all 20851
imp 20852 89
+ 10200 133
= 20854 10358
= 598 14167
imp 20856 89
all 20857
imp 20858 89
+ 14172 148
= 17 20860
imp 20861 89
all 20862
imp 20863 89
imp 20864 89
imp 20859 20865
imp 20866 89
imp 20867 89
imp 14165 20868
imp 20869 89
imp 20870 89
imp 2430 20871
imp 20872 89
imp 20873 89
all 20874
imp 20875 89
imp 20876 89
all 20877
imp 20878 89
* 59 2292
= 20880 17
imp 20881 89
imp 2818 20882
imp 20883 89
imp 20884 89
imp 20879 20885
imp 20886 89
imp 20887 89
imp 14364 20888
imp 20889 89
imp 20890 89
imp 20855 20891
imp 20892 89
imp 20893 89
all 20894
imp 20895 89
imp 20896 89
all 20897
imp 20898 89
imp 20899 89
all 20900
imp 20901 89
imp 20902 89
all 20903
imp 20904 89
imp 20853 20905
imp 20906 89
imp 20849 20907
imp 20908 89
+ 3075 555
= 20910 3917
imp 19513 2820
imp 10429 20912
imp 13514 20913
imp 20911 20914
imp 20909 20915
all 20916
all 20917
+ 10402 1
= 20919 2757
imp 20920 89
all 20921
imp 20922 89
= 908 0
imp 20923 20924
= 17180 2721
imp 20926 89
all 20927
imp 20928 89
+ 10358 133
= 20930 10516
s 7049
= 190 20932
imp 20933 89
all 20934
imp 20935 89
imp 20936 2454
all 20937
all 20938
* 14088 5
s 20940
= 2719 20941
imp 20942 89
all 20943
imp 20944 89
* 1 20941
+ 20946 400
= 17 20947
imp 20948 89
all 20949
imp 20950 89
imp 20951 89
imp 20945 20952
imp 20953 89
imp 20954 89
imp 20939 20955
imp 20956 89
imp 20957 89
imp 2430 20958
imp 20959 89
imp 20960 89
all 20961
imp 20962 89
imp 20963 89
all 20964
imp 20965 89
= 598 14339
imp 20967 89
all 20968
imp 20969 89
+ 14344 148
= 17 20971
imp 20972 89
all 20973
imp 20974 89
imp 20975 89
imp 20970 20976
imp 20977 89
imp 20978 89
imp 14337 20979
imp 20980 89
imp 20981 89
imp 2430 20982
imp 20983 89
imp 20984 89
all 20985
imp 20986 89
imp 20987 89
all 20988
imp 20989 89
* 59 2720
= 20991 17
imp 20992 89
imp 2818 20993
imp 20994 89
imp 20995 89
imp 20990 20996
imp 20997 89
imp 20998 89
imp 20966 20999
imp 21000 89
imp 21001 89
imp 20931 21002
imp 21003 89
imp 21004 89
all 21005
imp 21006 89
imp 21007 89
all 21008
imp 21009 89
imp 21010 89
all 21011
imp 21012 89
imp 21013 89
all 21014
imp 21015 89
imp 20929 21016
imp 21017 89
imp 20925 21018
imp 21019 89
imp 2818 13724
imp 10587 21021
imp 13608 21022
imp 20667 21023
imp 21020 21024
all 21025
all 21026
all 21027
+ 10560 1
= 21029 2721
imp 21030 89
all 21031
imp 21032 89
imp 21033 1944
= 17385 10200
imp 21035 89
all 21036
imp 21037 89
+ 10516 133
= 21039 10672
s 7121
= 190 21041
imp 21042 89
all 21043
imp 21044 89
imp 21045 2454
all 21046
all 21047
* 14263 5
s 21049
= 2719 21050
imp 21051 89
all 21052
imp 21053 89
* 1 21050
+ 21055 400
= 17 21056
imp 21057 89
all 21058
imp 21059 89
imp 21060 89
imp 21054 21061
imp 21062 89
imp 21063 89
imp 21048 21064
imp 21065 89
imp 21066 89
imp 2430 21067
imp 21068 89
imp 21069 89
all 21070
imp 21071 89
imp 21072 89
all 21073
imp 21074 89
= 598 20941
imp 21076 89
all 21077
imp 21078 89
+ 20946 148
= 17 21080
imp 21081 89
all 21082
imp 21083 89
imp 21084 89
imp 21079 21085
imp 21086 89
imp 21087 89
imp 20939 21088
imp 21089 89
imp 21090 89
imp 2430 21091
imp 21092 89
imp 21093 89
all 21094
imp 21095 89
imp 21096 89
all 21097
imp 21098 89
imp 21099 2824
imp 21100 89
imp 21101 89
imp 21075 21102
imp 21103 89
imp 21104 89
imp 21040 21105
imp 21106 89
imp 21107 89
all 21108
imp 21109 89
imp 21110 89
all 21111
imp 21112 89
imp 21113 89
all 21114
imp 21115 89
imp 21116 89
all 21117
imp 21118 89
imp 21038 21119
imp 21120 89
imp 21034 21121
imp 21122 89
imp 10744 2922
imp 14017 21124
imp 20701 21125
imp 21123 21126
all 21127
all 21128
all 21129
all 21130
+ 10717 1
= 21132 548
imp 21133 89
all 21134
imp 21135 89
imp 21136 1944
= 2704 10358
imp 21138 89
all 21139
imp 21140 89
= 2709 13906
v n23
s 21143
= 190 21144
imp 21145 89
all 21146
imp 21147 89
imp 21148 2454
all 21149
all 21150
s 20932
* 21152 5
s 21153
= 2719 21154
imp 21155 89
all 21156
imp 21157 89
* 1 21154
+ 21159 400
= 17 21160
imp 21161 89
all 21162
imp 21163 89
imp 21164 89
imp 21158 21165
imp 21166 89
imp 21167 89
imp 21151 21168
imp 21169 89
imp 21170 89
imp 2430 21171
imp 21172 89
imp 21173 89
all 21174
imp 21175 89
imp 21176 89
all 21177
imp 21178 89
imp 21179 2827
imp 21180 89
imp 21181 89
imp 21142 21182
imp 21183 89
imp 21184 89
all 21185
imp 21186 89
imp 21187 89
all 21188
imp 21189 89
imp 21190 89
all 21191
imp 21192 89
imp 21193 89
all 21194
imp 21195 89
imp 21141 21196
imp 21197 89
imp 21137 21198
imp 21199 89
= 2317 10200
imp 14192 2923
imp 21201 21202
imp 21200 21203
all 21204
all 21205
all 21206
all 21207
all 21208
spec 2932 2892 5750
spec 21209 2697 21210
spec 21131 400 21211
spec 21028 148 21212
spec 20918 20170 21213
spec 20843 20173 21214
spec 20762 5 21215
mp 20691 21216 5750
= 20726 1
s 19832
+ 726 400
s 21220
= 21221 214
refl 21219
law 21223
subst 21222 19832 726 5750 21224
+ 148 555
+ 51 21226
= 1 21221
= 21221 1
+ 21226 51
+ 400 726
+ 21231 51
= 21232 1
+ 148 19183
spec 10869 555 10875
+ 148 5137
+ 400 4763
= 21237 3031
refl 21236
law 21239
subst 21238 5137 19183 20410 21240
+ 21231 1
+ 400 7571
= 21242 21243
spec 10888 555 10889
spec 21244 51 21245
subst 21233 21236 21234 21241 21246
subst 21233 21234 21227 21235 21247
s 21226
= 1 21232
+ 21226 0
s 21251
+ 21231 0
s 21253
= 21254 214
add0 21226
law 21256
refl 21252
law 21258
subst 21255 21251 21226 21257 21259
addS 21226 0
law 21261
subst 21233 21252 21249 21260 21262
refl 21230
law 21264
subst 21250 21230 21249 21263 21265
spec 20408 148 20409
subst 21222 19832 21226 21267 21224
subst 21229 21249 21230 21266 21268
subst 21229 21230 21227 21248 21269
subst 21228 21219 21227 21270 21224
+ 19183 148
+ 20382 400
= 21273 1
+ 51 19832
+ 51 21220
= 21276 252
refl 21275
law 21278
subst 21277 19832 21226 21267 21279
+ 20382 1
+ 51 7571
= 21281 21282
spec 6229 555 6230
spec 21283 148 21284
subst 21274 21275 21227 21280 21285
= 20726 10835
refl 20656
law 21288
subst 21287 2697 19183 20427 21289
subst 21218 21272 21227 21286 21290
subst 21218 21227 21219 21271 21291
subst 21218 21219 2892 21225 21292
mp 20657 21217 21293
= 4494 3919
imp 21295 89
all 21296
imp 21297 89
+ 3924 548
= 17 21299
imp 21300 89
all 21301
imp 21302 89
imp 21303 89
imp 21298 21304
imp 21305 89
imp 21306 89
imp 3916 21307
imp 21308 89
imp 21309 89
imp 2430 21310
imp 21311 89
imp 21312 89
all 21313
imp 21314 89
imp 21315 89
all 21316
imp 21317 89
imp 2756 14630
imp 21319 89
imp 21320 89
imp 2430 21321
imp 21322 89
imp 21323 89
all 21324
imp 21325 89
imp 21326 89
all 21327
imp 21328 89
* 2757 133
s 21330
+ 21331 1
= 21332 10247
imp 21333 89
all 21334
imp 21335 89
+ 10252 21330
= 17 21337
imp 21338 89
all 21339
imp 21340 89
imp 21341 89
imp 21336 21342
imp 21343 89
imp 21344 89
imp 10244 21345
imp 21346 89
imp 21347 89
imp 2430 21348
imp 21349 89
imp 21350 89
all 21351
imp 21352 89
imp 21353 89
all 21354
imp 21355 89
imp 21329 21356
spec 2561 726 5750
spec 21357 133 21358
mp 21318 21359 5750
mp 20655 21294 21360
imp 3916 6046
imp 21362 89
imp 21363 89
imp 2430 21364
imp 21365 89
imp 21366 89
all 21367
imp 21368 89
imp 21369 89
all 21370
imp 21371 89
* 3917 133
s 21373
+ 21374 1
= 21375 4058
imp 21376 89
all 21377
imp 21378 89
+ 4063 21373
= 17 21380
imp 21381 89
all 21382
imp 21383 89
imp 21384 89
imp 21379 21385
imp 21386 89
imp 21387 89
imp 4055 21388
imp 21389 89
imp 21390 89
imp 2430 21391
imp 21392 89
imp 21393 89
all 21394
imp 21395 89
imp 21396 89
all 21397
imp 21398 89
imp 21372 21399
spec 2561 555 5750
spec 21400 17 21401
mp 4157 21402 5750
mp 20628 21361 21403
mp 3765 21404 5750
subst 20601 20175 20170 21405 20597
subst 20172 20175 20166 20600 21406
* 2857 1
= 20168 21408
= 19832 726
imp 16044 13759
imp 16109 13807
imp 21412 89
imp 21413 89
imp 16085 21414
imp 21415 89
imp 21416 89
imp 16051 21417
imp 21418 89
imp 21419 89
all 21420
imp 21421 89
imp 21422 89
all 21423
imp 21424 89
imp 21425 89
all 21426
imp 21427 89
imp 21428 89
all 21429
imp 21430 89
imp 16049 21431
imp 21432 89
imp 21411 21433
imp 21434 89
imp 16867 13899
imp 16899 13948
imp 21437 89
imp 21438 89
imp 16192 21439
imp 21440 89
imp 21441 89
imp 16875 21442
imp 21443 89
imp 21444 89
all 21445
imp 21446 89
imp 21447 89
all 21448
imp 21449 89
imp 21450 89
all 21451
imp 21452 89
imp 21453 89
all 21454
imp 21455 89
imp 16873 21456
imp 21457 89
imp 21436 21458
imp 21459 89
= 21220 908
= 2698 2759
imp 21462 89
all 21463
imp 21464 89
+ 2764 555
= 17 21466
imp 21467 89
all 21468
imp 21469 89
imp 21470 89
imp 21465 21471
imp 21472 89
imp 21473 89
imp 2756 21474
imp 21475 89
imp 21476 89
imp 2430 21477
imp 21478 89
imp 21479 89
all 21480
imp 21481 89
imp 21482 89
all 21483
imp 21484 89
* 274 555
= 21486 148
imp 20092 21487
imp 21318 21488
imp 21485 21489
imp 21461 21490
imp 21460 21491
imp 17073 20848
imp 17105 20885
imp 21494 89
imp 21495 89
imp 16985 21496
imp 21497 89
imp 21498 89
imp 17081 21499
imp 21500 89
imp 21501 89
all 21502
imp 21503 89
imp 21504 89
all 21505
imp 21506 89
imp 21507 89
all 21508
imp 21509 89
imp 21510 89
all 21511
imp 21512 89
imp 17079 21513
imp 21514 89
imp 21493 21515
imp 21516 89
+ 908 548
= 21518 2357
= 5968 2723
imp 21520 89
all 21521
imp 21522 89
+ 2728 726
= 17 21524
imp 21525 89
all 21526
imp 21527 89
imp 21528 89
imp 21523 21529
imp 21530 89
imp 21531 89
imp 2718 21532
imp 21533 89
imp 21534 89
imp 2430 21535
imp 21536 89
imp 21537 89
all 21538
imp 21539 89
imp 21540 89
all 21541
imp 21542 89
= 2819 400
imp 20836 21544
imp 2784 21545
imp 21543 21546
imp 21519 21547
imp 21517 21548
all 21549
imp 17312 20924
imp 17344 20996
imp 21552 89
imp 21553 89
imp 17226 21554
imp 21555 89
imp 21556 89
imp 17320 21557
imp 21558 89
imp 21559 89
all 21560
imp 21561 89
imp 21562 89
all 21563
imp 21564 89
imp 21565 89
all 21566
imp 21567 89
imp 21568 89
all 21569
imp 21570 89
imp 17318 21571
imp 21572 89
imp 21551 21573
imp 21574 89
+ 2357 555
= 21576 2285
imp 19513 13724
imp 11121 21578
imp 15710 21579
imp 21577 21580
imp 21575 21581
all 21582
all 21583
= 2357 0
imp 18421 21585
* 59 2749
= 21587 17
imp 21588 89
imp 2818 21589
imp 21590 89
imp 21591 89
imp 18453 21592
imp 21593 89
imp 21594 89
imp 17429 21595
imp 21596 89
imp 21597 89
imp 18429 21598
imp 21599 89
imp 21600 89
all 21601
imp 21602 89
imp 21603 89
all 21604
imp 21605 89
imp 21606 89
all 21607
imp 21608 89
imp 21609 89
all 21610
imp 21611 89
imp 18427 21612
imp 21613 89
imp 21586 21614
imp 21615 89
imp 2818 13803
imp 16109 21617
imp 16085 21618
imp 16051 21619
imp 21616 21620
all 21621
all 21622
all 21623
= 18494 2720
imp 21625 89
all 21626
imp 21627 89
imp 21628 1944
+ 2720 1
= 21630 2749
imp 21631 89
all 21632
imp 21633 89
+ 6603 133
= 21635 6647
= 598 17404
imp 21637 89
all 21638
imp 21639 89
+ 17409 148
= 17 21641
imp 21642 89
all 21643
imp 21644 89
imp 21645 89
imp 21640 21646
imp 21647 89
imp 21648 89
imp 17402 21649
imp 21650 89
imp 21651 89
imp 2430 21652
imp 21653 89
imp 21654 89
all 21655
imp 21656 89
imp 21657 89
all 21658
imp 21659 89
imp 21660 2824
imp 21661 89
imp 21662 89
imp 18538 21663
imp 21664 89
imp 21665 89
imp 21636 21666
imp 21667 89
imp 21668 89
all 21669
imp 21670 89
imp 21671 89
all 21672
imp 21673 89
imp 21674 89
all 21675
imp 21676 89
imp 21677 89
all 21678
imp 21679 89
imp 21634 21680
imp 21681 89
imp 21629 21682
imp 21683 89
imp 16899 2922
imp 16192 21685
imp 16875 21686
imp 21684 21687
all 21688
all 21689
all 21690
all 21691
+ 10358 1
= 21693 548
imp 21694 89
all 21695
imp 21696 89
imp 21697 1944
= 2704 2711
imp 21699 89
all 21700
imp 21701 89
= 2709 6738
= 190 21143
imp 21704 89
all 21705
imp 21706 89
imp 21707 2454
all 21708
all 21709
* 20932 5
s 21711
= 2719 21712
imp 21713 89
all 21714
imp 21715 89
* 1 21712
+ 21717 400
= 17 21718
imp 21719 89
all 21720
imp 21721 89
imp 21722 89
imp 21716 21723
imp 21724 89
imp 21725 89
imp 21710 21726
imp 21727 89
imp 21728 89
imp 2430 21729
imp 21730 89
imp 21731 89
all 21732
imp 21733 89
imp 21734 89
all 21735
imp 21736 89
imp 21737 2827
imp 21738 89
imp 21739 89
imp 21703 21740
imp 21741 89
imp 21742 89
all 21743
imp 21744 89
imp 21745 89
all 21746
imp 21747 89
imp 21748 89
all 21749
imp 21750 89
imp 21751 89
all 21752
imp 21753 89
imp 21702 21754
imp 21755 89
imp 21698 21756
imp 21757 89
= 2317 2749
imp 16985 2923
imp 21759 21760
imp 21758 21761
all 21762
all 21763
all 21764
all 21765
all 21766
spec 2932 726 5750
spec 21767 555 21768
spec 21692 548 21769
spec 21624 148 21770
spec 21584 133 21771
spec 21550 17 21772
spec 21492 5 21773
mp 21435 21774 5750
mp 21410 21775 5750
mp 21318 21776 5750
mp 4157 21777 5750
mp 3765 21778 5750
refl 20165
law 21780
subst 21409 20164 133 21779 21781
subst 20169 20170 20166 21407 21782
* 5 17771
* 17 20189
* 5 21785
+ 21784 21786
= 1 20168
* 20382 21784
+ 51 908
* 17 17859
* 21790 21791
= 21792 1
* 51 21784
* 726 21784
+ 21794 21795
* 51 21791
* 908 21791
+ 21797 21798
= 21799 1
+ 21784 21795
+ 21791 21798
+ 21791 1
= 21802 21803
= 21798 1
* 726 17771
* 5 21806
* 908 17859
* 17 21808
= 21809 70
= 21808 1
* 17 5200
* 133 12524
= 21813 274
* 908 1
* 1 908
= 21815 21816
spec 66 726 5750
spec 21817 548 21818
refl 21812
law 21820
subst 21814 5200 20189 21819 21821
* 20292 548
* 133 908
* 21824 1
* 133 21815
= 21825 21826
spec 18648 726 18649
spec 21827 548 21828
* 20299 548
* 908 133
* 21831 555
= 21832 17774
spec 21817 17 21818
refl 21830
law 21835
subst 21833 20299 20292 21834 21836
= 1 21832
* 21831 1
* 908 274
= 21839 21840
* 2357 5
* 21842 1
* 2357 59
= 21843 21844
all 21845
spec 86 726 5750
spec 21846 17 21847
spec 21841 548 21848
subst 21838 21830 21806 21849 21836
subst 21811 21830 21823 21837 21850
subst 21811 21823 21812 21829 21851
subst 21811 21812 21785 21822 21852
refl 21807
law 21854
subst 21810 21806 21785 21853 21855
* 3602 17771
* 17 908
* 21858 1
* 17 21815
= 21859 21860
spec 18629 726 18630
spec 21861 17771 21862
* 17638 17771
* 908 17
* 21865 17859
* 1 17859
= 21866 21867
spec 21817 5 21818
refl 21864
law 21870
subst 21868 17638 3602 21869 21871
= 1 21866
* 21865 1
* 908 70
= 21874 21875
spec 21846 5 21847
spec 21876 17771 21877
subst 21873 21864 21795 21878 21871
subst 21805 21864 21857 21872 21879
subst 21805 21857 21807 21863 21880
subst 21805 21807 21786 21856 21881
refl 21801
law 21883
subst 21804 21795 21786 21882 21884
+ 1 21798
= 21799 21886
spec 56 21784 5750
refl 21796
law 21889
subst 21887 21794 21784 21888 21890
subst 21800 21801 21787 21885 21891
* 21790 1
+ 55 21815
= 21893 21894
spec 6190 726 6191
spec 21895 21784 21896
subst 21793 21796 21787 21892 21897
* 20382 20164
* 21790 20167
= 21900 21893
= 20167 1
* 16587 548
spec 18625 548 18631
= 20167 17774
refl 20164
law 21906
subst 21905 69 16587 18638 21907
subst 21902 21903 21784 21904 21908
refl 21899
law 21910
subst 21901 20164 21784 21909 21911
* 1 20167
= 20168 21913
= 2857 1
+ 1 908
= 16869 21916
spec 15 726 5750
spec 21917 51 21918
= 1 4803
= 4803 1
+ 908 0
s 21922
= 21923 214
add0 726
law 21925
refl 20414
law 21927
subst 21924 20413 726 21926 21928
addS 726 0
law 21930
subst 21921 20414 2892 21929 21931
refl 4763
law 21933
subst 21920 4763 2892 21932 21934
subst 21915 4763 20382 21919 21935
subst 21914 2892 20382 21936 21781
subst 20169 21899 21789 21912 21937
subst 20169 21789 21787 21898 21938
subst 21788 20165 21787 21939 21781
* 20190 16587
* 555 908
+ 555 21942
* 21943 1384
= 21944 1
* 548 16587
* 20189 16587
+ 21946 21947
* 555 1384
* 21942 1384
+ 21949 21950
= 21951 1
+ 21784 21947
+ 21791 21950
= 21954 21803
= 21950 1
* 5 20292
* 548 21957
* 17 21824
* 555 21959
= 21960 1
* 548 20292
* 5 21962
* 555 21824
* 17 21964
= 21965 70
= 21964 1
* 17771 726
spec 19232 726 19233
* 7218 726
* 17601 908
= 21971 21816
refl 21970
law 21973
subst 21972 7218 17771 17777 21974
= 1 21971
* 17601 1
* 555 274
= 21977 21978
* 17638 1
* 726 59
= 21980 21981
all 21982
spec 86 548 5750
spec 21983 17 21984
spec 21979 726 21985
subst 21976 21970 21962 21986 21974
subst 21967 21970 21968 21975 21987
subst 21967 21968 21785 21969 21988
refl 21963
law 21990
subst 21966 21962 21785 21989 21991
* 3558 20292
* 20207 1
* 17 17773
= 21994 21995
spec 18629 548 18630
spec 21996 20292 21997
* 1976 20292
* 11333 21824
* 1 21824
= 22000 22001
spec 17775 5 17776
refl 21999
law 22004
subst 22002 1976 3558 22003 22005
= 1 22000
* 11333 1
* 555 70
= 22008 22009
spec 21983 5 21984
spec 22010 20292 22011
subst 22007 21999 21958 22012 22005
subst 21961 21999 21993 22006 22013
subst 21961 21993 21963 21998 22014
subst 21961 21963 21786 21992 22015
* 726 16587
* 548 22017
* 908 1384
* 555 22019
= 22020 17773
= 22019 1
* 5 20299
* 17 21831
= 22024 70
refl 22023
law 22026
subst 22025 20299 20292 21834 22027
* 3602 17
spec 21861 17 21862
* 17638 17
* 21865 133
= 22032 3632
refl 22031
law 22034
subst 22033 17638 3602 21869 22035
= 1 22032
spec 21876 17 21877
subst 22037 22031 22017 22038 22035
subst 22022 22031 22029 22036 22039
subst 22022 22029 22023 22030 22040
subst 22022 22023 21957 22028 22041
refl 22018
law 22043
subst 22021 22017 21957 22042 22044
* 21942 1
* 555 21815
= 22046 22047
spec 21983 726 21984
spec 22048 16587 22049
subst 21956 22018 21958 22045 22050
subst 21956 21958 21786 22016 22051
refl 21953
law 22053
subst 21955 21947 21786 22052 22054
+ 1 21950
= 21951 22056
= 21949 1
* 5 7218
* 17 17601
= 22060 70
refl 22059
law 22062
subst 22061 7218 17771 17777 22063
* 3558 17
spec 21996 17 21997
* 1976 17
* 11333 133
= 22068 3632
refl 22067
law 22070
subst 22069 1976 3558 22003 22071
= 1 22068
spec 22010 17 22011
subst 22073 22067 21946 22074 22071
subst 22058 22067 22065 22072 22075
subst 22058 22065 22059 22066 22076
subst 22058 22059 21784 22064 22077
refl 21948
law 22079
subst 22057 21946 21784 22078 22080
subst 21952 21953 21787 22055 22081
* 21943 1
+ 17773 22046
= 22083 22084
* 17298 1
+ 20284 59
= 22086 22087
all 22088
spec 80 548 5750
spec 22089 20189 22090
spec 22085 16587 22091
subst 21945 21948 21787 22082 22092
* 20190 69
* 21943 384
= 22095 22083
refl 22094
law 22097
subst 22096 69 16587 18638 22098
= 20162 20378
= 20143 1
* 20382 548
* 21790 555
= 22103 1
+ 2236 5200
* 51 555
+ 22106 12524
= 22107 1
+ 548 5200
+ 555 12524
= 22110 6547
refl 22109
law 22112
subst 22111 5200 20189 21819 22113
+ 1 12524
= 22107 22115
spec 56 548 5750
refl 22105
law 22118
subst 22116 2236 548 22117 22119
subst 22108 22109 20190 22114 22120
spec 21895 548 21896
subst 22104 22105 20190 22121 22122
= 20143 17774
refl 20137
law 22125
subst 22124 2892 20382 21936 22126
subst 22101 22102 20190 22123 22127
* 20137 69
refl 22129
law 22130
subst 22100 20137 20190 22128 22131
subst 20163 22094 21941 22099 22132
subst 20163 21941 21787 22093 22133
subst 20163 21787 20165 21940 22134
subst 20163 20165 20166 21783 22135
subst 20161 69 214 5750 22136
mp 20142 20158 22137
mp 20139 5750 22138
intro 22139
gen 22140
mp 20107 20136 22141
intro 22142
dne 22143
mp 20104 5750 22144
intro 22145
gen 22146
mp 20100 20101 22147
intro 22148
dne 22149
mp 20098 5750 22150
intro 22151
gen 22152
mp 20094 20095 22153
intro 22154
dne 22155
mp 20096 5750 22156
intro 22157
gen 22158
mp 20094 20095 22159
intro 22160
dne 22161
mp 20081 5750 22162
intro 22163
gen 22164
mp 4131 20080 22165
intro 22166
dne 22167
mp 4673 5750 22168
intro 22169
= 607 4745
imp 4432 212
imp 3903 22172
imp 7585 212
= 25 548
imp 22175 89
all 22176
imp 22177 89
= 2317 908
imp 4525 3397
imp 22180 89
imp 22181 89
imp 22179 22182
imp 22183 89
imp 22184 89
all 22185
imp 22186 89
imp 22187 89
all 22188
imp 22189 89
imp 22190 89
all 22191
imp 22192 89
imp 22193 89
all 22194
imp 22195 89
imp 22178 22196
imp 22197 89
imp 22174 22198
imp 22199 89
imp 22200 212
imp 7585 22201
all 22202
spec 4126 133 5750
spec 22203 17 22204
spec 22173 5 22205
mp 1679 22206 5750
mp 4181 22207 5750
subst 986 5 0 22208 8857
* 597 0
= 22210 8177
imp 4046 212
imp 4083 4019
imp 22213 89
imp 22214 89
imp 4048 22215
imp 22216 89
imp 22217 89
all 22218
imp 22219 89
imp 22220 89
all 22221
imp 22222 89
imp 22223 89
all 22224
imp 22225 89
imp 22226 89
all 22227
imp 22228 89
imp 603 22229
imp 22230 89
imp 22212 22231
imp 22232 89
imp 22233 212
imp 4046 22234
imp 7358 212
= 25 2521
imp 22237 89
all 22238
imp 22239 89
= 2317 2857
imp 12875 3397
imp 22242 89
imp 22243 89
imp 22241 22244
imp 22245 89
imp 22246 89
all 22247
imp 22248 89
imp 22249 89
all 22250
imp 22251 89
imp 22252 89
all 22253
imp 22254 89
imp 22255 89
all 22256
imp 22257 89
imp 22240 22258
imp 22259 89
imp 22236 22260
imp 22261 89
imp 22262 212
imp 7358 22263
all 22264
spec 4126 319 5750
spec 22265 189 22266
spec 22235 1 22267
= 4042 6
imp 22269 89
all 22270
imp 22271 89
imp 7579 22272
spec 196 319 5750
spec 22273 17 22274
mp 1679 22275 5750
mp 4311 22268 22276
mp 4670 22277 5750
subst 776 1 0 22278 9621
= 22210 1
* 0 189
= 1 20052
= 20052 1
* 0 7991
spec 49 7991 5750
= 20052 48
refl 22281
law 22287
subst 22286 189 7991 8173 22288
subst 22283 22284 0 22285 22289
subst 22282 22281 0 22290 22288
* 6126 0
mul0 6126
law 22293
= 22210 7526
* 319 0
refl 22296
law 22297
subst 22295 319 6126 6253 22298
subst 22280 22292 0 22294 22299
subst 22280 0 22281 22291 22300
subst 22211 0 1 22279 22301
subst 22171 0 5 22209 22302
mp 4673 5750 22303
intro 22304
mp 20075 22170 22305
intro 22306
dne 22307
intro 22308
intro 22309
gen 22310
gen 22311
gen 22312
gen 22313
mp 4679 20074 22314
intro 22315
imp 308 300
spec 227 5 5750
spec 22317 1 22318
mp 221 22319 5750
imp 4132 408
imp 153 212
imp 22322 89
imp 22321 22323
imp 22324 89
imp 22325 89
all 22326
imp 22327 89
spec 22326 1 5750
intro 5750
mp 4639 5750 22330
mp 138 5750 5750
intro 22332
dne 22333
intro 22334
mp 4640 22331 22335
intro 22336
mp 4643 22329 22337
intro 22338
mp 22328 5750 22339
intro 22340
gen 22341
mp 224 22320 22342
intro 22343
dne 22344
mp 4646 5750 22345
intro 22346
+ 1 0
= 22348 5
imp 225 22349
imp 129 3728
imp 22351 89
imp 22350 22352
imp 22353 89
spec 4644 0 5750
+ 5 0
= 22356 1
spec 235 1 5750
spec 234 5 22358
mp 225 22359 5750
mp 129 22360 5750
add0 1
law 22362
subst 22357 1 5 22361 22363
intro 22364
mp 22350 5750 22365
intro 7543
mp 22351 22366 22367
intro 22368
mp 22354 22355 22369
intro 22370
mp 4646 5750 22371
intro 22372
mp 221 22347 22373
intro 22374
dne 22375
gen 22376
gen 22377
mp 4648 22316 22378
intro 22379
imp 2434 3815
= 2 17
imp 22382 89
all 22383
imp 22384 89
= 3817 400
imp 3067 3875
imp 22387 89
imp 22388 89
imp 22386 22389
imp 22390 89
imp 22391 89
all 22392
imp 22393 89
imp 22394 89
all 22395
imp 22396 89
imp 22397 89
all 22398
imp 22399 89
imp 22400 89
all 22401
imp 22402 89
imp 22385 22403
imp 22404 89
imp 22381 22405
imp 22406 89
= 701 0
imp 22408 89
all 22409
imp 22410 89
imp 22411 212
= 2 133
imp 22413 89
all 22414
imp 22415 89
= 3817 548
imp 2884 4603
imp 22418 89
imp 22419 89
imp 22417 22420
imp 22421 89
imp 22422 89
all 22423
imp 22424 89
imp 22425 89
all 22426
imp 22427 89
imp 22428 89
all 22429
imp 22430 89
imp 22431 89
all 22432
imp 22433 89
imp 22416 22434
imp 22435 89
imp 22412 22436
imp 22437 89
= 5 55
imp 22438 22439
imp 2469 22440
imp 16407 22441
imp 16465 4474
imp 22443 89
imp 22444 89
imp 3866 22445
imp 22446 89
imp 22447 89
all 22448
imp 22449 89
imp 22450 89
all 22451
imp 22452 89
imp 4624 4433
imp 3866 22454
imp 22453 22455
all 22456
= 2698 0
imp 22458 89
all 22459
imp 22460 89
imp 22461 212
= 2 555
imp 22463 89
all 22464
imp 22465 89
= 3817 2357
imp 2748 4603
imp 22468 89
imp 22469 89
imp 22467 22470
imp 22471 89
imp 22472 89
all 22473
imp 22474 89
imp 22475 89
all 22476
imp 22477 89
imp 22478 89
all 22479
imp 22480 89
imp 22481 89
all 22482
imp 22483 89
imp 22466 22484
imp 22485 89
imp 22462 22486
imp 22487 89
imp 22488 4474
imp 22489 89
imp 22490 89
imp 3866 22491
imp 22492 89
imp 22493 89
all 22494
imp 22495 89
imp 22496 89
all 22497
imp 22498 89
imp 16396 4433
imp 3866 22500
imp 22499 22501
all 22502
all 22503
= 5968 548
imp 22505 89
all 22506
imp 22507 89
imp 22508 212
= 2704 726
imp 22510 89
all 22511
imp 22512 89
= 2709 2285
imp 15710 3348
imp 22515 89
imp 22516 89
imp 22514 22517
imp 22518 89
imp 22519 89
all 22520
imp 22521 89
imp 22522 89
all 22523
imp 22524 89
imp 22525 89
all 22526
imp 22527 89
imp 22528 89
all 22529
imp 22530 89
imp 22513 22531
imp 22532 89
imp 22509 22533
imp 22534 89
imp 22535 4474
imp 22536 89
imp 22537 89
imp 2919 22538
imp 22539 89
imp 22540 89
all 22541
imp 22542 89
imp 22543 89
all 22544
imp 22545 89
= 4494 148
imp 22547 89
all 22548
imp 22549 89
imp 22550 212
= 3042 908
imp 4525 3109
imp 22553 89
imp 22554 89
imp 22552 22555
imp 22556 89
imp 22557 89
all 22558
imp 22559 89
imp 22560 89
all 22561
imp 22562 89
imp 22563 89
all 22564
imp 22565 89
imp 22566 89
all 22567
imp 22568 89
imp 14546 22569
imp 22570 89
imp 22551 22571
imp 22572 89
imp 22573 4433
imp 3002 22574
imp 22546 22575
all 22576
all 22577
all 22578
spec 4492 5 5750
spec 22579 0 22580
spec 22504 1 22581
spec 22457 51 22582
spec 22442 51 22583
mp 4635 22584 5750
mp 2469 22585 5750
spec 3896 5 5750
mp 22407 22586 22587
subst 125 1601 51 8125 22588
intro 22589
gen 22590
gen 22591
mp 4638 22380 22592
intro 22593
+ 786 1
= 22595 17
imp 22596 89
all 22597
imp 22598 89
= 134 786
imp 22600 89
all 22601
imp 22602 89
= 149 1511
imp 22604 89
all 22605
imp 22606 89
+ 1511 1
= 22608 5
imp 22609 89
all 22610
imp 22611 89
imp 22612 671
imp 22607 22613
spec 10006 5611 10007
spec 22614 5 22615
= 17 5611
imp 15029 671
spec 131 17 5750
spec 22618 5611 22619
= 1 786
refl 5611
law 22622
subst 22621 5611 17 8062 22623
mp 22617 22620 22624
mp 22603 22616 22625
= 19138 17
imp 22627 89
all 22628
imp 22629 89
= 22595 4941
imp 22631 89
all 22632
imp 22633 89
= 22608 1379
imp 22635 89
all 22636
imp 22637 89
= 19884 5
imp 22639 89
all 22640
imp 22641 89
imp 22642 22612
imp 22638 22643
+ 10898 1
= 22645 17
imp 22646 89
all 22647
imp 22648 89
= 22645 5
imp 22650 89
all 22651
imp 22652 89
imp 129 22653
imp 22649 22654
all 22655
spec 146 5611 5750
spec 22656 2388 22657
spec 22644 5 22658
= 22608 69
imp 22660 89
all 22661
imp 22662 89
imp 671 22663
imp 261 22664
+ 5611 1
= 22666 169
imp 22667 89
all 22668
imp 22669 89
imp 129 22670
imp 529 22671
all 22672
all 22673
spec 178 51 5750
spec 22674 1 22675
spec 22673 17 22676
spec 22665 17 22677
mp 265 22678 20127
spec 107 17 5750
mp 8587 22679 22680
mp 22634 22659 22681
= 2388 5
= 4941 1
imp 22684 22642
spec 131 2388 5750
spec 22685 5 22686
imp 4472 4950
imp 22688 89
imp 22689 89
imp 2919 22690
imp 22691 89
imp 22692 89
all 22693
imp 22694 89
imp 22695 89
all 22696
imp 22697 89
imp 16027 4474
imp 22699 89
imp 22700 89
imp 3224 22701
imp 22702 89
imp 22703 89
all 22704
imp 22705 89
imp 22706 89
all 22707
imp 22708 89
imp 4573 4433
imp 3765 22710
imp 22709 22711
imp 16133 18365
imp 22713 89
imp 22714 89
imp 3102 22715
imp 22716 89
imp 22717 89
all 22718
imp 22719 89
imp 22720 89
all 22721
imp 22722 89
imp 4472 4949
imp 2919 22724
imp 22723 22725
all 22726
imp 16027 4433
imp 3224 22728
imp 17715 22729
all 22730
all 22731
= 16939 548
imp 22733 89
all 22734
imp 22735 89
imp 22736 212
= 2704 2285
imp 22738 89
all 22739
imp 22740 89
= 2709 2749
imp 16985 3348
imp 22743 89
imp 22744 89
imp 22742 22745
imp 22746 89
imp 22747 89
all 22748
imp 22749 89
imp 22750 89
all 22751
imp 22752 89
imp 22753 89
all 22754
imp 22755 89
imp 22756 89
all 22757
imp 22758 89
imp 22741 22759
imp 22760 89
imp 22737 22761
imp 22762 89
imp 22763 4474
imp 22764 89
imp 22765 89
imp 2919 22766
imp 22767 89
imp 22768 89
all 22769
imp 22770 89
imp 22771 89
all 22772
imp 22773 89
imp 16541 4433
imp 3002 22775
imp 22774 22776
all 22777
all 22778
all 22779
spec 4492 148 5750
spec 22780 133 22781
spec 22732 5 22782
spec 22727 1 22783
spec 22712 17 22784
mp 22698 22785 5750
mp 2818 22786 5750
mp 4710 22787 5750
subst 986 5 2388 22788 8857
mp 22683 22687 22789
mp 22630 22682 22790
mp 22599 22626 22791
mp 138 5750 22792
intro 22793
gen 22794
mp 20100 20101 22795
intro 22796
dne 22797
intro 22798
intro 22799
gen 22800
gen 22801
gen 22802
gen 22803
mp 4590 22594 22804
intro 22805
= 64 1243
= 4494 2894
imp 22808 89
all 22809
imp 22810 89
+ 2899 548
= 17 22812
imp 22813 89
all 22814
imp 22815 89
imp 22816 89
imp 22811 22817
imp 22818 89
imp 22819 89
imp 2891 22820
imp 22821 89
imp 22822 89
imp 2430 22823
imp 22824 89
imp 22825 89
all 22826
imp 22827 89
imp 22828 89
all 22829
imp 22830 89
imp 20836 1259
imp 2884 22832
imp 19513 125
imp 3102 22834
all 22835
spec 2695 400 5750
spec 22836 5 22837
spec 22833 133 22838
mp 2919 22839 5750
mp 22831 22840 5750
subst 986 5 133 22841 8857
= 1153 1243
imp 2702 1031
imp 2784 4686
imp 22845 89
imp 22846 89
imp 2748 22847
imp 22848 89
imp 22849 89
imp 2710 22850
imp 22851 89
imp 22852 89
all 22853
imp 22854 89
imp 22855 89
all 22856
imp 22857 89
imp 22858 89
all 22859
imp 22860 89
imp 22861 89
all 22862
imp 22863 89
imp 2708 22864
imp 22865 89
imp 22844 22866
imp 22867 89
imp 16027 125
imp 18364 22869
imp 16044 1051
imp 16109 3950
imp 22872 89
imp 22873 89
imp 16085 22874
imp 22875 89
imp 22876 89
imp 16051 22877
imp 22878 89
imp 22879 89
all 22880
imp 22881 89
imp 22882 89
all 22883
imp 22884 89
imp 22885 89
all 22886
imp 22887 89
imp 22888 89
all 22889
imp 22890 89
imp 16049 22891
imp 22892 89
imp 22871 22893
imp 22894 89
imp 16133 125
imp 22895 22896
all 22897
imp 17532 1051
imp 16192 4160
imp 22900 89
imp 22901 89
imp 17538 22902
imp 22903 89
imp 22904 89
all 22905
imp 22906 89
imp 22907 89
all 22908
imp 22909 89
imp 22910 89
all 22911
imp 22912 89
imp 22913 89
all 22914
imp 22915 89
imp 17537 22916
imp 22917 89
imp 22899 22918
imp 22919 89
imp 17559 125
imp 22920 22921
all 22922
all 22923
spec 4208 548 5750
spec 22924 400 22925
spec 22898 1 22926
spec 22870 17 22927
mp 4472 22928 5750
mp 22868 22929 5750
subst 776 1 17 22930 9621
refl 384
law 22932
subst 22843 17 1 22931 22933
subst 22807 133 5 22842 22934
subst 6017 59 384 22935 5750
intro 22936
mp 4473 5750 5750
intro 22938
intro 22939
mp 4475 5750 22940
intro 22941
dne 22942
mp 4473 22937 22943
intro 22944
mp 4472 5750 5750
intro 22946
intro 22947
mp 4475 5750 22948
intro 22949
dne 22950
mp 4472 22945 22951
intro 22952
mp 4476 5750 5750
intro 22954
intro 22955
mp 4478 5750 22956
intro 22957
dne 22958
mp 4476 22953 22959
intro 22960
mp 2919 5750 5750
intro 22962
intro 22963
mp 4478 5750 22964
intro 22965
dne 22966
mp 2919 22961 22967
intro 22968
mp 4479 22969 5750
mp 18255 5750 22970
intro 22971
gen 22972
mp 4481 5750 22973
intro 22974
dne 22975
mp 18224 5750 22976
intro 22977
gen 22978
mp 4484 5750 22979
intro 22980
dne 22981
intro 22982
intro 22983
intro 22984
gen 22985
gen 22986
gen 22987
gen 22988
gen 22989
mp 4493 22806 22990
intro 22991
spec 2565 1 5750
imp 4584 89
all 22994
imp 22995 89
imp 4203 89
all 22997
= 2719 17
imp 22999 89
all 23000
imp 23001 89
imp 23002 212
= 25 400
imp 23004 89
all 23005
imp 23006 89
= 2317 726
imp 3944 3397
imp 23009 89
imp 23010 89
imp 23008 23011
imp 23012 89
imp 23013 89
all 23014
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
imp 23007 23025
imp 23026 89
imp 23003 23027
imp 23028 89
imp 23029 89
all 23030
imp 23031 89
spec 4375 17 5750
spec 23032 5 23033
imp 15922 89
= 384 59
imp 23036 89
imp 4573 23037
imp 23038 89
imp 23039 89
imp 3765 23040
imp 23041 89
imp 23042 89
all 23043
imp 23044 89
imp 23045 89
all 23046
imp 23047 89
spec 15921 59 5750
= 2719 2793
imp 23050 89
all 23051
imp 23052 89
+ 2798 400
= 17 23054
imp 23055 89
all 23056
imp 23057 89
imp 23058 89
imp 23053 23059
imp 23060 89
imp 23061 89
imp 2791 23062
imp 23063 89
imp 23064 89
imp 2430 23065
imp 23066 89
imp 23067 89
all 23068
imp 23069 89
imp 23070 89
all 23071
imp 23072 89
= 69 70
imp 23074 89
imp 4432 23075
imp 23076 89
imp 23077 89
imp 23073 23078
imp 23079 89
imp 23080 89
all 23081
imp 23082 89
spec 23046 5 5750
= 59 59
imp 23085 89
imp 4203 23086
imp 23087 89
imp 23088 89
imp 2691 23089
imp 23090 89
spec 23081 1 5750
mp 2691 5750 5750
mp 4203 5750 5750
mp 23085 23094 20132
intro 23095
mp 23088 23093 23096
intro 23097
mp 23091 23092 23098
intro 23099
mp 23083 23084 23100
intro 23101
mp 23048 23049 23102
intro 23103
mp 23035 5750 23104
intro 23105
gen 23106
mp 22998 23034 23107
intro 23108
dne 23109
mp 22996 5750 23110
intro 23111
gen 23112
mp 2564 22993 23113
intro 23114
dne 23115
gen 23116
gen 23117
mp 4450 22992 23118
intro 23119
= 2719 133
imp 23121 89
all 23122
imp 23123 89
imp 23124 1051
= 3161 726
imp 3944 4160
imp 23127 89
imp 23128 89
imp 23126 23129
imp 23130 89
imp 23131 89
all 23132
imp 23133 89
imp 23134 89
all 23135
imp 23136 89
imp 23137 89
all 23138
imp 23139 89
imp 23140 89
all 23141
imp 23142 89
imp 14536 23143
imp 23144 89
imp 23125 23145
imp 23146 89
imp 22550 1031
imp 4525 4689
imp 23149 89
imp 23150 89
imp 22552 23151
imp 23152 89
imp 23153 89
all 23154
imp 23155 89
imp 23156 89
all 23157
imp 23158 89
imp 23159 89
all 23160
imp 23161 89
imp 23162 89
all 23163
imp 23164 89
imp 14546 23165
imp 23166 89
imp 23148 23167
imp 23168 89
= 2698 400
imp 23170 89
all 23171
imp 23172 89
imp 23173 1296
= 3031 555
imp 23175 89
all 23176
imp 23177 89
= 4500 2357
imp 2748 15975
imp 23180 89
imp 23181 89
imp 23179 23182
imp 23183 89
imp 23184 89
all 23185
imp 23186 89
imp 23187 89
all 23188
imp 23189 89
imp 23190 89
all 23191
imp 23192 89
imp 23193 89
all 23194
imp 23195 89
imp 23178 23196
imp 23197 89
imp 23174 23198
imp 23199 89
* 64 133
= 23201 17
+ 148 400
= 23203 548
+ 400 548
= 23205 555
= 2920 133
imp 22508 1944
imp 15710 2827
imp 23209 89
imp 23210 89
imp 22514 23211
imp 23212 89
imp 23213 89
all 23214
imp 23215 89
imp 23216 89
all 23217
imp 23218 89
imp 23219 89
all 23220
imp 23221 89
imp 23222 89
all 23223
imp 23224 89
imp 22513 23225
imp 23226 89
imp 23208 23227
imp 23228 89
imp 23207 23229
imp 20836 23230
imp 2919 23231
imp 18398 23232
imp 23206 23233
+ 548 555
= 23235 726
= 2698 3919
imp 23237 89
all 23238
imp 23239 89
+ 3924 555
= 17 23241
imp 23242 89
all 23243
imp 23244 89
imp 23245 89
imp 23240 23246
imp 23247 89
imp 23248 89
imp 3916 23249
imp 23250 89
imp 23251 89
imp 2430 23252
imp 23253 89
imp 23254 89
all 23255
imp 23256 89
imp 23257 89
all 23258
imp 23259 89
= 3945 148
= 10664 555
imp 23262 89
all 23263
imp 23264 89
imp 23265 13680
= 11057 2292
imp 11121 13728
imp 23268 89
imp 23269 89
imp 16085 23270
imp 23271 89
imp 23272 89
imp 23267 23273
imp 23274 89
imp 23275 89
all 23276
imp 23277 89
imp 23278 89
all 23279
imp 23280 89
imp 23281 89
all 23282
imp 23283 89
imp 23284 89
all 23285
imp 23286 89
imp 7562 23287
imp 23288 89
imp 23266 23289
imp 23290 89
imp 23261 23291
imp 19513 23292
imp 3224 23293
imp 23260 23294
imp 23236 23295
all 23296
+ 555 726
= 23298 908
= 16148 726
imp 23300 89
all 23301
imp 23302 89
imp 23303 13759
= 7571 2357
imp 23305 89
all 23306
imp 23307 89
= 16050 2720
imp 16192 21414
imp 23310 89
imp 23311 89
imp 23309 23312
imp 23313 89
imp 23314 89
all 23315
imp 23316 89
imp 23317 89
all 23318
imp 23319 89
imp 23320 89
all 23321
imp 23322 89
imp 23323 89
all 23324
imp 23325 89
imp 23308 23326
imp 23327 89
imp 23304 23328
imp 23329 89
imp 4682 23330
imp 21372 23331
imp 3102 23332
imp 4525 23333
imp 23299 23334
all 23335
all 23336
= 16939 908
imp 23338 89
all 23339
imp 23340 89
imp 23341 13899
= 16869 2285
imp 23343 89
all 23344
imp 23345 89
= 16874 2749
imp 16985 21439
imp 23348 89
imp 23349 89
imp 23347 23350
imp 23351 89
imp 23352 89
all 23353
imp 23354 89
imp 23355 89
all 23356
imp 23357 89
imp 23358 89
all 23359
imp 23360 89
imp 23361 89
all 23362
imp 23363 89
imp 23346 23364
imp 23365 89
imp 23342 23366
imp 23367 89
imp 14978 23368
imp 2818 23369
imp 4549 23370
imp 2748 23371
imp 23179 23372
all 23373
all 23374
all 23375
= 17180 2357
imp 23377 89
all 23378
imp 23379 89
imp 23380 1944
= 17075 2292
imp 23382 89
all 23383
imp 23384 89
= 17080 2711
imp 17105 2824
imp 23387 89
imp 23388 89
imp 17226 23389
imp 23390 89
imp 23391 89
imp 23386 23392
imp 23393 89
imp 23394 89
all 23395
imp 23396 89
imp 23397 89
all 23398
imp 23399 89
imp 23400 89
all 23401
imp 23402 89
imp 23403 89
all 23404
imp 23405 89
imp 23385 23406
imp 23407 89
imp 23381 23408
imp 23409 89
imp 2921 23410
imp 2818 23411
imp 2784 23412
imp 15710 23413
imp 22514 23414
all 23415
all 23416
all 23417
all 23418
imp 17479 1944
imp 17429 2827
imp 23421 89
imp 23422 89
imp 17485 23423
imp 23424 89
imp 23425 89
all 23426
imp 23427 89
imp 23428 89
all 23429
imp 23430 89
imp 23431 89
all 23432
imp 23433 89
imp 23434 89
all 23435
imp 23436 89
imp 17484 23437
imp 23438 89
imp 23420 23439
imp 23440 89
imp 2921 23441
imp 2818 23442
imp 2919 23443
imp 16085 23444
imp 18299 23445
all 23446
all 23447
all 23448
all 23449
all 23450
spec 3809 548 5750
spec 23451 148 23452
spec 23419 133 23453
spec 23376 400 23454
spec 23337 17 23455
spec 23297 1 23456
spec 23234 5 23457
= 23205 1
= 1 3162
spec 17574 148 17575
refl 4084
law 23462
subst 23460 4084 23203 23461 23463
subst 23459 4084 548 5750 23464
mp 23204 23458 23465
mp 2884 23466 5750
mp 18220 23467 5750
mp 2919 23468 5750
= 18622 1
* 59 133
= 4084 548
imp 2702 1296
imp 2784 14982
imp 23474 89
imp 23475 89
imp 2748 23476
imp 23477 89
imp 23478 89
imp 2710 23479
imp 23480 89
imp 23481 89
all 23482
imp 23483 89
imp 23484 89
all 23485
imp 23486 89
imp 23487 89
all 23488
imp 23489 89
imp 23490 89
all 23491
imp 23492 89
imp 2708 23493
imp 23494 89
imp 23473 23495
imp 23496 89
imp 16000 1944
imp 11121 2824
imp 23499 89
imp 23500 89
imp 15710 23501
imp 23502 89
imp 23503 89
imp 16006 23504
imp 23505 89
imp 23506 89
all 23507
imp 23508 89
imp 23509 89
all 23510
imp 23511 89
imp 23512 89
all 23513
imp 23514 89
imp 23515 89
all 23516
imp 23517 89
imp 16005 23518
imp 23519 89
imp 23498 23520
imp 23521 89
= 3162 555
* 70 148
= 23524 133
imp 20092 23525
imp 2884 23526
imp 18398 23527
imp 23523 23528
imp 23522 23529
imp 16044 13680
imp 16109 13728
imp 23532 89
imp 23533 89
imp 16085 23534
imp 23535 89
imp 23536 89
imp 16051 23537
imp 23538 89
imp 23539 89
all 23540
imp 23541 89
imp 23542 89
all 23543
imp 23544 89
imp 23545 89
all 23546
imp 23547 89
imp 23548 89
all 23549
imp 23550 89
imp 16049 23551
imp 23552 89
imp 23531 23553
imp 23554 89
= 3274 726
imp 20836 23261
imp 3102 23557
imp 23260 23558
imp 23556 23559
imp 23555 23560
all 23561
imp 16867 13759
imp 16899 13807
imp 23564 89
imp 23565 89
imp 16192 23566
imp 23567 89
imp 23568 89
imp 16875 23569
imp 23570 89
imp 23571 89
all 23572
imp 23573 89
imp 23574 89
all 23575
imp 23576 89
imp 23577 89
all 23578
imp 23579 89
imp 23580 89
all 23581
imp 23582 89
imp 16873 23583
imp 23584 89
imp 23563 23585
imp 23586 89
= 5474 908
imp 19513 4682
imp 4549 23589
imp 4525 23590
imp 23588 23591
imp 23587 23592
all 23593
all 23594
imp 17073 13899
imp 17105 13948
imp 23597 89
imp 23598 89
imp 16985 23599
imp 23600 89
imp 23601 89
imp 17081 23602
imp 23603 89
imp 23604 89
all 23605
imp 23606 89
imp 23607 89
all 23608
imp 23609 89
imp 23610 89
all 23611
imp 23612 89
imp 23613 89
all 23614
imp 23615 89
imp 17079 23616
imp 23617 89
imp 23596 23618
imp 23619 89
imp 2818 14978
imp 2784 23621
imp 2748 23622
imp 2710 23623
imp 23620 23624
all 23625
all 23626
all 23627
imp 17312 1944
imp 17344 2824
imp 23630 89
imp 23631 89
imp 17226 23632
imp 23633 89
imp 23634 89
imp 17320 23635
imp 23636 89
imp 23637 89
all 23638
imp 23639 89
imp 23640 89
all 23641
imp 23642 89
imp 23643 89
all 23644
imp 23645 89
imp 23646 89
all 23647
imp 23648 89
imp 17318 23649
imp 23650 89
imp 23629 23651
imp 23652 89
imp 11121 2922
imp 15710 23654
imp 16006 23655
imp 23653 23656
all 23657
all 23658
all 23659
all 23660
imp 16085 2923
imp 18299 23662
imp 23441 23663
all 23664
all 23665
all 23666
all 23667
all 23668
spec 2932 548 5750
spec 23669 400 23670
spec 23661 133 23671
spec 23628 148 23672
spec 23595 17 23673
spec 23562 5 23674
spec 23530 1 23675
mp 23497 23676 5750
mp 23472 23677 5750
mp 2884 23678 5750
mp 2919 23679 5750
mp 18220 23680 5750
* 1 4941
= 1 18633
= 18633 1
* 16587 1
* 5 70
= 23685 23686
spec 85 5 19145
spec 23687 133 23688
= 18633 6195
= 70 2388
spec 66 5 5750
spec 23691 1 23692
refl 23471
law 23694
subst 23690 59 64 23693 23695
subst 23684 23201 23682 23689 23696
subst 23683 23471 23682 23697 23695
subst 23470 23682 23471 23698 23689
subst 23470 23471 17 23681 23699
mp 23202 23469 23700
mp 23200 5750 23701
intro 23702
gen 23703
mp 18222 18223 23704
intro 23705
dne 23706
mp 23169 5750 23707
intro 23708
gen 23709
mp 18222 18223 23710
intro 23711
dne 23712
mp 23147 5750 23713
intro 23714
gen 23715
mp 18222 18223 23716
intro 23717
dne 23718
intro 23719
intro 23720
gen 23721
gen 23722
gen 23723
gen 23724
mp 4410 23120 23725
intro 23726
= 1645 17
imp 23728 89
all 23729
imp 23730 89
imp 23731 212
= 25 319
imp 23733 89
all 23734
imp 23735 89
= 2317 2521
= 2719 4257
imp 23738 89
all 23739
imp 23740 89
+ 4262 400
= 17 23742
imp 23743 89
all 23744
imp 23745 89
imp 23746 89
imp 23741 23747
imp 23748 89
imp 23749 89
imp 4254 23750
imp 23751 89
imp 23752 89
imp 2430 23753
imp 23754 89
imp 23755 89
all 23756
imp 23757 89
imp 23758 89
all 23759
imp 23760 89
imp 23761 3397
imp 23762 89
imp 23763 89
imp 23737 23764
imp 23765 89
imp 23766 89
all 23767
imp 23768 89
imp 23769 89
all 23770
imp 23771 89
imp 23772 89
all 23773
imp 23774 89
imp 23775 89
all 23776
imp 23777 89
imp 23736 23778
imp 23779 89
imp 23732 23780
imp 23781 89
imp 23782 89
all 23783
imp 23784 89
all 23785
imp 4375 23786
all 23787
imp 261 212
imp 15552 89
all 23790
imp 23791 89
= 2317 0
= 2719 2417
imp 23794 89
all 23795
imp 23796 89
+ 2422 400
= 17 23798
imp 23799 89
all 23800
imp 23801 89
imp 23802 89
imp 23797 23803
imp 23804 89
imp 23805 89
imp 2457 23806
imp 23807 89
imp 23808 89
imp 2430 23809
imp 23810 89
imp 23811 89
all 23812
imp 23813 89
imp 23814 89
all 23815
imp 23816 89
imp 23817 3397
imp 23818 89
imp 23819 89
imp 23793 23820
imp 23821 89
imp 23822 89
all 23823
imp 23824 89
imp 23825 89
all 23826
imp 23827 89
imp 23828 89
all 23829
imp 23830 89
imp 23831 89
all 23832
imp 23833 89
imp 23792 23834
imp 23835 89
imp 23789 23836
imp 23837 89
imp 23838 89
all 23839
imp 23840 89
all 23841
ind 4375
imp 265 3728
= 3730 0
imp 23817 3774
imp 23846 89
imp 23847 89
imp 23845 23848
imp 23849 89
imp 23850 89
all 23851
imp 23852 89
imp 23853 89
all 23854
imp 23855 89
imp 23856 89
all 23857
imp 23858 89
imp 23859 89
all 23860
imp 23861 89
imp 1004 23862
imp 23863 89
imp 23844 23864
imp 23865 89
spec 23839 0 5750
imp 265 23866
spec 3797 0 5750
spec 23868 1 23869
mp 212 5750 7685
intro 23871
mp 7507 7664 23872
mp 265 23870 23873
mp 23866 23867 23874
intro 23875
mp 23841 5750 23876
intro 23877
imp 265 3815
imp 23817 4214
imp 23880 89
imp 23881 89
imp 23845 23882
imp 23883 89
imp 23884 89
all 23885
imp 23886 89
imp 23887 89
all 23888
imp 23889 89
imp 23890 89
all 23891
imp 23892 89
imp 23893 89
all 23894
imp 23895 89
imp 1004 23896
imp 23897 89
imp 23879 23898
imp 23899 89
spec 23839 51 5750
subst 776 1 0 5750 9621
spec 3896 0 5750
subst 23900 0 1 23902 23903
mp 23900 23901 23904
intro 23905
mp 23841 5750 23906
intro 23907
mp 213 23878 23908
intro 23909
dne 23910
gen 23911
mp 23842 23843 23912
spec 219 1 5750
mp 213 23914 5750
imp 5061 212
imp 4341 3227
imp 23917 89
imp 23918 89
imp 5067 23919
imp 23920 89
imp 23921 89
all 23922
imp 23923 89
imp 23924 89
all 23925
imp 23926 89
imp 23927 89
all 23928
imp 23929 89
imp 23930 89
all 23931
imp 23932 89
imp 5066 23933
imp 23934 89
imp 23916 23935
imp 23936 89
imp 23937 89
all 23938
imp 23939 89
imp 4404 89
all 23941
spec 23032 1 5750
imp 12798 212
imp 4083 3109
imp 23945 89
imp 23946 89
imp 12804 23947
imp 23948 89
imp 23949 89
all 23950
imp 23951 89
imp 23952 89
all 23953
imp 23954 89
imp 23955 89
all 23956
imp 23957 89
imp 23958 89
all 23959
imp 23960 89
imp 12803 23961
imp 23962 89
imp 23944 23963
imp 23964 89
imp 23965 89
all 23966
imp 23967 89
= 2719 319
imp 23969 89
all 23970
imp 23971 89
imp 23972 212
= 4246 726
imp 3944 4285
imp 23975 89
imp 23976 89
imp 23974 23977
imp 23978 89
imp 23979 89
all 23980
imp 23981 89
imp 23982 89
all 23983
imp 23984 89
imp 23985 89
all 23986
imp 23987 89
imp 23988 89
all 23989
imp 23990 89
imp 804 23991
imp 23992 89
imp 23973 23993
imp 23994 89
imp 23995 89
all 23996
imp 22200 89
all 23998
imp 23999 89
spec 24000 6 5750
imp 12845 212
imp 12875 4552
imp 24003 89
imp 24004 89
imp 12851 24005
imp 24006 89
imp 24007 89
all 24008
imp 24009 89
imp 24010 89
all 24011
imp 24012 89
imp 24013 89
all 24014
imp 24015 89
imp 24016 89
all 24017
imp 24018 89
imp 12850 24019
imp 24020 89
imp 24002 24021
imp 24022 89
imp 24023 89
all 24024
imp 24025 89
imp 12798 237
imp 3102 4090
imp 24028 89
imp 24029 89
imp 4083 24030
imp 24031 89
imp 24032 89
imp 12804 24033
imp 24034 89
imp 24035 89
all 24036
imp 24037 89
imp 24038 89
all 24039
imp 24040 89
imp 24041 89
all 24042
imp 24043 89
imp 24044 89
all 24045
imp 24046 89
imp 12803 24047
imp 24048 89
imp 24027 24049
imp 24050 89
spec 24024 8 5750
imp 7362 19779
= 8 2521
imp 24054 89
all 24055
imp 24056 89
= 3730 2857
imp 3765 19786
imp 24059 89
imp 24060 89
imp 12875 24061
imp 24062 89
imp 24063 89
imp 24058 24064
imp 24065 89
imp 24066 89
all 24067
imp 24068 89
imp 24069 89
all 24070
imp 24071 89
imp 24072 89
all 24073
imp 24074 89
imp 24075 89
all 24076
imp 24077 89
imp 24057 24078
imp 24079 89
imp 24053 24080
imp 24081 89
subst 7669 133 189 5750 7671
= 4494 597
imp 24084 89
all 24085
imp 24086 89
imp 24087 212
= 598 548
imp 24089 89
all 24090
imp 24091 89
= 3980 908
imp 4525 4019
imp 24094 89
imp 24095 89
imp 24093 24096
imp 24097 89
imp 24098 89
all 24099
imp 24100 89
imp 24101 89
all 24102
imp 24103 89
imp 24104 89
all 24105
imp 24106 89
imp 24107 89
all 24108
imp 24109 89
imp 24092 24110
imp 24111 89
imp 24088 24112
imp 24113 89
= 7354 597
imp 24115 89
all 24116
imp 24117 89
imp 24118 15552
= 598 2521
imp 24120 89
all 24121
imp 24122 89
= 3980 2857
imp 4016 15559
imp 24125 89
imp 24126 89
imp 12875 24127
imp 24128 89
imp 24129 89
imp 24124 24130
imp 24131 89
imp 24132 89
all 24133
imp 24134 89
imp 24135 89
all 24136
imp 24137 89
imp 24138 89
all 24139
imp 24140 89
imp 24141 89
all 24142
imp 24143 89
imp 24123 24144
imp 24145 89
imp 24119 24146
imp 24147 89
imp 24114 24148
imp 23169 24149
imp 23173 1051
imp 2748 11600
imp 24152 89
imp 24153 89
imp 23179 24154
imp 24155 89
imp 24156 89
all 24157
imp 24158 89
imp 24159 89
all 24160
imp 24161 89
imp 24162 89
all 24163
imp 24164 89
imp 24165 89
all 24166
imp 24167 89
imp 23178 24168
imp 24169 89
imp 24151 24170
imp 24171 89
= 2698 599
imp 24173 89
all 24174
imp 24175 89
imp 24176 212
= 2719 555
imp 24178 89
all 24179
imp 24180 89
= 10021 2357
imp 2748 10087
imp 24183 89
imp 24184 89
imp 24182 24185
imp 24186 89
imp 24187 89
all 24188
imp 24189 89
imp 24190 89
all 24191
imp 24192 89
imp 24193 89
all 24194
imp 24195 89
imp 24196 89
all 24197
imp 24198 89
imp 24181 24199
imp 24200 89
imp 24177 24201
imp 24202 89
= 12914 599
imp 24204 89
all 24205
imp 24206 89
imp 24207 237
= 2719 2697
imp 24209 89
all 24210
imp 24211 89
= 10021 3075
imp 10084 4090
imp 24214 89
imp 24215 89
imp 12948 24216
imp 24217 89
imp 24218 89
imp 24213 24219
imp 24220 89
imp 24221 89
all 24222
imp 24223 89
imp 24224 89
all 24225
imp 24226 89
imp 24227 89
all 24228
imp 24229 89
imp 24230 89
all 24231
imp 24232 89
imp 24212 24233
imp 24234 89
imp 24208 24235
imp 24236 89
imp 24203 24237
imp 24172 24238
all 24239
spec 15784 17 15785
spec 24240 5 24241
spec 24150 1 24242
mp 23147 24243 5750
mp 23995 24244 5750
subst 24082 189 133 24083 24245
mp 24051 24052 24246
intro 24247
mp 24026 5750 24248
intro 24249
gen 24250
mp 23997 24001 24251
intro 24252
dne 24253
mp 23968 5750 24254
intro 24255
gen 24256
mp 23942 23943 24257
intro 24258
dne 24259
mp 23940 5750 24260
intro 24261
gen 24262
mp 217 23915 24263
intro 24264
dne 24265
mp 23785 5750 24266
intro 24267
+ 2438 1
= 24269 5
imp 24270 89
all 24271
imp 24272 89
imp 24273 3815
= 8 189
imp 24275 89
all 24276
imp 24277 89
= 3730 599
imp 7255 2454
all 24280
all 24281
= 2719 7261
imp 24283 89
all 24284
imp 24285 89
+ 7266 400
= 17 24287
imp 24288 89
all 24289
imp 24290 89
imp 24291 89
imp 24286 24292
imp 24293 89
imp 24294 89
imp 24282 24295
imp 24296 89
imp 24297 89
imp 2430 24298
imp 24299 89
imp 24300 89
all 24301
imp 24302 89
imp 24303 89
all 24304
imp 24305 89
imp 24306 4214
imp 24307 89
imp 24308 89
imp 24279 24309
imp 24310 89
imp 24311 89
all 24312
imp 24313 89
imp 24314 89
all 24315
imp 24316 89
imp 24317 89
all 24318
imp 24319 89
imp 24320 89
all 24321
imp 24322 89
imp 24278 24323
imp 24324 89
imp 24274 24325
imp 24326 89
spec 23783 51 5750
= 1645 5
imp 24329 89
all 24330
imp 24331 89
imp 24332 3815
= 8 319
imp 24334 89
all 24335
imp 24336 89
= 3730 2521
imp 23761 4214
imp 24339 89
imp 24340 89
imp 24338 24341
imp 24342 89
imp 24343 89
all 24344
imp 24345 89
imp 24346 89
all 24347
imp 24348 89
imp 24349 89
all 24350
imp 24351 89
imp 24352 89
all 24353
imp 24354 89
imp 24337 24355
imp 24356 89
imp 24333 24357
imp 24358 89
spec 3896 6 5750
subst 24359 0 1 23902 24360
mp 24327 24328 24361
intro 24362
mp 23785 5750 24363
intro 24364
mp 213 24268 24365
intro 24366
dne 24367
gen 24368
intro 24369
gen 24370
mp 23788 23913 24371
mp 4376 23727 24372
intro 24373
= 133 17
imp 24375 89
= 17 133
imp 24377 89
imp 15029 89
imp 24379 7237
imp 671 24380
spec 231 17 5750
spec 24381 133 24382
mp 4132 24383 20080
subst 1032 17 133 5750 8852
mp 24375 5750 24385
intro 24386
mp 24378 24384 24387
+ 597 5
= 24389 400
imp 24390 19864
+ 599 17
= 24392 548
imp 24393 15665
all 24394
= 7474 555
= 13480 2697
imp 24397 89
all 24398
imp 24399 89
imp 24400 237
= 2698 2892
imp 24402 89
all 24403
imp 24404 89
= 10355 3917
imp 10429 4090
imp 24407 89
imp 24408 89
imp 13514 24409
imp 24410 89
imp 24411 89
imp 24406 24412
imp 24413 89
imp 24414 89
all 24415
imp 24416 89
imp 24417 89
all 24418
imp 24419 89
imp 24420 89
all 24421
imp 24422 89
imp 24423 89
all 24424
imp 24425 89
imp 24405 24426
imp 24427 89
imp 24401 24428
imp 24429 89
imp 18743 24430
imp 18364 24431
imp 24396 24432
all 24433
all 24434
= 3898 726
imp 16514 1051
imp 16085 3953
imp 24438 89
imp 24439 89
imp 16520 24440
imp 24441 89
imp 24442 89
all 24443
imp 24444 89
imp 24445 89
all 24446
imp 24447 89
imp 24448 89
all 24449
imp 24450 89
imp 24451 89
all 24452
imp 24453 89
imp 16519 24454
imp 24455 89
imp 24437 24456
imp 24457 89
= 10664 597
imp 24459 89
all 24460
imp 24461 89
imp 24462 212
= 3980 2292
imp 16085 4019
imp 24465 89
imp 24466 89
imp 24464 24467
imp 24468 89
imp 24469 89
all 24470
imp 24471 89
imp 24472 89
all 24473
imp 24474 89
imp 24475 89
all 24476
imp 24477 89
imp 24478 89
all 24479
imp 24480 89
imp 7297 24481
imp 24482 89
imp 24463 24483
imp 24484 89
imp 13862 237
imp 13608 4093
imp 24487 89
imp 24488 89
imp 13868 24489
imp 24490 89
imp 24491 89
all 24492
imp 24493 89
imp 24494 89
all 24495
imp 24496 89
imp 24497 89
all 24498
imp 24499 89
imp 24500 89
all 24501
imp 24502 89
imp 13867 24503
imp 24504 89
imp 24486 24505
imp 24506 89
imp 24485 24507
imp 24458 24508
imp 24436 24509
all 24510
all 24511
all 24512
spec 4121 148 5750
spec 24513 133 24514
spec 24435 1 24515
spec 24395 17 24516
spec 24391 5 24517
mp 4242 24518 5750
mp 4710 24519 5750
mp 4735 24520 5750
mp 19810 5750 24521
intro 24522
gen 24523
mp 4244 24388 24524
intro 24525
dne 24526
mp 4365 5750 24527
intro 24528
= 1 18
= 13 51
= 701 133
imp 24532 89
all 24533
imp 24534 89
imp 24535 3815
= 3161 548
imp 3224 3872
imp 24538 89
imp 24539 89
imp 2884 24540
imp 24541 89
imp 24542 89
imp 24537 24543
imp 24544 89
imp 24545 89
all 24546
imp 24547 89
imp 24548 89
all 24549
imp 24550 89
imp 24551 89
all 24552
imp 24553 89
imp 24554 89
all 24555
imp 24556 89
imp 8587 24557
imp 24558 89
imp 24536 24559
imp 24560 89
imp 24535 1051
imp 2884 4160
imp 24563 89
imp 24564 89
imp 24537 24565
imp 24566 89
imp 24567 89
all 24568
imp 24569 89
imp 24570 89
all 24571
imp 24572 89
imp 24573 89
all 24574
imp 24575 89
imp 24576 89
all 24577
imp 24578 89
imp 8587 24579
imp 24580 89
imp 24562 24581
imp 24582 89
= 598 148
imp 24584 89
all 24585
imp 24586 89
imp 24587 1031
= 3042 555
imp 4157 4689
imp 24590 89
imp 24591 89
imp 24589 24592
imp 24593 89
imp 24594 89
all 24595
imp 24596 89
imp 24597 89
all 24598
imp 24599 89
imp 24600 89
all 24601
imp 24602 89
imp 24603 89
all 24604
imp 24605 89
imp 11306 24606
imp 24607 89
imp 24588 24608
imp 24609 89
imp 24587 212
imp 4157 3109
imp 24612 89
imp 24613 89
imp 24589 24614
imp 24615 89
imp 24616 89
all 24617
imp 24618 89
imp 24619 89
all 24620
imp 24621 89
imp 24622 89
all 24623
imp 24624 89
imp 24625 89
all 24626
imp 24627 89
imp 11306 24628
imp 24629 89
imp 24611 24630
imp 24631 89
imp 24632 1259
imp 24610 24633
= 2719 400
imp 24635 89
all 24636
imp 24637 89
imp 24638 1051
= 4500 726
imp 3944 11600
imp 24641 89
imp 24642 89
imp 24640 24643
imp 24644 89
imp 24645 89
all 24646
imp 24647 89
imp 24648 89
all 24649
imp 24650 89
imp 24651 89
all 24652
imp 24653 89
imp 24654 89
all 24655
imp 24656 89
imp 11310 24657
imp 24658 89
imp 24639 24659
imp 24660 89
imp 24638 212
imp 3944 4552
imp 24663 89
imp 24664 89
imp 24640 24665
imp 24666 89
imp 24667 89
all 24668
imp 24669 89
imp 24670 89
all 24671
imp 24672 89
imp 24673 89
all 24674
imp 24675 89
imp 24676 89
all 24677
imp 24678 89
imp 11310 24679
imp 24680 89
imp 24662 24681
imp 24682 89
imp 24683 125
imp 24661 24684
all 24685
imp 7217 1051
= 134 548
imp 24688 89
all 24689
imp 24690 89
= 3161 908
imp 4525 4160
imp 24693 89
imp 24694 89
imp 24692 24695
imp 24696 89
imp 24697 89
all 24698
imp 24699 89
imp 24700 89
all 24701
imp 24702 89
imp 24703 89
all 24704
imp 24705 89
imp 24706 89
all 24707
imp 24708 89
imp 24691 24709
imp 24710 89
imp 24687 24711
imp 24712 89
imp 7217 212
imp 4525 3227
imp 24715 89
imp 24716 89
imp 24692 24717
imp 24718 89
imp 24719 89
all 24720
imp 24721 89
imp 24722 89
all 24723
imp 24724 89
imp 24725 89
all 24726
imp 24727 89
imp 24728 89
all 24729
imp 24730 89
imp 24691 24731
imp 24732 89
imp 24714 24733
imp 24734 89
imp 24735 125
imp 24713 24736
all 24737
all 24738
spec 4208 17 5750
spec 24739 17 24740
spec 24686 5 24741
spec 24634 51 24742
subst 13014 133 17 5750 5750
mp 24583 24743 24744
spec 4235 17 5750
mp 24561 24745 24746
subst 986 5 51 24747 8857
= 252 51
imp 4040 212
imp 3978 24750
spec 22203 189 22204
spec 24751 1 24752
= 7 597
imp 24754 89
all 24755
imp 24756 89
subst 7669 133 17 5750 7671
spec 107 189 5750
subst 24757 17 133 24758 24759
mp 4240 24753 24760
mp 4306 24761 5750
subst 776 1 0 24762 9621
subst 24749 0 1 24763 6203
subst 24531 51 5 24748 24764
subst 24530 8 51 24765 14510
imp 24757 3815
= 3980 148
imp 4016 3872
imp 24769 89
imp 24770 89
imp 3842 24771
imp 24772 89
imp 24773 89
imp 24768 24774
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
imp 24785 89
all 24786
imp 24787 89
imp 7237 24788
imp 24789 89
imp 24767 24790
imp 24791 89
= 319 214
refl 189
law 24794
subst 24793 17 133 24758 24795
spec 4235 189 5750
subst 24792 189 319 24796 24797
subst 22233 51 8 24766 24798
mp 4365 5750 24799
intro 24800
mp 24376 24529 24801
intro 24802
dne 24803
mp 4365 5750 24804
intro 24805
= 13 0
= 2 0
= 134 319
imp 24809 89
all 24810
imp 24811 89
imp 671 7579
imp 3903 24813
spec 7592 17 7593
spec 24814 189 24815
mp 1679 24816 5750
spec 123 17 5750
mp 24812 24817 24818
mp 4240 24753 24819
mp 4306 24820 5750
subst 776 1 0 24821 9621
add0 0
law 24823
subst 24808 0 1 24822 24824
subst 24807 0 5 22209 24825
subst 24530 8 0 24826 14510
imp 7331 3728
= 8 599
imp 24829 89
all 24830
imp 24831 89
= 3730 2892
imp 4083 3774
imp 24834 89
imp 24835 89
imp 24833 24836
imp 24837 89
imp 24838 89
all 24839
imp 24840 89
imp 24841 89
all 24842
imp 24843 89
imp 24844 89
all 24845
imp 24846 89
imp 24847 89
all 24848
imp 24849 89
imp 24832 24850
imp 24851 89
imp 24828 24852
imp 24853 89
imp 7331 24854
spec 3797 319 5750
spec 24855 189 24856
mp 4311 24857 22276
subst 22233 0 8 24827 24858
mp 4365 5750 24859
intro 24860
mp 20075 24806 24861
intro 24862
dne 24863
intro 24864
intro 24865
gen 24866
gen 24867
gen 24868
gen 24869
mp 4371 24374 24870
intro 24871
= 190 17
imp 24873 89
all 24874
imp 24875 89
imp 24876 3815
= 2317 400
imp 2919 3872
imp 24879 89
imp 24880 89
imp 3067 24881
imp 24882 89
imp 24883 89
imp 24878 24884
imp 24885 89
imp 24886 89
all 24887
imp 24888 89
imp 24889 89
all 24890
imp 24891 89
imp 24892 89
all 24893
imp 24894 89
imp 24895 89
all 24896
imp 24897 89
imp 8577 24898
imp 24899 89
imp 24877 24900
imp 24901 89
* 52 51
= 24903 1
= 22356 5
= 8159 17
= 3867 5
imp 24907 24561
imp 2590 24908
imp 2691 24909
imp 2691 24910
imp 24906 24911
= 6237 133
imp 24587 3815
imp 3102 3872
imp 24915 89
imp 24916 89
imp 4157 24917
imp 24918 89
imp 24919 89
imp 24589 24920
imp 24921 89
imp 24922 89
all 24923
imp 24924 89
imp 24925 89
all 24926
imp 24927 89
imp 24928 89
all 24929
imp 24930 89
imp 24931 89
all 24932
imp 24933 89
imp 11306 24934
imp 24935 89
imp 24914 24936
imp 24937 89
imp 3868 24938
imp 2590 24939
imp 3002 24940
imp 23073 24941
imp 24913 24942
all 24943
= 6239 148
imp 24638 3815
imp 4549 3872
imp 24947 89
imp 24948 89
imp 3944 24949
imp 24950 89
imp 24951 89
imp 24640 24952
imp 24953 89
imp 24954 89
all 24955
imp 24956 89
imp 24957 89
all 24958
imp 24959 89
imp 24960 89
all 24961
imp 24962 89
imp 24963 89
all 24964
imp 24965 89
imp 11310 24966
imp 24967 89
imp 24946 24968
imp 24969 89
imp 3868 24970
imp 2590 24971
imp 3765 24972
imp 3842 24973
imp 24945 24974
all 24975
all 24976
= 4494 548
imp 24978 89
all 24979
imp 24980 89
imp 24981 3815
= 2709 908
imp 2784 3872
imp 24984 89
imp 24985 89
imp 4525 24986
imp 24987 89
imp 24988 89
imp 24983 24989
imp 24990 89
imp 24991 89
all 24992
imp 24993 89
imp 24994 89
all 24995
imp 24996 89
imp 24997 89
all 24998
imp 24999 89
imp 25000 89
all 25001
imp 25002 89
imp 11320 25003
imp 25004 89
imp 24982 25005
imp 25006 89
imp 3868 25007
imp 2818 25008
imp 2919 25009
imp 3067 25010
imp 24878 25011
all 25012
all 25013
all 25014
= 2698 555
imp 25016 89
all 25017
imp 25018 89
imp 25019 1944
= 6547 555
imp 25021 89
all 25022
imp 25023 89
= 11057 2357
imp 2748 23501
imp 25026 89
imp 25027 89
imp 25025 25028
imp 25029 89
imp 25030 89
all 25031
imp 25032 89
imp 25033 89
all 25034
imp 25035 89
imp 25036 89
all 25037
imp 25038 89
imp 25039 89
all 25040
imp 25041 89
imp 25024 25042
imp 25043 89
imp 25020 25044
imp 25045 89
imp 2921 25046
imp 2818 25047
imp 3224 25048
imp 2884 25049
imp 24537 25050
all 25051
all 25052
all 25053
all 25054
imp 2921 23229
imp 2818 25056
imp 2919 25057
imp 4157 25058
imp 4383 25059
all 25060
all 25061
all 25062
all 25063
all 25064
spec 3809 5 5750
spec 25065 5 25066
spec 25055 51 25067
spec 25015 0 25068
spec 24977 1 25069
spec 24944 1 25070
spec 24912 51 25071
add0 5
law 25073
mp 24905 25072 25074
mp 2520 25075 5750
mp 2520 25076 5750
mp 2469 25077 5750
* 4973 51
= 25079 1
= 25079 52
refl 24903
law 25082
subst 25081 52 1 8535 25083
subst 25080 52 1 8535 25084
mp 24904 25078 25085
mp 24902 5750 25086
intro 25087
gen 25088
mp 2564 22993 25089
intro 25090
dne 25091
gen 25092
mp 4236 24872 25093
intro 25094
= 148 133
= 400 148
= 548 400
* 548 214
* 400 214
= 25099 25100
* 555 214
= 25102 25099
= 555 548
imp 25103 25104
* 726 214
= 25106 242
= 726 5
imp 25107 25108
all 25109
spec 250 548 5750
spec 25110 400 25111
spec 25105 1 25112
= 17773 1978
* 555 384
= 25115 1
* 400 69
* 69 400
* 384 548
= 25119 1
* 548 384
= 1 25121
= 25121 1
= 25121 1978
refl 25117
law 25125
subst 25124 69 16587 18638 25126
subst 25123 20193 20179 20356 25127
subst 25122 25117 20179 25128 25126
= 25119 19125
refl 25118
law 25131
subst 25130 69 16587 18638 25132
subst 25120 20443 20179 20487 25133
subst 25120 20179 25117 25129 25134
= 1 25119
* 274 548
= 25137 148
imp 20092 25138
imp 21318 25139
imp 21485 25140
imp 21461 25141
imp 23587 25142
= 14977 400
imp 20836 25144
imp 2784 25145
imp 21543 25146
imp 21519 25147
imp 23620 25148
all 25149
imp 17312 20848
imp 17344 20885
imp 25152 89
imp 25153 89
imp 17226 25154
imp 25155 89
imp 25156 89
imp 17320 25157
imp 25158 89
imp 25159 89
all 25160
imp 25161 89
imp 25162 89
all 25163
imp 25164 89
imp 25165 89
all 25166
imp 25167 89
imp 25168 89
all 25169
imp 25170 89
imp 17318 25171
imp 25172 89
imp 25151 25173
imp 25174 89
imp 11121 20912
imp 15710 25176
imp 21577 25177
imp 25175 25178
all 25179
all 25180
imp 18421 20924
imp 18453 20996
imp 25183 89
imp 25184 89
imp 17429 25185
imp 25186 89
imp 25187 89
imp 18429 25188
imp 25189 89
imp 25190 89
all 25191
imp 25192 89
imp 25193 89
all 25194
imp 25195 89
imp 25196 89
all 25197
imp 25198 89
imp 25199 89
all 25200
imp 25201 89
imp 18427 25202
imp 25203 89
imp 25182 25204
imp 25205 89
imp 16109 21021
imp 16085 25207
imp 16051 25208
imp 25206 25209
all 25210
all 25211
all 25212
spec 21692 400 21769
spec 25213 148 25214
spec 25181 133 25215
spec 25150 17 25216
spec 25143 5 25217
mp 23555 25218 5750
mp 21410 25219 5750
mp 21318 25220 5750
mp 4157 25221 5750
mp 3765 25222 5750
subst 25136 25118 133 25223 25132
subst 7675 25118 25117 25135 25224
subst 21902 133 25117 25225 21779
= 1 20167
subst 25227 20164 21784 21909 21907
= 25115 17773
* 548 69
refl 25230
law 25231
subst 25229 69 16587 18638 25232
subst 25116 21946 21784 22078 25233
subst 25116 21784 20164 25228 25234
subst 25116 20164 25117 25226 25235
subst 25114 69 214 5750 25236
mp 25101 25113 25237
mp 25098 5750 25238
intro 25239
gen 25240
mp 20107 20136 25241
intro 25242
dne 25243
mp 25097 5750 25244
intro 25245
gen 25246
mp 20100 20101 25247
intro 25248
dne 25249
mp 25096 5750 25250
intro 25251
gen 25252
mp 20094 20095 25253
intro 25254
dne 25255
mp 24375 5750 25256
intro 25257
gen 25258
mp 20094 20095 25259
intro 25260
dne 25261
mp 37 5750 25262
intro 25263
gen 25264
mp 4131 20080 25265
intro 25266
dne 25267
mp 125 5750 25268
intro 25269
spec 22173 1 22205
mp 1679 25271 5750
mp 4203 25272 5750
subst 776 1 0 25273 9621
subst 1259 0 1 25274 22208
mp 125 5750 25275
intro 25276
mp 20075 25270 25277
intro 25278
dne 25279
intro 25280
intro 25281
gen 25282
gen 25283
gen 25284
gen 25285
mp 4209 25095 25286
intro 25287
mp 3394 5750 5750
intro 25289
intro 25290
mp 3417 5750 25291
intro 25292
dne 25293
mp 3393 25294 5750
intro 25295
intro 25296
gen 25297
gen 25298
gen 25299
mp 4127 25288 25300
intro 25301
imp 15354 19779
imp 10084 19786
imp 25304 89
imp 25305 89
imp 12875 25306
imp 25307 89
imp 25308 89
imp 15360 25309
imp 25310 89
imp 25311 89
all 25312
imp 25313 89
imp 25314 89
all 25315
imp 25316 89
imp 25317 89
all 25318
imp 25319 89
imp 25320 89
all 25321
imp 25322 89
imp 15359 25323
imp 25324 89
imp 25303 25325
imp 25326 89
= 1870 0
imp 15412 25328
* 59 3274
= 25330 17
imp 25331 89
imp 2818 25332
imp 25333 89
imp 25334 89
imp 10272 25335
imp 25336 89
imp 25337 89
imp 12948 25338
imp 25339 89
imp 25340 89
imp 15418 25341
imp 25342 89
imp 25343 89
all 25344
imp 25345 89
imp 25346 89
all 25347
imp 25348 89
imp 25349 89
all 25350
imp 25351 89
imp 25352 89
all 25353
imp 25354 89
imp 15417 25355
imp 25356 89
imp 25329 25357
imp 25358 89
imp 24400 23845
* 59 5474
= 25361 17
imp 25362 89
imp 2818 25363
imp 25364 89
imp 25365 89
imp 10429 25366
imp 25367 89
imp 25368 89
imp 13514 25369
imp 25370 89
imp 25371 89
imp 24406 25372
imp 25373 89
imp 25374 89
all 25375
imp 25376 89
imp 25377 89
all 25378
imp 25379 89
imp 25380 89
all 25381
imp 25382 89
imp 25383 89
all 25384
imp 25385 89
imp 24405 25386
imp 25387 89
imp 25360 25388
imp 25389 89
* 599 1
* 2792 25391
* 25392 3730
= 25393 20173
s 20170
+ 25395 1
= 25396 7261
imp 25397 89
all 25398
imp 25399 89
+ 7266 20170
= 17 25401
imp 25402 89
all 25403
imp 25404 89
imp 25405 89
imp 25400 25406
imp 25407 89
imp 25408 89
imp 24282 25409
imp 25410 89
imp 25411 89
imp 2430 25412
imp 25413 89
imp 25414 89
all 25415
imp 25416 89
imp 25417 89
all 25418
imp 25419 89
s 20171
+ 25421 1
= 25422 4257
imp 25423 89
all 25424
imp 25425 89
+ 4262 20171
= 17 25427
imp 25428 89
all 25429
imp 25430 89
imp 25431 89
imp 25426 25432
imp 25433 89
imp 25434 89
imp 4254 25435
imp 25436 89
imp 25437 89
imp 2430 25438
imp 25439 89
imp 25440 89
all 25441
imp 25442 89
imp 25443 89
all 25444
imp 25445 89
+ 2521 599
= 25447 2697
+ 2697 2521
= 25449 2892
imp 4254 17847
imp 25451 89
imp 25452 89
imp 2430 25453
imp 25454 89
imp 25455 89
all 25456
imp 25457 89
imp 25458 89
all 25459
imp 25460 89
* 20173 1
* 25462 4084
= 25463 20170
= 4084 0
imp 20661 25465
* 59 3172
= 25467 17
imp 25468 89
imp 2818 25469
imp 25470 89
imp 25471 89
imp 10587 25472
imp 25473 89
imp 25474 89
imp 13608 25475
imp 25476 89
imp 25477 89
imp 20667 25478
imp 25479 89
imp 25480 89
all 25481
imp 25482 89
imp 25483 89
all 25484
imp 25485 89
imp 25486 89
all 25487
imp 25488 89
imp 25489 89
all 25490
imp 25491 89
imp 20666 25492
imp 25493 89
imp 25466 25494
imp 25495 89
imp 25464 25496
imp 25461 25497
imp 20628 25498
imp 20655 25499
imp 25450 25500
+ 2892 2697
= 25502 2857
imp 3988 17889
imp 25504 89
imp 25505 89
imp 2430 25506
imp 25507 89
imp 25508 89
all 25509
imp 25510 89
imp 25511 89
all 25512
imp 25513 89
= 19781 20171
= 3162 0
imp 20695 25516
+ 2357 908
* 59 25518
= 25519 17
imp 25520 89
imp 2818 25521
imp 25522 89
imp 25523 89
imp 10744 25524
imp 25525 89
imp 25526 89
imp 14017 25527
imp 25528 89
imp 25529 89
imp 20701 25530
imp 25531 89
imp 25532 89
all 25533
imp 25534 89
imp 25535 89
all 25536
imp 25537 89
imp 25538 89
all 25539
imp 25540 89
imp 25541 89
all 25542
imp 25543 89
imp 20700 25544
imp 25545 89
imp 25517 25546
imp 25547 89
imp 25515 25548
imp 25514 25549
imp 10084 25550
imp 20754 25551
imp 25503 25552
all 25553
+ 2857 2892
= 25555 3075
= 701 4058
imp 25557 89
all 25558
imp 25559 89
+ 4063 133
= 17 25561
imp 25562 89
all 25563
imp 25564 89
imp 25565 89
imp 25560 25566
imp 25567 89
imp 25568 89
imp 4055 25569
imp 25570 89
imp 25571 89
imp 2430 25572
imp 25573 89
imp 25574 89
all 25575
imp 25576 89
imp 25577 89
all 25578
imp 25579 89
= 3274 0
imp 20766 25581
* 59 3164
= 25583 17
imp 25584 89
imp 2818 25585
imp 25586 89
imp 25587 89
imp 18941 25588
imp 25589 89
imp 25590 89
imp 14192 25591
imp 25592 89
imp 25593 89
imp 20772 25594
imp 25595 89
imp 25596 89
all 25597
imp 25598 89
imp 25599 89
all 25600
imp 25601 89
imp 25602 89
all 25603
imp 25604 89
imp 25605 89
all 25606
imp 25607 89
imp 20771 25608
imp 25609 89
imp 25582 25610
imp 25611 89
imp 25331 25612
imp 25580 25613
imp 10272 25614
imp 12948 25615
imp 25556 25616
all 25617
all 25618
= 5474 0
imp 20847 25620
* 59 3317
= 25622 17
imp 25623 89
imp 2818 25624
imp 25625 89
imp 25626 89
imp 20879 25627
imp 25628 89
imp 25629 89
imp 14364 25630
imp 25631 89
imp 25632 89
imp 20855 25633
imp 25634 89
imp 25635 89
all 25636
imp 25637 89
imp 25638 89
all 25639
imp 25640 89
imp 25641 89
all 25642
imp 25643 89
imp 25644 89
all 25645
imp 25646 89
imp 20853 25647
imp 25648 89
imp 25621 25649
imp 25650 89
imp 25362 25651
imp 2818 25652
imp 10429 25653
imp 13514 25654
imp 24406 25655
all 25656
all 25657
all 25658
imp 20923 1944
imp 20990 2824
imp 25661 89
imp 25662 89
imp 20966 25663
imp 25664 89
imp 25665 89
imp 20931 25666
imp 25667 89
imp 25668 89
all 25669
imp 25670 89
imp 25671 89
all 25672
imp 25673 89
imp 25674 89
all 25675
imp 25676 89
imp 25677 89
all 25678
imp 25679 89
imp 20929 25680
imp 25681 89
imp 25660 25682
imp 25683 89
imp 2921 25684
imp 2818 25685
imp 10587 25686
imp 13608 25687
imp 20667 25688
all 25689
all 25690
all 25691
all 25692
= 2317 2721
= 21029 548
imp 25695 89
all 25696
imp 25697 89
imp 25698 1944
= 2704 10200
imp 25700 89
all 25701
imp 25702 89
= 2709 10672
imp 21075 2827
imp 25705 89
imp 25706 89
imp 25704 25707
imp 25708 89
imp 25709 89
all 25710
imp 25711 89
imp 25712 89
all 25713
imp 25714 89
imp 25715 89
all 25716
imp 25717 89
imp 25718 89
all 25719
imp 25720 89
imp 25703 25721
imp 25722 89
imp 25699 25723
imp 25724 89
imp 2921 25725
imp 2818 25726
imp 2919 25727
imp 14017 25728
imp 25694 25729
all 25730
all 25731
all 25732
all 25733
all 25734
spec 3809 2697 5750
spec 25735 2521 25736
spec 25693 3730 25737
spec 25659 599 25738
spec 25619 20173 25739
spec 25554 2792 25740
spec 25501 25391 25741
= 25449 1
+ 2521 400
s 25744
+ 2697 548
s 25746
= 25747 214
refl 25745
law 25749
subst 25748 25744 555 5750 25750
+ 51 23205
+ 51 25752
= 1 25747
= 25747 1
+ 25752 51
+ 51 23235
+ 25757 51
= 25758 1
+ 23205 51
+ 51 25760
+ 23235 51
+ 51 25762
= 25763 252
= 25762 1
+ 400 19088
+ 548 252
+ 51 2704
= 25767 25768
+ 555 8
+ 5 6547
= 25770 25771
all 25772
spec 34 400 5750
spec 25773 51 25774
spec 25769 548 25775
+ 400 4792
+ 548 5137
= 25778 2704
refl 25777
law 25780
subst 25779 4792 19088 19094 25781
+ 23235 1
+ 548 6547
= 25783 25784
+ 17059 1
= 25786 25770
all 25787
spec 23 400 5750
spec 25788 548 25789
spec 25785 51 25790
subst 25765 25777 25766 25782 25791
subst 25765 25766 25752 25776 25792
refl 25761
law 25794
subst 25764 25760 25752 25793 25795
+ 25757 1
+ 51 25783
= 25797 25798
spec 6229 23205 6230
spec 25799 51 25800
subst 25759 25761 25753 25796 25801
s 25752
= 1 25758
+ 25752 0
s 25805
+ 25757 0
s 25807
= 25808 214
add0 25752
law 25810
refl 25806
law 25812
subst 25809 25805 25752 25811 25813
addS 25752 0
law 25815
subst 25759 25806 25803 25814 25816
refl 25756
law 25818
subst 25804 25756 25803 25817 25819
= 25746 1
+ 19088 400
+ 19183 548
= 25823 1
+ 51 3162
+ 51 3274
= 25826 252
spec 19092 400 19093
refl 25825
law 25829
subst 25827 3162 23205 25828 25830
+ 19183 1
+ 51 6547
= 25832 25833
spec 6229 548 6230
spec 25834 400 25835
subst 25824 25825 25752 25831 25836
= 25746 17573
refl 25744
law 25839
subst 25838 2521 19088 19110 25840
subst 25821 25822 25752 25837 25841
subst 25748 25744 25752 25842 25750
subst 25755 25803 25756 25820 25843
subst 25755 25756 25753 25802 25844
subst 25754 25745 25753 25845 25750
+ 19088 10829
+ 19183 19088
= 25848 1
+ 548 10829
+ 51 25850
+ 555 19088
+ 51 25852
= 25853 252
= 25852 1
+ 555 252
= 25856 25833
+ 726 8
+ 5 7571
= 25858 25859
all 25860
spec 34 548 5750
spec 25861 51 25862
spec 25857 400 25863
subst 25855 25825 25752 25831 25864
refl 25851
law 25866
subst 25854 25850 25752 25865 25867
spec 25834 10829 25835
subst 25849 25851 25753 25868 25869
+ 19088 599
+ 19183 2521
= 25872 25832
refl 25871
law 25874
subst 25873 599 10829 17593 25875
+ 1 2521
= 25449 25877
refl 25447
law 25879
subst 25878 2521 19088 19110 25880
subst 25743 25871 25847 25876 25881
subst 25743 25847 25753 25870 25882
subst 25743 25753 25745 25846 25883
subst 25743 25745 2697 25751 25884
mp 25448 25742 25885
mp 20628 25886 21403
spec 19541 5 19542
mp 3224 25888 5750
mp 25446 25887 25889
* 2857 133
s 25891
+ 25892 1
= 25893 4257
imp 25894 89
all 25895
imp 25896 89
+ 4262 25891
= 17 25898
imp 25899 89
all 25900
imp 25901 89
imp 25902 89
imp 25897 25903
imp 25904 89
imp 25905 89
imp 4254 25906
imp 25907 89
imp 25908 89
imp 2430 25909
imp 25910 89
imp 25911 89
all 25912
imp 25913 89
imp 25914 89
all 25915
imp 25916 89
imp 20836 25917
spec 2561 400 5750
spec 25918 1 25919
mp 20092 25920 5750
mp 25420 25890 25921
* 20173 2792
* 25923 4084
= 25924 1
* 5 25391
* 25926 148
* 2521 25927
* 2792 1
* 25929 133
* 599 25930
+ 25928 25931
* 17 2792
* 25933 400
* 2697 25934
* 20174 148
* 2521 25936
+ 25935 25937
= 25938 1
* 599 17
+ 18328 25940
* 2521 133
+ 18330 25942
= 25943 19603
= 1 726
= 1 25746
subst 25946 25744 555 5750 25840
refl 555
law 25948
subst 25945 555 25744 25947 25949
= 25943 1
+ 1374 17771
+ 17 25952
+ 17 25953
* 25745 17
* 25747 133
= 1 25956
= 25956 1
* 25753 17
+ 51 25757
* 25960 133
= 25961 1
* 25752 17
+ 5611 25963
* 25757 133
+ 786 25965
= 25966 1
+ 17 25963
+ 133 25965
= 25969 134
= 25965 1
* 23205 17
+ 5611 25972
* 23235 133
+ 786 25974
= 25975 1
+ 17 25972
+ 133 25974
= 25978 134
= 25974 1
+ 7203 7218
+ 6333 17601
= 25982 1
+ 1374 7218
+ 20201 17601
+ 20201 1
= 25985 25986
refl 25984
law 25988
subst 25987 7218 17771 17777 25989
= 25982 19271
refl 25981
law 25992
subst 25991 7203 1374 20231 25993
subst 25983 25984 25952 25990 25994
* 23235 1
+ 1978 17773
= 25996 25997
spec 20367 548 20368
spec 25998 17 25999
subst 25980 25981 25952 25995 26000
refl 25977
law 26002
subst 25979 25972 25952 26001 26003
+ 1 25974
= 25975 26005
refl 25973
law 26007
subst 26006 5611 17 8062 26008
subst 25976 25977 25953 26004 26009
* 25757 1
+ 55 25996
= 26011 26012
spec 6190 23205 6191
spec 26013 17 26014
subst 25971 25973 25953 26010 26015
refl 25968
law 26017
subst 25970 25963 25953 26016 26018
+ 1 25965
= 25966 26020
refl 25964
law 26022
subst 26021 5611 17 8062 26023
subst 25967 25968 25954 26019 26024
* 25960 1
+ 55 26011
= 26026 26027
spec 6190 25752 6191
spec 26028 17 26029
subst 25962 25964 25954 26025 26030
= 25956 3632
refl 25955
law 26033
subst 26032 25745 25753 25845 26034
subst 25958 25959 25954 26031 26035
subst 25957 25955 25954 26036 26034
+ 17 1374
+ 19208 26038
+ 133 20201
+ 19210 26040
= 26041 1
+ 17771 26038
+ 17 26043
+ 17859 26040
+ 133 26045
= 26046 134
= 26045 1
+ 17771 1374
+ 17 26049
+ 17859 20201
+ 133 26051
= 26052 134
+ 17859 1
+ 1 17859
= 26054 26055
spec 15 17771 5750
spec 26056 1374 26057
refl 26050
law 26059
subst 26053 26049 25952 26058 26060
+ 17859 134
+ 133 26054
= 26062 26063
* 148 726
+ 26065 8
+ 26065 1
+ 5 26067
= 26066 26068
all 26069
spec 34 17771 5750
spec 26070 17 26071
spec 26064 1374 26072
subst 26048 26050 25953 26061 26073
refl 26044
law 26075
subst 26047 26043 25953 26074 26076
+ 19210 1
= 26078 26063
spec 8019 17771 8020
spec 26079 26038 26080
subst 26042 26044 25954 26077 26081
+ 19208 25940
+ 19210 25942
= 26084 26078
= 25942 1
* 10829 17
* 19088 133
= 26088 1
+ 5611 7203
+ 786 6333
= 26091 1
+ 17 7203
+ 133 6333
= 26094 134
refl 26093
law 26096
subst 26095 7203 1374 20231 26097
+ 1 6333
= 26091 26099
refl 26090
law 26101
subst 26100 5611 17 8062 26102
subst 26092 26093 26038 26098 26103
* 19088 1
+ 55 1978
= 26105 26106
spec 6190 400 6191
spec 26107 17 26108
subst 26089 26090 26038 26104 26109
= 25942 3632
refl 25940
law 26112
subst 26111 599 10829 17593 26113
subst 26086 26087 26038 26110 26114
refl 26083
law 26116
subst 26085 25940 26038 26115 26117
+ 1 25942
= 25943 26119
refl 25941
law 26121
subst 26120 18328 19208 19287 26122
subst 25951 26083 26039 26118 26123
subst 25951 26039 25954 26082 26124
subst 25951 25954 25955 26037 26125
subst 25944 25744 555 25950 26126
* 2697 1
+ 26128 25937
= 26129 25943
= 1 25934
+ 548 599
= 26132 555
+ 555 2521
= 26134 726
* 70 400
= 26136 133
imp 25461 26137
imp 4157 26138
imp 21318 26139
imp 26135 26140
imp 23555 26141
+ 726 2697
= 26143 908
= 4681 148
imp 25514 26145
imp 4549 26146
imp 21485 26147
imp 26144 26148
imp 23587 26149
all 26150
+ 908 2892
= 26152 2357
imp 25580 14978
imp 2784 26154
imp 2748 26155
imp 26153 26156
imp 23620 26157
all 26158
all 26159
imp 2818 2820
imp 11121 26161
imp 15710 26162
imp 16006 26163
imp 25175 26164
all 26165
all 26166
all 26167
imp 18421 1944
imp 18453 2824
imp 26170 89
imp 26171 89
imp 17429 26172
imp 26173 89
imp 26174 89
imp 18429 26175
imp 26176 89
imp 26177 89
all 26178
imp 26179 89
imp 26180 89
all 26181
imp 26182 89
imp 26183 89
all 26184
imp 26185 89
imp 26186 89
all 26187
imp 26188 89
imp 18427 26189
imp 26190 89
imp 26169 26191
imp 26192 89
imp 16109 2922
imp 16085 26194
imp 16051 26195
imp 26193 26196
all 26197
all 26198
all 26199
all 26200
imp 18498 1944
imp 18538 2827
imp 26203 89
imp 26204 89
imp 18504 26205
imp 26206 89
imp 26207 89
all 26208
imp 26209 89
imp 26210 89
all 26211
imp 26212 89
imp 26213 89
all 26214
imp 26215 89
imp 26216 89
all 26217
imp 26218 89
imp 18503 26219
imp 26220 89
imp 26202 26221
imp 26222 89
= 2317 2720
imp 16192 2923
imp 26224 26225
imp 26223 26226
all 26227
all 26228
all 26229
all 26230
all 26231
spec 2932 555 5750
spec 26232 548 26233
spec 26201 148 26234
spec 26168 599 26235
spec 26160 17 26236
spec 26151 5 26237
spec 26142 25391 26238
mp 23522 26239 5750
= 26134 1
subst 25946 25744 25752 25842 25840
= 26134 6547
refl 26132
law 26244
subst 26243 599 10829 17593 26245
subst 26241 25850 25752 25865 26246
subst 26241 25752 25744 26242 26247
subst 26241 25744 555 5750 26248
mp 26133 26240 26249
mp 4157 26250 5750
mp 3224 26251 5750
mp 25420 26252 25921
refl 25927
law 26254
subst 26131 25927 17 26253 26255
* 2521 1
+ 18330 26257
= 26258 25943
= 1 25936
= 25744 555
imp 18716 1296
imp 10429 14982
imp 26263 89
imp 26264 89
imp 15710 26265
imp 26266 89
imp 26267 89
imp 18722 26268
imp 26269 89
imp 26270 89
all 26271
imp 26272 89
imp 26273 89
all 26274
imp 26275 89
imp 26276 89
all 26277
imp 26278 89
imp 26279 89
all 26280
imp 26281 89
imp 18721 26282
imp 26283 89
imp 26262 26284
imp 26285 89
imp 18772 1944
imp 10587 2824
imp 26288 89
imp 26289 89
imp 16085 26290
imp 26291 89
imp 26292 89
imp 18778 26293
imp 26294 89
imp 26295 89
all 26296
imp 26297 89
imp 26298 89
all 26299
imp 26300 89
imp 26301 89
all 26302
imp 26303 89
imp 26304 89
all 26305
imp 26306 89
imp 18777 26307
imp 26308 89
imp 26287 26309
imp 26310 89
= 25746 726
* 25462 148
= 26313 133
imp 20836 26314
imp 20628 26315
imp 21318 26316
imp 26312 26317
imp 26311 26318
imp 18840 13680
imp 10744 13728
imp 26321 89
imp 26322 89
imp 16192 26323
imp 26324 89
imp 26325 89
imp 18846 26326
imp 26327 89
imp 26328 89
all 26329
imp 26330 89
imp 26331 89
all 26332
imp 26333 89
imp 26334 89
all 26335
imp 26336 89
imp 26337 89
all 26338
imp 26339 89
imp 18845 26340
imp 26341 89
imp 26320 26342
imp 26343 89
+ 2892 555
= 26345 908
imp 19513 23261
imp 10084 26347
imp 21485 26348
imp 26346 26349
imp 26344 26350
all 26351
imp 18910 13759
imp 18941 13807
imp 26354 89
imp 26355 89
imp 16985 26356
imp 26357 89
imp 26358 89
imp 18917 26359
imp 26360 89
imp 26361 89
all 26362
imp 26363 89
imp 26364 89
all 26365
imp 26366 89
imp 26367 89
all 26368
imp 26369 89
imp 26370 89
all 26371
imp 26372 89
imp 18915 26373
imp 26374 89
imp 26353 26375
imp 26376 89
+ 2857 726
= 26378 2357
imp 21372 4682
imp 10272 26380
imp 2748 26381
imp 26379 26382
imp 26377 26383
all 26384
all 26385
= 17180 3917
imp 26387 89
all 26388
imp 26389 89
imp 26390 13899
= 16939 2292
imp 26392 89
all 26393
imp 26394 89
= 20854 2711
imp 20879 13948
imp 26397 89
imp 26398 89
imp 17226 26399
imp 26400 89
imp 26401 89
imp 26396 26402
imp 26403 89
imp 26404 89
all 26405
imp 26406 89
imp 26407 89
all 26408
imp 26409 89
imp 26410 89
all 26411
imp 26412 89
imp 26413 89
all 26414
imp 26415 89
imp 26395 26416
imp 26417 89
imp 26391 26418
imp 26419 89
imp 10429 23621
imp 15710 26421
imp 18722 26422
imp 26420 26423
all 26424
all 26425
all 26426
= 17385 2757
imp 26428 89
all 26429
imp 26430 89
imp 26431 1944
= 17180 2720
imp 26433 89
all 26434
imp 26435 89
= 20930 6603
imp 17429 25663
imp 26438 89
imp 26439 89
imp 26437 26440
imp 26441 89
imp 26442 89
all 26443
imp 26444 89
imp 26445 89
all 26446
imp 26447 89
imp 26448 89
all 26449
imp 26450 89
imp 26451 89
all 26452
imp 26453 89
imp 26436 26454
imp 26455 89
imp 26432 26456
imp 26457 89
imp 10587 2922
imp 16085 26459
imp 18778 26460
imp 26458 26461
all 26462
all 26463
all 26464
all 26465
spec 26232 2521 26233
spec 26466 133 26467
spec 26427 400 26468
spec 26386 17 26469
spec 26352 2792 26470
spec 26319 1 26471
mp 26286 26472 5750
mp 26261 26473 5750
mp 4157 26474 5750
mp 25446 26475 25889
mp 20092 26476 5750
refl 25930
law 26478
subst 26260 25930 17 26477 26479
subst 26259 17 25930 26480 26122
subst 26130 17 25927 26256 26481
subst 25939 25941 20173 26127 26482
* 5 3522
* 1 26484
* 400 548
* 133 26486
* 5 26487
* 1 26488
* 5 20201
* 1 26490
* 1 18338
* 148 400
* 5 26493
* 1 26494
* 148 26486
* 5 26496
* 1 26497
* 5 17977
* 1 26499
+ 26498 26500
+ 26495 26501
+ 26492 26502
+ 26491 26503
+ 26489 26504
+ 26485 26505
+ 23682 26506
= 1 25938
+ 26489 26491
+ 26485 26509
+ 23682 26510
+ 26503 26511
* 17 26486
* 5 26513
* 548 555
* 400 26515
* 17 26516
* 5 26517
+ 26518 20182
+ 26514 26519
+ 20179 26520
* 17 17977
* 5 26522
* 148 26515
* 17 26524
* 5 26525
* 17 12321
* 5 26527
+ 26526 26528
+ 26523 26529
+ 18619 26530
+ 26521 26531
= 26532 1
+ 26491 26502
+ 26489 26534
+ 26485 26535
+ 23682 26536
+ 26492 26537
+ 26528 26520
+ 26526 26539
+ 26523 26540
+ 18619 26541
+ 20179 26542
= 26543 1
+ 26492 26536
+ 23682 26545
+ 20179 26541
+ 18619 26547
+ 18619 1
= 26548 26549
= 26547 1
+ 26492 26535
+ 26485 26552
+ 20179 26540
+ 26523 26554
+ 26523 1
= 26555 26556
= 26554 1
+ 26492 26534
+ 26489 26559
+ 20179 26539
+ 26526 26561
+ 26526 1
= 26562 26563
+ 26528 1
+ 20179 26565
+ 20179 1
+ 26528 26567
= 26566 26568
+ 20202 8
+ 5 20204
= 26570 26571
all 26572
spec 34 26492 5750
spec 26573 26491 26574
spec 26569 26502 26575
refl 26560
law 26577
subst 26564 26559 26504 26576 26578
+ 20179 26563
+ 26526 26567
= 26580 26581
spec 26573 26489 26574
spec 26582 26534 26583
subst 26558 26560 26505 26579 26584
refl 26553
law 26586
subst 26557 26552 26505 26585 26587
+ 20179 26556
+ 26523 26567
= 26589 26590
spec 26573 26485 26574
spec 26591 26535 26592
subst 26551 26553 26506 26588 26593
refl 26546
law 26595
subst 26550 26545 26506 26594 26596
+ 20179 26549
+ 18619 26567
= 26598 26599
spec 26573 23682 26574
spec 26600 26536 26601
subst 26544 26546 26507 26597 26602
+ 26502 26511
+ 26492 26604
+ 26520 26531
+ 20179 26606
= 26607 26567
= 26606 1
+ 26491 26501
+ 26489 26610
+ 26485 26611
+ 23682 26612
+ 26495 26613
+ 26528 26519
+ 26526 26615
+ 26523 26616
+ 18619 26617
+ 26514 26618
= 26619 1
+ 26495 26612
+ 23682 26621
+ 26514 26617
+ 18619 26623
= 26624 26549
= 26623 1
+ 26495 26611
+ 26485 26627
+ 26514 26616
+ 26523 26629
= 26630 26556
= 26629 1
+ 26495 26610
+ 26489 26633
+ 26514 26615
+ 26526 26635
= 26636 26563
+ 26514 26565
+ 26514 1
+ 26528 26639
= 26638 26640
* 133 26515
* 17 26642
+ 26643 8
+ 26643 1
+ 5 26645
= 26644 26646
all 26647
spec 34 26495 5750
spec 26648 26491 26649
spec 26641 26501 26650
refl 26634
law 26652
subst 26637 26633 26534 26651 26653
+ 26514 26563
+ 26526 26639
= 26655 26656
spec 26648 26489 26649
spec 26657 26610 26658
subst 26632 26634 26535 26654 26659
refl 26628
law 26661
subst 26631 26627 26535 26660 26662
+ 26514 26556
+ 26523 26639
= 26664 26665
spec 26648 26485 26649
spec 26666 26611 26667
subst 26626 26628 26536 26663 26668
refl 26622
law 26670
subst 26625 26621 26536 26669 26671
+ 26514 26549
+ 18619 26639
= 26673 26674
spec 26648 23682 26649
spec 26675 26612 26676
subst 26620 26622 26537 26672 26677
+ 26501 26511
+ 26495 26679
+ 26519 26531
+ 26514 26681
= 26682 26639
= 26681 1
+ 26491 26500
+ 26489 26685
+ 26485 26686
+ 23682 26687
+ 26498 26688
+ 26528 20182
+ 26526 26690
+ 26523 26691
+ 18619 26692
+ 26518 26693
= 26694 1
+ 26498 26687
+ 23682 26696
+ 26518 26692
+ 18619 26698
= 26699 26549
= 26698 1
+ 26498 26686
+ 26485 26702
+ 26518 26691
+ 26523 26704
= 26705 26556
= 26704 1
+ 26498 26685
+ 26489 26708
+ 26518 26690
+ 26526 26710
= 26711 26563
+ 26518 26565
+ 26518 1
+ 26528 26714
= 26713 26715
* 555 726
* 548 26717
* 133 26718
* 17 26719
+ 26720 8
+ 26720 1
+ 5 26722
= 26721 26723
all 26724
spec 34 26498 5750
spec 26725 26491 26726
spec 26716 26500 26727
refl 26709
law 26729
subst 26712 26708 26610 26728 26730
+ 26518 26563
+ 26526 26714
= 26732 26733
spec 26725 26489 26726
spec 26734 26685 26735
subst 26707 26709 26611 26731 26736
refl 26703
law 26738
subst 26706 26702 26611 26737 26739
+ 26518 26556
+ 26523 26714
= 26741 26742
spec 26725 26485 26726
spec 26743 26686 26744
subst 26701 26703 26612 26740 26745
refl 26697
law 26747
subst 26700 26696 26612 26746 26748
+ 26518 26549
+ 18619 26714
= 26750 26751
spec 26725 23682 26726
spec 26752 26687 26753
subst 26695 26697 26613 26749 26754
+ 26500 26511
+ 26498 26756
+ 20182 26531
+ 26518 26758
= 26759 26714
= 26758 1
+ 26500 26510
+ 23682 26762
+ 20182 26530
+ 18619 26764
= 26765 26549
= 26764 1
+ 26500 26509
+ 26485 26768
+ 20182 26529
+ 26523 26770
= 26771 26556
= 26770 1
+ 26500 26491
+ 26489 26774
+ 20182 26528
+ 26526 26776
= 26777 26563
+ 20182 1
+ 1 20182
= 26779 26780
spec 15 26500 5750
spec 26781 26491 26782
refl 26775
law 26784
subst 26778 26774 26685 26783 26785
+ 20182 26563
+ 26526 26779
= 26787 26788
* 133 20189
* 17 26790
+ 26791 8
+ 26791 1
+ 5 26793
= 26792 26794
all 26795
spec 34 26500 5750
spec 26796 26489 26797
spec 26789 26491 26798
subst 26773 26775 26686 26786 26799
refl 26769
law 26801
subst 26772 26768 26686 26800 26802
+ 20182 26556
+ 26523 26779
= 26804 26805
spec 26796 26485 26797
spec 26806 26509 26807
subst 26767 26769 26687 26803 26808
refl 26763
law 26810
subst 26766 26762 26687 26809 26811
+ 20182 26549
+ 18619 26779
= 26813 26814
spec 26796 23682 26797
spec 26815 26510 26816
subst 26761 26763 26688 26812 26817
refl 26757
law 26819
subst 26760 26756 26688 26818 26820
+ 26519 1
+ 26518 26779
= 26822 26823
+ 26720 5
+ 26825 1
= 26826 26721
all 26827
spec 23 26498 5750
spec 26828 26500 26829
spec 26824 26511 26830
subst 26684 26757 26689 26821 26831
subst 26684 26689 26613 26755 26832
refl 26680
law 26834
subst 26683 26679 26613 26833 26835
+ 26520 1
+ 26514 26822
= 26837 26838
+ 26643 5
+ 26840 1
= 26841 26644
all 26842
spec 23 26495 5750
spec 26843 26501 26844
spec 26839 26511 26845
subst 26609 26680 26614 26836 26846
subst 26609 26614 26537 26678 26847
refl 26605
law 26849
subst 26608 26604 26537 26848 26850
+ 26521 1
+ 20179 26837
= 26852 26853
+ 20202 5
+ 26855 1
= 26856 26570
all 26857
spec 23 26492 5750
spec 26858 26502 26859
spec 26854 26511 26860
subst 26533 26605 26538 26851 26861
subst 26533 26538 26507 26603 26862
+ 26503 25931
+ 26521 25937
= 26865 26852
= 25937 1
+ 23682 26491
* 10829 26868
+ 18619 26528
* 19088 26870
= 26871 1
+ 26485 26489
+ 26868 26873
+ 26523 26526
+ 26870 26875
= 26876 1
+ 26491 26873
+ 23682 26878
+ 26528 26875
+ 18619 26880
= 26881 26549
= 26880 1
+ 26491 26489
+ 26485 26884
+ 26528 26526
+ 26523 26886
= 26887 26556
+ 1 26528
= 26565 26889
spec 15 26491 5750
spec 26890 26489 26891
refl 26885
law 26893
subst 26888 26884 26509 26892 26894
+ 26528 26556
+ 26523 26565
= 26896 26897
* 400 726
* 133 26899
* 17 26900
+ 26901 8
+ 26901 1
+ 5 26903
= 26902 26904
all 26905
spec 34 26491 5750
spec 26906 26485 26907
spec 26898 26489 26908
subst 26883 26885 26510 26895 26909
refl 26879
law 26911
subst 26882 26878 26510 26910 26912
+ 26870 1
+ 18619 26565
= 26914 26915
* 17 3522
+ 26917 5
+ 26918 1
+ 26917 8
= 26919 26920
all 26921
spec 23 23682 5750
spec 26922 26491 26923
spec 26916 26873 26924
subst 26877 26879 26511 26913 26925
* 51 26868
* 400 26868
+ 26927 26928
* 51 26870
* 548 26870
+ 26930 26931
= 26932 1
+ 26868 26928
+ 26870 26931
= 26935 26914
= 26931 1
* 400 23682
* 400 26491
+ 26938 26939
* 548 18619
* 548 26528
+ 26941 26942
= 26943 1
+ 26485 26939
+ 26523 26942
= 26946 26556
= 26942 1
* 400 26490
* 1 26949
* 548 26527
* 5 26951
= 26952 59
= 26951 1
* 400 20201
* 5 26955
* 548 12321
* 17 26957
= 26958 70
= 26957 1
* 3522 548
* 17977 1
* 148 1978
= 26962 26963
* 1118 1
* 400 59
= 26965 26966
all 26967
spec 86 133 5750
spec 26968 400 26969
spec 26964 548 26970
* 3694 548
* 5208 555
= 26973 17774
spec 20229 133 20230
refl 26972
law 26976
subst 26974 3694 3522 26975 26977
= 1 26973
* 5208 1
* 548 1153
= 26980 26981
spec 20242 133 20243
spec 26982 548 26983
subst 26979 26972 26955 26984 26977
subst 26960 26972 26961 26978 26985
subst 26960 26961 26487 26971 26986
refl 26956
law 26988
subst 26959 26955 26487 26987 26989
* 3458 20201
spec 20253 20201 20254
* 1118 20201
* 7218 12321
* 1 12321
= 26994 26995
refl 26993
law 26997
subst 26996 1118 3458 20260 26998
= 1 26994
spec 20267 20201 20268
subst 27000 26993 26949 27001 26998
subst 26954 26993 26991 26999 27002
subst 26954 26991 26956 26992 27003
subst 26954 26956 26488 26990 27004
refl 26950
law 27006
subst 26953 26949 26488 27005 27007
* 10915 26490
* 3558 1
* 5 1978
= 27010 27011
spec 85 400 19145
spec 27012 26490 27013
* 1120 26490
* 1976 26527
* 1 26527
= 27016 27017
spec 20229 1 20230
refl 27015
law 27020
subst 27018 1120 10915 27019 27021
= 1 27016
spec 20242 1 20243
spec 18686 26490 27024
subst 27023 27015 26939 27025 27021
subst 26948 27015 27009 27022 27026
subst 26948 27009 26950 27014 27027
subst 26948 26950 26489 27008 27028
refl 26945
law 27030
subst 26947 26939 26489 27029 27031
+ 1 26942
= 26943 27033
= 26941 1
* 400 4941
* 1 27036
* 548 1379
* 5 27038
= 27039 59
= 27038 1
* 5 3694
* 17 5208
= 27043 70
refl 27042
law 27045
subst 27044 3694 3522 26975 27046
* 3458 133
spec 20253 133 20254
* 1118 133
* 7218 148
= 27051 6195
refl 27050
law 27053
subst 27052 1118 3458 20260 27054
= 1 27051
spec 20267 133 20268
subst 27056 27050 27036 27057 27054
subst 27041 27050 27048 27055 27058
subst 27041 27048 27042 27049 27059
subst 27041 27042 26484 27047 27060
refl 27037
law 27062
subst 27040 27036 26484 27061 27063
* 10915 4941
spec 27012 4941 27013
* 1120 4941
* 1976 1379
* 1 1379
= 27068 27069
refl 27067
law 27071
subst 27070 1120 10915 27019 27072
= 1 27068
spec 18686 4941 27024
subst 27074 27067 26938 27075 27072
subst 27035 27067 27065 27073 27076
subst 27035 27065 27037 27066 27077
subst 27035 27037 26485 27064 27078
refl 26940
law 27080
subst 27034 26938 26485 27079 27081
subst 26944 26945 26873 27032 27082
* 548 26549
+ 26941 1978
= 27084 27085
spec 20400 23682 20401
spec 27086 26491 27087
subst 26937 26940 26873 27083 27088
refl 26934
law 27090
subst 26936 26928 26873 27089 27091
+ 1 26931
= 26932 27093
= 26930 1
* 51 23682
* 51 26491
+ 27096 27097
* 51 18619
* 51 26528
+ 27099 27100
= 27101 1
+ 23682 27097
+ 18619 27100
= 27104 26549
spec 56 26491 5750
refl 27103
law 27107
subst 27105 27097 26491 27106 27108
+ 1 27100
= 27101 27110
spec 56 23682 5750
refl 27098
law 27113
subst 27111 27096 23682 27112 27114
subst 27102 27103 26868 27109 27115
* 51 26549
+ 27099 55
= 27117 27118
spec 8136 23682 8137
spec 27119 26491 27120
subst 27095 27098 26868 27116 27121
refl 26929
law 27123
subst 27094 26927 26868 27122 27124
subst 26933 26934 26874 27092 27125
spec 26107 26868 26108
subst 26872 26929 26874 27126 27127
subst 26872 26874 26511 26926 27128
* 10829 25930
* 19088 25936
= 27131 26105
= 25936 1
* 1 3558
+ 64 27134
* 27135 133
* 20438 148
= 27137 1
* 27134 133
+ 23201 27139
* 20208 148
+ 18622 27141
= 27142 1
+ 23682 27139
+ 18619 27141
= 27145 26549
= 27141 1
* 3558 133
* 1 27148
* 20207 148
* 5 27150
= 27151 59
= 27150 1
* 5 6333
* 555 148
* 17 27155
= 27156 70
spec 17775 133 17776
refl 27154
law 27159
subst 27157 6333 20201 27158 27160
spec 21996 133 21997
subst 27153 27154 26490 27161 27162
refl 27149
law 27164
subst 27152 27148 26490 27163 27165
* 20208 1
* 5 21994
= 27167 27168
spec 85 3558 19145
spec 27169 133 27170
subst 27147 27149 26491 27166 27171
refl 27144
law 27173
subst 27146 27139 26491 27172 27174
+ 1 27141
= 27142 27176
refl 27140
law 27178
subst 27177 23201 23682 23689 27179
subst 27143 27144 26868 27175 27180
* 20438 1
+ 23685 27167
= 27182 27183
+ 1384 5
* 27185 1
+ 18623 59
= 27186 27187
all 27188
spec 80 64 5750
spec 27189 27134 27190
spec 27184 133 27191
subst 27138 27140 26868 27181 27192
= 25936 6195
= 20174 1
+ 5 3558
* 27196 1
= 20508 1
+ 59 27010
= 20513 1
+ 64 27010
= 20517 16588
= 20512 1
* 5 19125
= 20521 1
* 64 548
spec 23687 548 23688
= 20526 17774
refl 4681
law 27209
subst 27208 59 64 23693 27210
= 1 20526
spec 18629 1 18630
spec 84 548 27213
subst 27212 4681 27204 27214 27210
subst 27205 4681 27206 27211 27215
subst 27205 27206 27134 27207 27216
= 20537 70
refl 27011
law 27219
subst 27218 1978 19125 19226 27220
spec 21996 1 21997
subst 27203 27011 27204 27221 27222
subst 27203 27204 27134 27217 27223
refl 27201
law 27225
subst 27202 27010 27134 27224 27226
+ 1 20512
= 20513 27228
refl 27199
law 27230
subst 27229 59 64 23693 27231
subst 27200 27201 27135 27227 27232
* 20507 1
+ 70 21994
= 27234 27235
spec 19933 3558 19934
spec 27236 1 27237
subst 27198 27199 27135 27233 27238
= 20174 64
= 20173 1
* 19088 5
= 20563 1
+ 2416 1976
= 20566 1
+ 5 1976
= 20569 25
refl 27246
law 27248
subst 27247 1976 3558 22003 27249
+ 1 11333
= 20566 27251
spec 56 5 5750
refl 27244
law 27254
subst 27252 2416 5 27253 27255
subst 27245 27246 27196 27250 27256
spec 19279 5 19280
subst 27243 27244 27196 27257 27258
= 20173 2388
refl 2792
law 27261
subst 27260 2521 19088 19110 27262
subst 27241 27242 27196 27259 27263
refl 25929
law 27265
subst 27240 2792 27196 27264 27266
subst 27195 27197 27135 27239 27267
subst 27194 25929 27135 27268 26479
subst 27133 27136 26868 27193 27269
refl 27130
law 27271
subst 27132 25930 26868 27270 27272
* 1 25936
= 25937 27274
refl 25931
law 27276
subst 27275 599 10829 17593 27277
subst 26867 27130 26869 27273 27278
subst 26867 26869 26511 27129 27279
refl 26864
law 27281
subst 26866 25931 26511 27280 27282
+ 1 25937
= 25938 27284
= 25935 1
+ 26492 26495
* 19088 27287
+ 20179 26514
* 19183 27289
= 27290 1
+ 27287 26501
+ 27289 1
+ 20179 26639
= 27293 27294
spec 26858 26495 26859
spec 27295 26501 27296
* 51 27287
* 548 27287
+ 27298 27299
* 51 27289
* 555 27289
+ 27301 27302
= 27303 1
+ 27287 27299
+ 27289 27302
= 27306 27293
= 27302 1
+ 26500 26498
spec 26781 26498 26782
* 548 26492
* 548 26495
+ 27311 27312
* 555 20179
* 555 26514
+ 27314 27315
= 27316 1
+ 26500 27312
+ 20182 27315
= 27319 26779
= 27315 1
* 548 26494
* 1 27322
* 555 26513
* 5 27324
= 27325 59
= 27324 1
* 548 26493
* 5 27328
* 555 26486
* 17 27330
= 27331 70
= 27330 1
* 548 400
* 148 27334
* 555 548
* 400 27336
= 27337 1120
spec 17775 400 17776
refl 27335
law 27340
subst 27338 27334 26486 27339 27341
* 17977 400
* 20180 1
* 400 17773
= 27344 27345
spec 18687 548 18688
spec 27346 400 27347
* 5208 400
* 12563 548
= 27350 19125
spec 17775 148 17776
refl 27349
law 27353
subst 27351 5208 17977 27352 27354
= 1 27350
* 12563 1
* 555 1120
= 27357 27358
spec 21983 148 21984
spec 27359 400 27360
subst 27356 27349 27328 27361 27354
subst 27333 27349 27343 27355 27362
subst 27333 27343 27335 27348 27363
subst 27333 27335 26496 27342 27364
refl 27329
law 27366
subst 27332 27328 26496 27365 27367
* 3558 26493
spec 21996 26493 21997
* 1976 26493
* 11333 26486
* 1 26486
= 27372 27373
refl 27371
law 27375
subst 27374 1976 3558 22003 27376
= 1 27372
spec 22010 26493 22011
subst 27378 27371 27322 27379 27376
subst 27327 27371 27369 27377 27380
subst 27327 27369 27329 27370 27381
subst 27327 27329 26497 27368 27382
refl 27323
law 27384
subst 27326 27322 26497 27383 27385
* 19125 26494
* 3489 1
* 5 17773
= 27388 27389
spec 85 548 19145
spec 27390 26494 27391
* 1978 26494
* 19223 26513
* 1 26513
= 27394 27395
refl 27393
law 27397
subst 27396 1978 19125 19226 27398
= 1 27394
spec 21983 1 21984
spec 20241 26494 27401
subst 27400 27393 27312 27402 27398
subst 27321 27393 27387 27399 27403
subst 27321 27387 27323 27392 27404
subst 27321 27323 26498 27386 27405
refl 27318
law 27407
subst 27320 27312 26498 27406 27408
+ 1 27315
= 27316 27410
= 27314 1
* 548 18338
* 1 27413
* 555 1374
* 5 27415
= 27416 59
= 27415 1
* 5 5208
= 20460 70
refl 27419
law 27421
subst 27420 5208 17977 27352 27422
* 3558 148
spec 21996 148 21997
* 1976 148
* 11333 400
= 27427 10915
refl 27426
law 27429
subst 27428 1976 3558 22003 27430
= 1 27427
spec 22010 148 22011
subst 27432 27426 27413 27433 27430
subst 27418 27426 27424 27431 27434
subst 27418 27424 27419 27425 27435
subst 27418 27419 26499 27423 27436
refl 27414
law 27438
subst 27417 27413 26499 27437 27439
* 19125 18338
spec 27390 18338 27391
* 1978 18338
* 19223 1374
* 1 1374
= 27444 27445
refl 27443
law 27447
subst 27446 1978 19125 19226 27448
= 1 27444
spec 20241 18338 27401
subst 27450 27443 27311 27451 27448
subst 27412 27443 27441 27449 27452
subst 27412 27441 27414 27442 27453
subst 27412 27414 26500 27440 27454
refl 27313
law 27456
subst 27411 27311 26500 27455 27457
subst 27317 27318 27309 27409 27458
* 555 26567
+ 27314 17773
= 27460 27461
* 726 8
+ 17638 20284
= 27463 27464
all 27465
spec 74 548 5750
spec 27466 26492 27467
spec 27462 26495 27468
subst 27308 27313 27309 27459 27469
subst 27308 27309 26501 27310 27470
refl 27305
law 27472
subst 27307 27299 26501 27471 27473
+ 1 27302
= 27303 27475
= 27301 1
* 51 26492
* 51 26495
+ 27478 27479
* 51 20179
* 51 26514
+ 27481 27482
= 27483 1
+ 26492 27479
+ 20179 27482
= 27486 26567
spec 56 26495 5750
refl 27485
law 27489
subst 27487 27479 26495 27488 27490
+ 1 27482
= 27483 27492
spec 56 26492 5750
refl 27480
law 27495
subst 27493 27478 26492 27494 27496
subst 27484 27485 27287 27491 27497
* 51 26567
+ 27481 55
= 27499 27500
spec 8136 26492 8137
spec 27501 26495 27502
subst 27477 27480 27287 27498 27503
refl 27300
law 27505
subst 27476 27298 27287 27504 27506
subst 27304 27305 27292 27474 27507
spec 19279 27287 19280
subst 27291 27300 27292 27508 27509
subst 27291 27292 26503 27297 27510
* 19088 25927
* 19183 25934
= 27513 19277
= 25934 1
* 1 3458
+ 64 27516
* 27517 148
+ 16587 21784
* 27519 400
= 27520 1
* 64 148
* 27516 148
+ 27522 27523
* 21784 400
+ 20443 27525
= 27526 1
+ 26492 27523
+ 20179 27525
= 27529 26567
= 27525 1
* 3458 148
* 1 27532
* 17771 400
* 5 27534
= 27535 59
= 27534 1
* 5 6084
* 17 27334
= 27539 70
spec 20229 148 20230
refl 27538
law 27542
subst 27540 6084 26493 27541 27543
spec 20253 148 20254
subst 27537 27538 26494 27544 27545
refl 27533
law 27547
subst 27536 27532 26494 27546 27548
* 21784 1
* 5 19213
= 27550 27551
spec 85 3458 19145
spec 27552 148 27553
subst 27531 27533 26495 27549 27554
refl 27528
law 27556
subst 27530 27523 26495 27555 27557
+ 1 27525
= 27526 27559
spec 23687 148 23688
refl 27524
law 27562
subst 27560 27522 26492 27561 27563
subst 27527 27528 27287 27558 27564
* 27519 1
+ 23685 27550
= 27566 27567
spec 27189 27516 27190
spec 27568 148 27569
subst 27521 27524 27287 27565 27570
= 25934 10915
= 25933 1
+ 1 10915
* 5 27574
* 17 27196
= 27576 1
* 5 10915
+ 59 27578
* 17 3558
+ 69 27580
= 27581 1
+ 64 27578
+ 16587 27580
= 27584 16588
= 27580 1
* 64 400
spec 23687 400 23688
= 20164 19125
refl 3945
law 27590
subst 27589 59 64 23693 27591
= 1 20164
spec 84 400 27213
subst 27593 3945 27578 27594 27591
subst 27586 3945 27587 27592 27595
subst 27586 27587 27516 27588 27596
refl 27583
law 27598
subst 27585 27578 27516 27597 27599
+ 1 27580
= 27581 27601
refl 27579
law 27603
subst 27602 59 64 23693 27604
subst 27582 27583 27517 27600 27605
spec 19918 1 19919
spec 72 10915 27607
subst 27577 27579 27517 27606 27608
= 25933 70
= 2792 1
* 10829 1
= 27242 1
+ 55 1120
= 27244 1
+ 1 1120
= 27246 8
refl 27616
law 27618
subst 27617 1120 10915 27019 27619
+ 1 1976
= 27244 27621
refl 27614
law 27623
subst 27622 55 1 11950 27624
subst 27615 27616 27574 27620 27625
spec 26107 1 26108
subst 27613 27614 27574 27626 27627
= 2792 64
refl 25391
law 27630
subst 27629 599 10829 17593 27631
subst 27611 27612 27574 27628 27632
refl 25926
law 27634
subst 27610 25391 27574 27633 27635
subst 27573 27575 27517 27609 27636
subst 27572 25926 27517 27637 26255
subst 27515 27518 27287 27571 27638
refl 27512
law 27640
subst 27514 25927 27287 27639 27641
* 1 25934
= 25935 27643
refl 25928
law 27645
subst 27644 2521 19088 19110 27646
subst 27286 27512 27288 27642 27647
subst 27286 27288 26503 27511 27648
refl 25932
law 27650
subst 27285 25928 26503 27649 27651
subst 25939 26864 26512 27283 27652
subst 25939 26512 26507 26863 27653
subst 26508 25932 26507 27654 27651
* 5 26486
* 1 27656
+ 27657 27134
+ 27516 27658
+ 64 27659
+ 133 148
* 27660 27661
* 17 26515
* 5 27663
+ 27664 20208
+ 21784 27665
+ 16587 27666
* 27667 23203
= 27668 1
+ 23682 26492
+ 27670 26536
+ 18619 20179
+ 27672 26541
= 27673 1
+ 27672 1
= 27675 26599
spec 26922 26492 26923
spec 27676 26536 27677
subst 27674 26546 26507 26597 27678
* 64 27661
* 27659 27661
+ 27680 27681
* 16587 23203
* 27666 23203
+ 27683 27684
= 27685 1
+ 27670 27681
+ 27672 27684
= 27688 27675
= 27684 1
+ 26485 26495
+ 27691 26611
+ 26523 26514
+ 27693 26616
= 27694 1
+ 27693 1
= 27696 26665
* 133 20180
* 17 27698
+ 27699 5
+ 27700 1
+ 27699 8
= 27701 27702
all 27703
spec 23 26485 5750
spec 27704 26495 27705
spec 27697 26611 27706
subst 27695 26628 26536 26663 27707
* 27516 27661
* 27658 27661
+ 27709 27710
* 21784 23203
* 27665 23203
+ 27712 27713
= 27714 1
+ 27691 27710
+ 27693 27713
= 27717 27696
= 27713 1
+ 26489 26498
+ 27720 26685
+ 26526 26518
+ 27722 26690
= 27723 1
+ 27722 1
= 27725 26733
* 400 26717
* 133 27727
* 17 27728
+ 27729 5
+ 27730 1
+ 27729 8
= 27731 27732
all 27733
spec 23 26489 5750
spec 27734 26498 27735
spec 27726 26685 27736
subst 27724 26709 26611 26731 27737
* 27657 27661
* 27134 27661
+ 27739 27740
* 27664 23203
* 20208 23203
+ 27742 27743
= 27744 1
+ 27720 27740
+ 27722 27743
= 27747 27725
= 27743 1
* 27134 148
+ 27139 27750
+ 27141 20444
= 27752 1
+ 26491 27750
+ 26528 20444
= 27755 26565
= 20444 1
* 1 27424
= 20455 59
= 20454 1
subst 27760 27419 26499 27423 27425
refl 27758
law 27762
subst 27759 27424 26499 27761 27763
spec 27169 148 27170
subst 27757 27758 26500 27764 27765
refl 27754
law 27767
subst 27756 27750 26500 27766 27768
+ 1 20444
= 27752 27770
refl 27751
law 27772
subst 27771 27139 26491 27172 27773
subst 27753 27754 26685 27769 27774
* 20208 149
+ 27141 27167
= 27776 27777
* 20210 8
* 20210 5
+ 27780 20476
= 27779 27781
all 27782
spec 74 27134 5750
spec 27783 133 27784
spec 27778 148 27785
subst 27749 27751 26685 27775 27786
refl 27746
law 27788
subst 27748 27740 26685 27787 27789
+ 1 27743
= 27744 27791
= 27742 1
* 27657 133
* 27657 148
+ 27794 27795
* 27664 148
* 27664 400
+ 27797 27798
= 27799 1
+ 26489 27795
+ 26526 27798
= 27802 26563
= 27798 1
* 27656 148
* 1 27805
* 27663 400
* 5 27807
= 27808 59
= 27807 1
* 26486 148
* 5 27811
* 26515 400
* 17 27813
= 27814 70
= 27813 1
* 400 17977
* 548 20180
= 27818 1
* 26493 548
* 26486 1
* 400 1978
= 27821 27822
spec 18687 400 18688
spec 27823 548 27824
* 6084 548
* 27334 555
= 27827 17774
refl 27826
law 27829
subst 27828 6084 26493 27541 27830
= 1 27827
* 27334 1
* 548 1120
= 27833 27834
spec 20242 148 20243
spec 27835 548 27836
subst 27832 27826 27817 27837 27830
subst 27819 27826 27820 27831 27838
subst 27819 27820 26496 27825 27839
* 400 5208
* 548 12563
= 27842 1978
refl 27841
law 27844
subst 27843 5208 17977 27352 27845
* 26515 1
* 548 17773
= 27847 27848
spec 20242 548 20243
spec 27849 148 27850
subst 27816 27841 27817 27846 27851
subst 27816 27817 26496 27840 27852
refl 27812
law 27854
subst 27815 27811 26496 27853 27855
* 27663 1
* 17 27847
= 27857 27858
spec 18629 26486 18630
spec 27859 148 27860
subst 27810 27812 26497 27856 27861
refl 27806
law 27863
subst 27809 27805 26497 27862 27864
* 27664 1
* 5 27857
= 27866 27867
spec 85 27656 19145
spec 27868 148 27869
subst 27804 27806 26498 27865 27870
refl 27801
law 27872
subst 27803 27795 26498 27871 27873
+ 1 27798
= 27799 27875
= 27797 1
* 27656 133
* 1 27878
* 27663 148
* 5 27880
= 27881 59
= 27880 1
* 26486 133
* 5 27884
* 26515 148
* 17 27886
= 27887 70
= 27886 1
* 400 6333
* 548 27155
= 27891 1978
refl 27890
law 27893
subst 27892 6333 20201 27158 27894
spec 27849 133 27850
subst 27889 27890 26955 27895 27896
subst 27889 26955 26487 26987 27897
refl 27885
law 27899
subst 27888 27884 26487 27898 27900
spec 27859 133 27860
subst 27883 27885 26488 27901 27902
refl 27879
law 27904
subst 27882 27878 26488 27903 27905
spec 27868 133 27869
subst 27877 27879 26489 27906 27907
refl 27796
law 27909
subst 27876 27794 26489 27908 27910
subst 27800 27801 27720 27874 27911
* 27664 149
+ 27797 27866
= 27913 27914
* 133 26717
* 17 27916
* 27917 8
* 27917 5
* 27917 1
+ 27919 27920
= 27918 27921
all 27922
spec 74 27657 5750
spec 27923 133 27924
spec 27915 148 27925
subst 27793 27796 27720 27912 27926
refl 27741
law 27928
subst 27792 27739 27720 27927 27929
subst 27745 27746 27721 27790 27930
* 27665 1
+ 27866 27167
= 27932 27933
+ 27917 5
* 27935 1
+ 27920 59
= 27936 27937
all 27938
spec 80 27657 5750
spec 27939 27134 27940
spec 27934 27661 27941
subst 27719 27741 27721 27931 27942
subst 27719 27721 26611 27738 27943
refl 27716
law 27945
subst 27718 27710 26611 27944 27946
+ 1 27713
= 27714 27948
= 27712 1
* 27516 133
+ 27951 27523
* 21784 148
+ 27953 27525
= 27954 1
+ 26485 27523
+ 26523 27525
= 27957 26556
refl 27956
law 27959
subst 27958 27523 26495 27555 27960
= 27954 27559
= 27953 1
* 1 27048
* 17771 148
* 5 27965
= 27966 59
= 27965 1
subst 27968 27042 26484 27047 27049
refl 27964
law 27970
subst 27967 27048 26484 27969 27971
spec 27552 133 27553
subst 27963 27964 26485 27972 27973
refl 27952
law 27975
subst 27962 27951 26485 27974 27976
subst 27955 27956 27691 27961 27977
* 21784 149
+ 27953 27550
= 27979 27980
* 21791 8
* 21791 5
* 21791 1
+ 27983 27984
= 27982 27985
all 27986
spec 74 27516 5750
spec 27987 133 27988
spec 27981 148 27989
subst 27950 27952 27691 27978 27990
refl 27711
law 27992
subst 27949 27709 27691 27991 27993
subst 27715 27716 27692 27947 27994
* 27666 1
+ 27550 27932
= 27996 27997
+ 21791 5
* 27999 1
+ 27984 59
= 28000 28001
all 28002
spec 80 27516 5750
spec 28003 27658 28004
spec 27998 27661 28005
subst 27690 27711 27692 27995 28006
subst 27690 27692 26536 27708 28007
refl 27687
law 28009
subst 27689 27681 26536 28008 28010
+ 1 27684
= 27685 28012
= 27683 1
+ 23201 27522
+ 18622 20443
= 28016 1
+ 23682 27522
+ 18619 20443
= 28019 26549
refl 28018
law 28021
subst 28020 27522 26492 27561 28022
+ 1 20443
= 28016 28024
refl 28015
law 28026
subst 28025 23201 23682 23689 28027
subst 28017 28018 27670 28023 28028
* 16587 149
+ 18622 23685
= 28030 28031
* 1384 8
* 1384 5
+ 28034 18623
= 28033 28035
all 28036
spec 74 64 5750
spec 28037 133 28038
spec 28032 148 28039
subst 28014 28015 27670 28029 28040
refl 27682
law 28042
subst 28013 27680 27670 28041 28043
subst 27686 27687 27671 28011 28044
* 27667 1
+ 23685 27996
= 28046 28047
spec 27189 27659 27190
spec 28048 27661 28049
subst 27669 27682 27671 28045 28050
subst 27669 27671 26507 27679 28051
* 27660 3730
* 27667 4084
= 28054 28046
spec 10838 133 10839
refl 28053
law 28057
subst 28055 3730 27661 28056 28058
* 1 4084
= 25924 28060
= 25923 1
* 27196 27574
* 20507 27196
= 28064 1
+ 27517 27658
+ 27519 1
+ 21784 1
+ 16587 28068
= 28067 28069
+ 27185 1
+ 1384 8
= 28071 28072
all 28073
spec 23 64 5750
spec 28074 27516 28075
spec 28070 27658 28076
* 3558 27574
+ 27575 28078
* 20207 27196
+ 27576 28080
= 28081 1
+ 27517 28078
+ 27519 28080
= 28084 28067
= 28080 1
+ 27134 27657
+ 20208 1
+ 1 20208
= 28088 28089
spec 15 27134 5750
spec 28090 27657 28091
* 3558 10915
+ 27010 28093
* 20207 3558
+ 20512 28095
= 28096 1
+ 27134 28093
+ 20208 28095
= 28099 28088
= 28095 1
* 5 27373
* 5 26515
* 17 28103
= 28104 1
* 64 26486
spec 23687 26486 23688
* 59 26486
* 69 26515
* 1 26515
= 28109 28110
refl 28108
law 28112
subst 28111 59 64 23693 28113
= 1 28109
spec 84 26486 27213
subst 28115 28108 28102 28116 28113
subst 28105 28108 28106 28114 28117
subst 28105 28106 27657 28107 28118
* 548 10915
* 5 28120
* 555 3558
* 17 28122
= 28123 70
= 28122 1
* 1 27334
* 5 27336
= 28127 59
refl 28126
law 28129
subst 28128 27334 26486 27339 28130
* 19125 400
spec 27390 400 27391
* 1978 400
* 19223 548
= 28135 19125
refl 28134
law 28137
subst 28136 1978 19125 19226 28138
= 1 28135
spec 20241 400 27401
subst 28140 28134 28120 28141 28138
subst 28125 28134 28132 28139 28142
subst 28125 28132 28126 28133 28143
subst 28125 28126 27373 28131 28144
refl 28121
law 28146
subst 28124 28120 27373 28145 28147
spec 21996 10915 21997
subst 28101 28121 28102 28148 28149
subst 28101 28102 27657 28119 28150
refl 28098
law 28152
subst 28100 28093 27657 28151 28153
+ 1 28095
= 28096 28155
refl 28094
law 28157
subst 28156 27010 27134 27224 28158
subst 28097 28098 28087 28154 28159
* 20207 8
+ 20512 21994
= 28161 28162
* 18123 8
* 18123 5
+ 28165 20467
= 28164 28166
all 28167
spec 74 3558 5750
spec 28168 1 28169
spec 28163 10915 28170
subst 28086 28094 28087 28160 28171
subst 28086 28087 27658 28092 28172
refl 28083
law 28174
subst 28085 28078 27658 28173 28175
+ 1 28080
= 28081 28177
refl 28079
law 28179
subst 28178 27575 27517 27609 28180
subst 28082 28083 28066 28176 28181
spec 27236 27574 27237
subst 28065 28079 28066 28182 28183
subst 28065 28066 27660 28077 28184
* 27196 25391
* 20507 2792
= 28187 27234
refl 28186
law 28189
subst 28188 25391 27574 27633 28190
* 1 2792
= 25923 28192
refl 25392
law 28194
subst 28193 2792 27196 27264 28195
subst 28062 28186 28063 28191 28196
subst 28062 28063 27660 28185 28197
refl 25393
law 28199
subst 28061 25392 27660 28198 28200
subst 25925 28053 27662 28059 28201
subst 25925 27662 26507 28052 28202
subst 25925 26507 25932 27655 28203
subst 25925 25932 20173 26483 28204
mp 25394 25922 28205
mp 25390 5750 28206
intro 28207
gen 28208
mp 20094 20095 28209
intro 28210
dne 28211
mp 25359 5750 28212
intro 28213
gen 28214
mp 20094 20095 28215
intro 28216
dne 28217
mp 25327 5750 28218
intro 28219
gen 28220
mp 20094 20095 28221
intro 28222
dne 28223
intro 28224
intro 28225
intro 28226
gen 28227
gen 28228
gen 28229
gen 28230
gen 28231
mp 4122 25302 28232
intro 28233
* 55 51
= 28235 1
+ 0 5
= 28237 5
+ 0 17
= 28239 17
= 28235 5
imp 22411 3815
imp 2884 3875
imp 28243 89
imp 28244 89
imp 22417 28245
imp 28246 89
imp 28247 89
all 28248
imp 28249 89
imp 28250 89
all 28251
imp 28252 89
imp 28253 89
all 28254
imp 28255 89
imp 28256 89
all 28257
imp 28258 89
imp 22416 28259
imp 28260 89
imp 28242 28261
imp 28262 89
imp 28241 28263
imp 2650 28264
imp 2469 28265
imp 2691 28266
imp 28240 28267
= 3817 133
imp 4594 3815
imp 4157 3875
imp 28271 89
imp 28272 89
imp 4600 28273
imp 28274 89
imp 28275 89
all 28276
imp 28277 89
imp 28278 89
all 28279
imp 28280 89
imp 28281 89
all 28282
imp 28283 89
imp 28284 89
all 28285
imp 28286 89
imp 4599 28287
imp 28288 89
imp 28270 28289
imp 28290 89
imp 3868 28291
imp 2818 28292
imp 3866 28293
imp 23073 28294
imp 28269 28295
all 28296
+ 0 148
= 28298 148
imp 16369 3815
imp 3944 3875
imp 28301 89
imp 28302 89
imp 16375 28303
imp 28304 89
imp 28305 89
all 28306
imp 28307 89
imp 28308 89
all 28309
imp 28310 89
imp 28311 89
all 28312
imp 28313 89
imp 28314 89
all 28315
imp 28316 89
imp 16374 28317
imp 28318 89
imp 28300 28319
imp 28320 89
imp 3868 28321
imp 18220 28322
imp 3866 28323
imp 3842 28324
imp 28299 28325
all 28326
all 28327
imp 16438 3815
imp 4525 3875
imp 28330 89
imp 28331 89
imp 16444 28332
imp 28333 89
imp 28334 89
all 28335
imp 28336 89
imp 28337 89
all 28338
imp 28339 89
imp 28340 89
all 28341
imp 28342 89
imp 28343 89
all 28344
imp 28345 89
imp 16443 28346
imp 28347 89
imp 28329 28348
imp 28349 89
imp 3868 28350
imp 2818 28351
imp 3866 28352
imp 3067 28353
imp 22386 28354
all 28355
all 28356
all 28357
imp 22461 1944
imp 3866 2824
imp 28360 89
imp 28361 89
imp 2748 28362
imp 28363 89
imp 28364 89
imp 22467 28365
imp 28366 89
imp 28367 89
all 28368
imp 28369 89
imp 28370 89
all 28371
imp 28372 89
imp 28373 89
all 28374
imp 28375 89
imp 28376 89
all 28377
imp 28378 89
imp 22466 28379
imp 28380 89
imp 28359 28381
imp 28382 89
imp 2921 28383
imp 2818 28384
imp 3866 28385
imp 2884 28386
imp 22417 28387
all 28388
all 28389
all 28390
all 28391
spec 25065 0 25066
spec 28392 51 28393
spec 28358 5 28394
spec 28328 1 28395
spec 28297 51 28396
spec 28268 1 28397
spec 3 5 5750
mp 28238 28398 28399
mp 2520 28400 5750
mp 2469 28401 5750
mp 2520 28402 5750
* 2416 51
= 28404 1
= 28404 52
refl 28235
law 28407
subst 28406 55 1 11950 28408
subst 28405 52 1 8535 28409
mp 28236 28403 28410
mp 22407 5750 28411
intro 28412
gen 28413
mp 2564 22993 28414
intro 28415
dne 28416
gen 28417
mp 3897 28234 28418
intro 28419
spec 202 548 5750
imp 6551 6536
imp 16000 28422
imp 129 19060
imp 18297 28424
all 28425
spec 146 2521 5750
spec 28426 400 28427
spec 28423 548 28428
mp 2702 28429 5750
spec 2706 133 5750
mp 2849 28431 5750
intro 28432
mp 2708 28430 28433
mp 25019 28421 28434
intro 28435
dne 28436
intro 28437
mp 2703 5750 28438
= 2938 908
imp 20836 14979
imp 28441 89
imp 28442 89
imp 4549 28443
imp 28444 89
imp 28445 89
imp 4525 28446
imp 28447 89
imp 28448 89
imp 28440 28449
imp 28450 89
imp 28451 89
all 28452
imp 28453 89
imp 28454 89
all 28455
imp 28456 89
imp 28457 89
all 28458
imp 28459 89
spec 2842 133 5750
+ 555 400
= 28462 726
imp 26145 89
imp 20092 28464
imp 28465 89
imp 28466 89
imp 3102 28467
imp 28468 89
imp 28469 89
imp 23260 28470
imp 28471 89
imp 28472 89
imp 28463 28473
imp 28474 89
imp 28475 89
all 28476
imp 28477 89
imp 28478 89
all 28479
imp 28480 89
spec 28458 17 5750
imp 26137 89
imp 18220 28483
imp 28484 89
imp 28485 89
imp 2884 28486
imp 28487 89
imp 28488 89
imp 18398 28489
imp 28490 89
imp 28491 89
imp 18707 28492
imp 28493 89
imp 28494 89
all 28495
imp 28496 89
spec 28479 5 5750
spec 28495 1 5750
mp 2849 5750 5750
mp 2884 5750 5750
mp 2818 5750 5750
mp 2921 28502 5750
intro 28503
mp 3105 22962 28504
intro 28505
mp 3396 28501 28506
intro 28507
mp 3399 28500 28508
intro 28509
mp 3402 28499 28510
intro 28511
mp 28497 28498 28512
intro 28513
mp 28481 28482 28514
intro 28515
mp 28460 28461 28516
intro 28517
intro 28518
mp 2845 28439 28519
intro 28520
intro 28521
intro 28522
intro 28523
intro 28524
intro 28525
gen 28526
gen 28527
gen 28528
gen 28529
gen 28530
gen 28531
gen 28532
mp 3810 28420 28533
intro 28534
mp 3729 5750 22367
spec 202 5 5750
spec 5799 5 8389
mp 207 28538 5750
mp 225 28539 5750
mp 24876 28537 28540
intro 28541
dne 28542
intro 28543
mp 3792 28536 28544
intro 28545
intro 28546
gen 28547
gen 28548
mp 3798 28535 28549
intro 28550
+ 726 2521
= 190 28552
imp 28553 89
all 28554
imp 28555 89
imp 28556 3676
all 28557
all 28558
+ 548 597
s 28560
* 28561 5
s 28562
= 3696 28563
imp 28564 89
all 28565
imp 28566 89
* 1 28563
+ 28568 3694
= 17 28569
imp 28570 89
all 28571
imp 28572 89
imp 28573 89
imp 28567 28574
imp 28575 89
imp 28576 89
imp 28559 28577
imp 28578 89
imp 28579 89
imp 2430 28580
imp 28581 89
imp 28582 89
all 28583
imp 28584 89
imp 28585 89
all 28586
imp 28587 89
imp 12184 28588
all 28589
imp 3722 28590
all 28591
= 190 19096
imp 28593 89
all 28594
imp 28595 89
imp 28596 3617
all 28597
all 28598
* 10845 5
s 28600
= 5916 28601
imp 28602 89
all 28603
imp 28604 89
* 1 28601
+ 28606 1243
= 17 28607
imp 28608 89
all 28609
imp 28610 89
imp 28611 89
imp 28605 28612
imp 28613 89
imp 28614 89
imp 28599 28615
imp 28616 89
imp 28617 89
imp 2430 28618
imp 28619 89
imp 28620 89
all 28621
imp 28622 89
imp 28623 89
all 28624
imp 28625 89
imp 16429 28626
all 28627
ind 3722
= 190 20413
imp 28630 89
all 28631
imp 28632 89
imp 28633 3676
all 28634
all 28635
* 17582 5
s 28637
= 701 28638
imp 28639 89
all 28640
imp 28641 89
* 1 28638
+ 28643 133
= 17 28644
imp 28645 89
all 28646
imp 28647 89
imp 28648 89
imp 28642 28649
imp 28650 89
imp 28651 89
imp 28636 28652
imp 28653 89
imp 28654 89
imp 2430 28655
imp 28656 89
imp 28657 89
all 28658
imp 28659 89
imp 28660 89
all 28661
imp 28662 89
= 70 17
imp 2434 3676
all 28665
all 28666
imp 28667 2579
imp 28668 89
imp 28669 89
imp 2430 28670
imp 28671 89
imp 28672 89
all 28673
imp 28674 89
imp 28675 89
all 28676
imp 28677 89
imp 28678 763
spec 3589 133 5750
spec 28679 1 28680
mp 16429 28681 5750
subst 776 1 51 28682 9621
subst 28664 51 1 28683 19911
subst 20130 59 5 28684 20132
= 2719 4992
imp 28686 89
all 28687
imp 28688 89
+ 4997 400
= 17 28690
imp 28691 89
all 28692
imp 28693 89
imp 28694 89
imp 28689 28695
imp 28696 89
imp 28697 89
imp 12123 28698
imp 28699 89
imp 28700 89
imp 2430 28701
imp 28702 89
imp 28703 89
all 28704
imp 28705 89
imp 28706 89
all 28707
imp 28708 89
= 1 6237
refl 8159
law 28711
subst 28710 8159 17 8163 28712
subst 28709 17 8159 28713 5750
subst 28663 5 59 28685 28714
intro 28715
gen 28716
mp 28628 28629 28717
imp 4910 12200
all 28719
all 28720
imp 28721 4929
imp 28722 89
imp 28723 89
imp 2430 28724
imp 28725 89
imp 28726 89
all 28727
imp 28728 89
imp 28729 89
all 28730
imp 28731 89
imp 2788 12285
all 28733
all 28734
imp 28735 2807
imp 28736 89
imp 28737 89
imp 2430 28738
imp 28739 89
imp 28740 89
all 28741
imp 28742 89
imp 28743 89
all 28744
imp 28745 89
= 5 19125
imp 28747 89
imp 28746 28748
imp 28749 89
imp 28750 89
all 28751
imp 28752 89
imp 28732 28753
imp 2525 12285
all 28755
all 28756
imp 28757 2605
imp 28758 89
imp 28759 89
imp 2430 28760
imp 28761 89
imp 28762 89
all 28763
imp 28764 89
imp 28765 89
all 28766
imp 28767 89
= 5 17774
imp 28769 89
imp 16309 28770
imp 28771 89
imp 28772 89
all 28773
imp 28774 89
imp 28768 28775
all 28776
spec 3642 148 5750
spec 28777 5 28778
spec 28754 1 28779
mp 12184 28780 5750
+ 908 2697
= 190 28782
imp 28783 89
all 28784
imp 28785 89
imp 28786 12200
all 28787
all 28788
+ 5209 1
+ 555 599
s 28791
* 28792 5
s 28793
= 28790 28794
imp 28795 89
all 28796
imp 28797 89
* 1 28794
+ 28799 5208
= 17 28800
imp 28801 89
all 28802
imp 28803 89
imp 28804 89
imp 28798 28805
imp 28806 89
imp 28807 89
imp 28789 28808
imp 28809 89
imp 28810 89
imp 2430 28811
imp 28812 89
imp 28813 89
all 28814
imp 28815 89
imp 28816 89
all 28817
imp 28818 89
+ 2357 2892
= 190 28820
imp 28821 89
all 28822
imp 28823 89
imp 28824 12285
all 28825
all 28826
s 28552
* 28828 5
s 28829
= 701 28830
imp 28831 89
all 28832
imp 28833 89
* 1 28830
+ 28835 133
= 17 28836
imp 28837 89
all 28838
imp 28839 89
imp 28840 89
imp 28834 28841
imp 28842 89
imp 28843 89
imp 28827 28844
imp 28845 89
imp 28846 89
imp 2430 28847
imp 28848 89
imp 28849 89
all 28850
imp 28851 89
imp 28852 89
all 28853
imp 28854 89
* 274 400
* 1151 548
= 28857 1
* 133 10915
* 148 3558
= 28860 1153
subst 986 5 10915 5750 8857
refl 28859
law 28863
subst 28861 10915 5 28862 28864
* 1 3522
= 1 28860
= 28860 1
* 3632 400
* 18338 1
* 5 1153
= 28870 28871
spec 85 133 19145
spec 28872 400 28873
= 28857 19125
spec 19691 1 19692
refl 28856
law 28877
subst 28875 274 3632 28876 28878
= 1 28857
spec 26968 1 26969
spec 18647 400 28881
subst 28880 28856 28859 28882 28878
subst 28868 28856 28869 28879 28883
subst 28868 28869 28866 28874 28884
subst 28867 28859 28866 28885 28864
subst 28858 28869 28866 28874 28879
subst 28858 28866 28859 28886 28887
subst 28858 28859 169 28865 28888
* 27155 908
s 28890
+ 28891 1
= 28892 4992
imp 28893 89
all 28894
imp 28895 89
+ 4997 28890
= 17 28897
imp 28898 89
all 28899
imp 28900 89
imp 28901 89
imp 28896 28902
imp 28903 89
imp 28904 89
imp 12320 28905
imp 28906 89
imp 28907 89
imp 2430 28908
imp 28909 89
imp 28910 89
all 28911
imp 28912 89
imp 28913 89
all 28914
imp 28915 89
+ 148 189
= 2318 1
+ 51 1849
+ 400 319
= 1 28920
= 28920 1
+ 148 7991
+ 400 6126
= 28924 1
+ 51 154
+ 51 2317
= 28927 252
spec 10838 17 10839
refl 28926
law 28930
subst 28928 154 1849 28929 28931
spec 10869 17 10875
subst 28925 28926 28919 28932 28933
= 28920 3031
refl 28917
law 28936
subst 28935 189 7991 8173 28937
subst 28922 28923 28919 28934 28938
subst 28921 28917 28919 28939 28937
+ 1849 51
+ 133 400
+ 28942 51
= 28943 1
+ 17 6223
spec 7995 148 8001
+ 17 5125
+ 133 10841
= 28948 134
refl 28947
law 28950
subst 28949 5125 6223 10840 28951
+ 28942 1
+ 133 3031
= 28953 28954
spec 8019 148 8020
spec 28955 51 28956
subst 28944 28947 28945 28952 28957
subst 28944 28945 28919 28946 28958
s 1849
= 1 28943
+ 1849 0
s 28962
+ 28942 0
s 28964
= 28965 214
add0 1849
law 28967
refl 28963
law 28969
subst 28966 28962 1849 28968 28970
addS 1849 0
law 28972
subst 28944 28963 28960 28971 28973
refl 28941
law 28975
subst 28961 28941 28960 28974 28976
= 2318 214
refl 2336
law 28979
subst 28978 154 1849 28929 28980
subst 28918 28960 28941 28977 28981
subst 28918 28941 28919 28959 28982
subst 28918 28919 28917 28940 28983
+ 908 555
= 190 28985
imp 28986 89
all 28987
imp 28988 89
imp 28989 12200
all 28990
all 28991
s 28462
* 28993 5
s 28994
= 6335 28995
imp 28996 89
all 28997
imp 28998 89
* 1 28995
+ 29000 6333
= 17 29001
imp 29002 89
all 29003
imp 29004 89
imp 29005 89
imp 28999 29006
imp 29007 89
imp 29008 89
imp 28992 29009
imp 29010 89
imp 29011 89
imp 2430 29012
imp 29013 89
imp 29014 89
all 29015
imp 29016 89
imp 29017 89
all 29018
imp 29019 89
+ 2357 726
= 190 29021
imp 29022 89
all 29023
imp 29024 89
imp 29025 12285
all 29026
all 29027
s 2938
* 29029 5
s 29030
= 701 29031
imp 29032 89
all 29033
imp 29034 89
* 1 29031
+ 29036 133
= 17 29037
imp 29038 89
all 29039
imp 29040 89
imp 29041 89
imp 29035 29042
imp 29043 89
imp 29044 89
imp 29028 29045
imp 29046 89
imp 29047 89
imp 2430 29048
imp 29049 89
imp 29050 89
all 29051
imp 29052 89
imp 29053 89
all 29054
imp 29055 89
s 29021
= 190 29057
imp 29058 89
all 29059
imp 29060 89
imp 29061 12285
all 29062
all 29063
s 21824
+ 29065 1
s 29029
* 29067 5
s 29068
= 29066 29069
imp 29070 89
all 29071
imp 29072 89
* 1 29069
+ 29074 21824
= 17 29075
imp 29076 89
all 29077
imp 29078 89
imp 29079 89
imp 29073 29080
imp 29081 89
imp 29082 89
imp 29064 29083
imp 29084 89
imp 29085 89
imp 2430 29086
imp 29087 89
imp 29088 89
all 29089
imp 29090 89
imp 29091 89
all 29092
imp 29093 89
imp 29056 29094
imp 2525 12500
all 29096
all 29097
* 133 2357
s 29099
+ 29100 1
= 29101 2534
imp 29102 89
all 29103
imp 29104 89
+ 2539 29099
= 17 29106
imp 29107 89
all 29108
imp 29109 89
imp 29110 89
imp 29105 29111
imp 29112 89
imp 29113 89
imp 29098 29114
imp 29115 89
imp 29116 89
imp 2430 29117
imp 29118 89
imp 29119 89
all 29120
imp 29121 89
imp 29122 89
all 29123
imp 29124 89
imp 12514 29125
all 29126
spec 3551 400 5750
spec 29127 154 29128
spec 29095 274 29129
s 17601
+ 29131 1
= 29132 29031
imp 29133 89
all 29134
imp 29135 89
+ 29036 17601
= 17 29137
imp 29138 89
all 29139
imp 29140 89
imp 29141 89
imp 29136 29142
imp 29143 89
imp 29144 89
imp 29028 29145
imp 29146 89
imp 29147 89
imp 2430 29148
imp 29149 89
imp 29150 89
all 29151
imp 29152 89
imp 29153 89
all 29154
imp 29155 89
imp 28746 29156
spec 29157 1 5750
mp 12214 29158 5750
mp 29020 29130 29159
subst 28916 2336 28917 28984 29160
subst 28855 28856 169 28889 29161
intro 29162
mp 12215 5750 5750
intro 29164
intro 29165
mp 12217 5750 29166
intro 29167
dne 29168
mp 12215 29163 29169
intro 29170
mp 12214 5750 5750
intro 29172
intro 29173
mp 12217 5750 29174
intro 29175
dne 29176
mp 12214 29171 29177
intro 29178
mp 12218 29179 5750
mp 28819 5750 29180
intro 29181
gen 29182
mp 12220 28781 29183
intro 29184
dne 29185
intro 29186
gen 29187
intro 29188
gen 29189
mp 28592 28718 29190
intro 29191
gen 29192
gen 29193
gen 29194
mp 3727 28551 29195
intro 29196
= 598 4915
imp 29198 89
all 29199
imp 29200 89
+ 4920 148
= 17 29202
imp 29203 89
all 29204
imp 29205 89
imp 29206 89
imp 29201 29207
imp 29208 89
imp 29209 89
imp 4913 29210
imp 29211 89
imp 29212 89
imp 2430 29213
imp 29214 89
imp 29215 89
all 29216
imp 29217 89
imp 29218 89
all 29219
imp 29220 89
imp 4940 125
imp 29221 29222
all 29223
all 29224
imp 3658 29225
all 29226
imp 12104 3855
imp 29228 89
imp 29229 89
imp 2430 29230
imp 29231 89
imp 29232 89
all 29233
imp 29234 89
imp 29235 89
all 29236
imp 29237 89
imp 12115 125
imp 29238 29239
all 29240
all 29241
ind 3658
spec 16430 5 16431
mp 29238 29244 5750
subst 1259 51 1 16434 29245
intro 29246
intro 29247
gen 29248
gen 29249
mp 29242 29243 29250
= 17 6195
imp 29252 89
imp 12162 29253
imp 29254 89
imp 29255 89
all 29256
imp 16268 12216
imp 29258 89
imp 29259 89
all 29260
imp 29261 89
imp 18028 29262
imp 18122 2605
imp 29264 89
imp 29265 89
imp 2430 29266
imp 29267 89
imp 29268 89
all 29269
imp 29270 89
imp 29271 89
all 29272
imp 29273 89
imp 18083 28748
imp 29275 89
imp 29276 89
all 29277
imp 29278 89
imp 29274 29279
all 29280
spec 3642 133 5750
spec 29281 17 29282
spec 29263 5 29283
mp 29221 29284 5750
= 17 10915
imp 29286 89
imp 16268 29287
imp 29288 89
imp 29289 89
all 29290
imp 12445 28748
imp 29292 89
imp 29293 89
all 29294
imp 29295 89
imp 18055 29296
spec 28777 133 28778
spec 29297 5 29298
mp 18017 29299 5750
= 17771 1
mp 29286 5750 5750
intro 29302
intro 29303
mp 29288 5750 29304
intro 29305
dne 29306
subst 1032 17 10915 29307 8852
= 17771 19125
imp 12407 3754
imp 29310 89
imp 29311 89
imp 2430 29312
imp 29313 89
imp 29314 89
all 29315
imp 29316 89
imp 29317 89
all 29318
imp 29319 89
imp 12445 1259
imp 17704 29321
imp 17718 3213
imp 29323 89
imp 29324 89
imp 2430 29325
imp 29326 89
imp 29327 89
all 29328
imp 29329 89
imp 29330 89
all 29331
imp 29332 89
imp 17729 125
imp 29333 29334
all 29335
spec 29336 5 5750
spec 29322 1 29337
= 133 3458
imp 29339 89
imp 29320 29340
mp 29320 5750 5750
intro 29342
intro 29343
mp 29341 5750 29344
intro 29345
dne 29346
mp 29320 29338 29347
mp 16268 5750 5750
intro 29349
intro 29350
mp 29288 5750 29351
intro 29352
dne 29353
mp 16268 29348 29354
refl 3458
law 29356
subst 29309 5 1 29355 29357
subst 29301 10915 17 29308 29358
mp 29339 5750 5750
intro 29360
intro 29361
mp 29341 5750 29362
intro 29363
dne 29364
subst 7675 3458 17 29359 29365
mp 24375 5750 29366
intro 29367
gen 29368
mp 29291 29300 29369
intro 29370
dne 29371
mp 37 5750 29372
intro 29373
gen 29374
mp 29257 29285 29375
intro 29376
dne 29377
intro 29378
intro 29379
gen 29380
gen 29381
intro 29382
gen 29383
mp 29227 29251 29384
gen 29385
mp 3660 29197 29386
intro 29387
imp 29257 89
= 133 10915
imp 29390 89
imp 16268 29391
imp 29392 89
imp 29393 89
all 29394
imp 29395 89
s 25940
= 7 29397
imp 29398 89
all 29399
imp 29400 89
* 1 29397
+ 29402 5
= 133 29403
imp 29404 89
all 29405
imp 29406 89
imp 29407 89
imp 29401 29408
imp 29409 89
imp 29410 89
all 29411
= 400 354
imp 29413 89
all 29414
imp 29415 89
imp 29416 89
imp 343 29417
imp 29418 89
imp 29419 89
all 29420
imp 29421 89
all 29422
spec 371 5 5750
spec 29423 1 29424
spec 369 133 29425
= 148 19125
imp 29427 89
imp 12445 29428
imp 29429 89
imp 29430 89
all 29431
imp 29432 89
spec 29431 1 5750
= 148 2423
imp 29435 89
all 29436
imp 29437 89
imp 29438 89
imp 2421 29439
imp 29440 89
= 548 354
imp 29442 89
all 29443
imp 29444 89
imp 29445 89
imp 343 29446
imp 29447 89
= 548 3668
imp 29449 89
all 29450
imp 29451 89
imp 29452 89
imp 3667 29453
imp 29454 89
imp 29448 29455
imp 2788 29456
all 29457
all 29458
= 190 2793
imp 29460 89
all 29461
imp 29462 89
+ 2798 17
= 148 29464
imp 29465 89
all 29466
imp 29467 89
imp 29468 89
imp 29463 29469
imp 29470 89
imp 29471 89
imp 29459 29472
imp 29473 89
imp 29474 89
imp 29441 29475
imp 29476 89
imp 29477 89
all 29478
imp 29479 89
spec 16266 17 5750
* 2438 148
s 29482
= 3604 29483
imp 29484 89
all 29485
imp 29486 89
* 1 29483
+ 29488 3602
= 400 29489
imp 29490 89
all 29491
imp 29492 89
imp 29493 89
imp 29487 29494
imp 29495 89
imp 2495 29496
imp 2620 29497
all 29498
all 29499
imp 29500 29411
imp 29501 89
imp 29502 89
imp 5625 29503
imp 29504 89
spec 29478 5 5750
mp 5625 5750 5750
= 7 420
imp 29508 89
all 29509
imp 29510 89
+ 5660 5
= 548 29512
imp 29513 89
all 29514
imp 29515 89
imp 29516 89
imp 29511 29517
imp 29518 89
= 3663 5670
imp 29520 89
all 29521
imp 29522 89
+ 5675 3661
= 548 29524
imp 29525 89
all 29526
imp 29527 89
imp 29528 89
imp 29523 29529
imp 29530 89
imp 29519 29531
imp 13549 29532
* 2438 548
s 29534
= 12187 29535
imp 29536 89
all 29537
imp 29538 89
* 1 29535
+ 29540 12185
= 555 29541
imp 29542 89
all 29543
imp 29544 89
imp 29545 89
imp 29539 29546
imp 29547 89
imp 564 29548
imp 6405 29549
all 29550
spec 29551 5 5750
spec 29533 1 29552
imp 7575 5797
imp 2284 29554
spec 8387 548 8388
spec 29555 2521 29556
mp 2620 29557 5750
spec 123 548 5750
mp 10314 29558 29559
mp 4910 29553 29560
mp 2495 29561 5750
intro 29562
intro 29563
gen 29564
gen 29565
mp 29500 5750 29566
mp 29410 29567 5750
intro 29568
mp 29502 29507 29569
intro 29570
mp 29505 29506 29571
intro 29572
mp 29480 29481 29573
intro 29574
mp 16268 5750 29575
* 4041 17
s 29577
= 3560 29578
imp 29579 89
all 29580
imp 29581 89
* 1 29578
+ 29583 3558
= 133 29584
imp 29585 89
all 29586
imp 29587 89
imp 29588 89
imp 29582 29589
imp 29590 89
= 598 29578
imp 29592 89
all 29593
imp 29594 89
+ 29583 148
= 133 29596
imp 29597 89
all 29598
imp 29599 89
imp 29600 89
imp 29595 29601
imp 29602 89
* 6374 133
s 29604
= 2719 29605
imp 29606 89
all 29607
imp 29608 89
* 1 29605
+ 29610 400
= 148 29611
imp 29612 89
all 29613
imp 29614 89
imp 29615 89
imp 29609 29616
imp 29617 89
= 7 29605
imp 29619 89
all 29620
imp 29621 89
+ 29610 5
= 148 29623
imp 29624 89
all 29625
imp 29626 89
imp 29627 89
imp 29622 29628
imp 29629 89
imp 29630 7675
imp 29618 29631
* 6409 148
s 29633
= 190 29634
imp 29635 89
all 29636
imp 29637 89
* 1 29634
+ 29639 17
= 400 29640
imp 29641 89
all 29642
imp 29643 89
imp 29644 89
imp 29638 29645
imp 29646 89
= 7 29634
imp 29648 89
all 29649
imp 29650 89
+ 29639 5
= 400 29652
imp 29653 89
all 29654
imp 29655 89
imp 29656 89
imp 29651 29657
imp 29658 89
imp 29659 125
imp 29647 29660
all 29661
imp 29519 125
imp 5668 29663
all 29664
all 29665
= 555 498
imp 29667 89
all 29668
imp 29669 89
imp 29670 89
imp 496 29671
imp 29672 89
= 555 653
imp 29674 89
all 29675
imp 29676 89
imp 29677 89
imp 652 29678
imp 29679 89
imp 29680 125
imp 29673 29681
all 29682
all 29683
all 29684
spec 666 17 5750
spec 29685 5 29686
spec 29666 597 29687
spec 29662 133 29688
spec 29632 10915 29689
mp 29603 29690 5750
s 25942
= 7 29692
imp 29693 89
all 29694
imp 29695 89
* 1 29692
+ 29697 5
= 148 29698
imp 29699 89
all 29700
imp 29701 89
imp 29702 89
imp 29696 29703
imp 29704 89
= 3491 29605
imp 29706 89
all 29707
imp 29708 89
+ 29610 3489
= 148 29710
imp 29711 89
all 29712
imp 29713 89
imp 29714 89
imp 29709 29715
imp 29716 89
imp 29705 29717
imp 7473 29718
imp 4910 29497
all 29720
spec 29721 148 5750
spec 29719 1 29722
spec 107 597 5750
mp 7462 29723 29724
mp 29410 29725 5750
mp 29591 29691 29726
mp 29390 29576 29727
intro 29728
mp 29393 29434 29729
intro 29730
mp 29433 5750 29731
intro 29732
gen 29733
mp 29412 29426 29734
intro 29735
dne 29736
intro 29737
mp 2604 5750 5750
intro 29739
intro 29740
mp 3591 5750 29741
intro 29742
dne 29743
mp 2604 29738 29744
intro 29745
mp 3521 5750 5750
intro 29747
intro 29748
mp 3591 5750 29749
intro 29750
dne 29751
mp 3521 29746 29752
intro 29753
mp 3592 5750 5750
intro 29755
intro 29756
mp 3594 5750 29757
intro 29758
dne 29759
mp 3592 29754 29760
intro 29761
mp 2430 5750 5750
intro 29763
intro 29764
mp 3594 5750 29765
intro 29766
dne 29767
mp 2430 29762 29768
intro 29769
mp 3595 29770 5750
mp 29396 5750 29771
intro 29772
gen 29773
mp 3597 5750 29774
intro 29775
dne 29776
mp 29389 5750 29777
intro 29778
gen 29779
mp 3600 5750 29780
intro 29781
dne 29782
intro 29783
gen 29784
gen 29785
gen 29786
mp 3643 29388 29787
intro 29788
= 598 5612
imp 29790 89
all 29791
imp 29792 89
+ 5617 148
= 133 29794
imp 29795 89
all 29796
imp 29797 89
imp 29798 89
imp 29793 29799
imp 29800 89
= 7 5612
imp 29802 89
all 29803
imp 29804 89
+ 5617 5
= 133 29806
imp 29807 89
all 29808
imp 29809 89
imp 29810 89
imp 29805 29811
imp 29812 89
imp 29813 15029
imp 29801 29814
= 190 787
imp 29816 89
all 29817
imp 29818 89
+ 792 17
= 148 29820
imp 29821 89
all 29822
imp 29823 89
imp 29824 89
imp 29819 29825
imp 29826 89
= 7 787
imp 29828 89
all 29829
imp 29830 89
+ 792 5
= 148 29832
imp 29833 89
all 29834
imp 29835 89
imp 29836 89
imp 29831 29837
imp 29838 89
imp 29839 125
imp 29827 29840
all 29841
= 548 498
imp 29843 89
all 29844
imp 29845 89
imp 29846 89
imp 496 29847
imp 29848 89
= 548 653
imp 29850 89
all 29851
imp 29852 89
imp 29853 89
imp 652 29854
imp 29855 89
imp 29856 125
imp 29849 29857
all 29858
all 29859
all 29860
spec 666 5 5750
spec 29861 1 29862
spec 664 0 29863
spec 29842 17 29864
spec 29815 51 29865
mp 2578 29866 5750
mp 2430 29867 5750
intro 29868
mp 2578 5750 5750
intro 29870
intro 29871
mp 3577 5750 29872
intro 29873
dne 29874
mp 2578 29869 29875
intro 29876
mp 3576 5750 5750
intro 29878
intro 29879
mp 3577 5750 29880
intro 29881
dne 29882
mp 3576 29877 29883
intro 29884
mp 3578 5750 5750
intro 29886
intro 29887
mp 3580 5750 29888
intro 29889
dne 29890
mp 3578 29885 29891
intro 29892
mp 3580 5750 29765
intro 29894
dne 29895
mp 2430 29893 29896
intro 29897
mp 3581 29898 5750
mp 1803 5750 29899
intro 29900
gen 29901
mp 3583 5750 29902
intro 29903
dne 29904
mp 1663 5750 29905
intro 29906
gen 29907
mp 3586 5750 29908
intro 29909
dne 29910
intro 29911
gen 29912
gen 29913
mp 3590 29789 29914
intro 29915
imp 3601 89
all 29917
imp 29918 89
imp 3555 29919
all 29920
imp 3587 89
all 29922
imp 29923 89
ind 3555
spec 29922 51 5750
mp 3487 29926 11978
intro 29927
mp 29924 29925 29928
imp 4940 89
all 29930
imp 29931 89
spec 29930 2388 5750
s 20201
+ 29934 1
= 29935 4915
imp 29936 89
all 29937
imp 29938 89
+ 4920 20201
= 17 29940
imp 29941 89
all 29942
imp 29943 89
imp 29944 89
imp 29939 29945
imp 29946 89
imp 29947 89
imp 4913 29948
imp 29949 89
imp 29950 89
imp 2430 29951
imp 29952 89
imp 29953 89
all 29954
imp 29955 89
imp 29956 89
all 29957
imp 29958 89
imp 3631 29959
= 18094 2534
imp 29961 89
all 29962
imp 29963 89
+ 2539 17859
= 17 29965
imp 29966 89
all 29967
imp 29968 89
imp 29969 89
imp 29964 29970
imp 29971 89
imp 29972 89
imp 12173 29973
imp 29974 89
imp 29975 89
imp 2430 29976
imp 29977 89
imp 29978 89
all 29979
imp 29980 89
imp 29981 89
all 29982
imp 29983 89
imp 3690 29984
all 29985
spec 3551 17 5750
spec 29986 5 29987
spec 29960 1 29988
mp 3518 29989 5750
mp 3548 29933 29990
intro 29991
mp 29932 5750 29992
intro 29993
gen 29994
mp 3554 5750 29995
intro 29996
dne 29997
intro 29998
gen 29999
mp 29921 29929 30000
gen 30001
mp 3557 29916 30002
intro 30003
s 20180
+ 30005 1
= 30006 6376
imp 30007 89
all 30008
imp 30009 89
+ 6381 20180
= 17 30011
imp 30012 89
all 30013
imp 30014 89
imp 30015 89
imp 30010 30016
imp 30017 89
imp 30018 89
imp 18006 30019
imp 30020 89
imp 30021 89
imp 2430 30022
imp 30023 89
imp 30024 89
all 30025
imp 30026 89
imp 30027 89
all 30028
imp 30029 89
imp 878 361
imp 6370 30031
all 30032
all 30033
imp 30034 89
imp 30018 30035
imp 30036 89
imp 30037 89
all 30038
imp 30039 89
imp 30040 89
all 30041
imp 564 361
imp 6405 30043
all 30044
all 30045
imp 30046 89
imp 6424 30047
imp 30048 89
imp 30049 89
all 30050
imp 30051 89
imp 30052 89
all 30053
imp 30054 89
= 908 728
imp 30056 89
all 30057
imp 30058 89
imp 30059 89
imp 725 30060
imp 30061 89
imp 30062 361
imp 719 30063
all 30064
all 30065
imp 30066 89
imp 715 30067
imp 30068 89
imp 30069 89
all 30070
imp 30071 89
imp 30072 89
all 30073
imp 30074 89
all 30075
all 30076
spec 751 5 5750
spec 30077 1 30078
spec 749 319 30079
spec 30055 1379 30080
s 20189
+ 30082 1
= 30083 6411
imp 30084 89
all 30085
imp 30086 89
+ 6416 20189
= 17 30088
imp 30089 89
all 30090
imp 30091 89
imp 30092 89
imp 30087 30093
imp 30094 89
imp 30095 89
imp 18033 30096
imp 30097 89
imp 30098 89
imp 2430 30099
imp 30100 89
imp 30101 89
all 30102
imp 30103 89
imp 30104 89
all 30105
imp 30106 89
s 21942
+ 30108 1
= 30109 7261
imp 30110 89
all 30111
imp 30112 89
+ 7266 21942
= 17 30114
imp 30115 89
all 30116
imp 30117 89
imp 30118 89
imp 30113 30119
imp 30120 89
imp 30121 89
imp 17783 30122
imp 30123 89
imp 30124 89
imp 2430 30125
imp 30126 89
imp 30127 89
all 30128
imp 30129 89
imp 30130 89
all 30131
imp 30132 89
= 133 2423
imp 30134 89
all 30135
imp 30136 89
imp 30137 89
imp 2421 30138
imp 30139 89
= 400 12192
imp 30141 89
all 30142
imp 30143 89
imp 30144 89
imp 12191 30145
imp 30146 89
imp 29419 30147
imp 6405 30148
all 30149
all 30150
= 133 30088
imp 30152 89
all 30153
imp 30154 89
imp 30155 89
imp 30087 30156
imp 30157 89
imp 30158 89
imp 30151 30159
imp 30160 89
imp 30161 89
imp 30140 30162
imp 30163 89
imp 30164 89
all 30165
imp 30166 89
spec 30131 5 5750
spec 30165 1 5750
= 252 2521
imp 30170 89
all 30171
imp 30172 89
= 252 2697
imp 30174 89
all 30175
imp 30176 89
= 7 1512
imp 30178 89
all 30179
imp 30180 89
+ 1517 5
= 400 30182
imp 30183 89
all 30184
imp 30185 89
imp 30186 89
imp 30181 30187
imp 30188 89
imp 30189 29813
imp 30177 30190
spec 30033 0 5750
spec 30191 51 30192
spec 256 400 5750
mp 30173 30193 30194
mp 800 30195 5750
mp 2430 5750 30196
= 5 555
imp 30198 89
* 2438 400
s 30200
= 3663 30201
imp 30202 89
all 30203
imp 30204 89
* 1 30201
+ 30206 3661
= 548 30207
imp 30208 89
all 30209
imp 30210 89
imp 30211 89
imp 30205 30212
imp 30213 89
= 24269 2892
imp 30215 89
all 30216
imp 30217 89
= 1645 2857
imp 30219 89
all 30220
imp 30221 89
* 820 148
s 30223
= 7 30224
imp 30225 89
all 30226
imp 30227 89
* 1 30224
+ 30229 5
= 400 30230
imp 30231 89
all 30232
imp 30233 89
imp 30234 89
imp 30228 30235
imp 30236 89
imp 835 30237
imp 30222 30238
imp 735 878
imp 7255 30240
all 30241
spec 30242 6 5750
spec 30239 20227 30243
= 1645 6
imp 30245 89
all 30246
imp 30247 89
imp 5797 30248
spec 196 6 5750
spec 30249 555 30250
mp 2788 30251 5750
mp 30218 30244 30252
= 701 908
imp 30254 89
all 30255
imp 30256 89
= 7 806
imp 30258 89
all 30259
imp 30260 89
+ 811 5
= 555 30262
imp 30263 89
all 30264
imp 30265 89
imp 30266 89
imp 30261 30267
imp 30268 89
= 12187 822
imp 30270 89
all 30271
imp 30272 89
+ 827 12185
= 555 30274
imp 30275 89
all 30276
imp 30277 89
imp 30278 89
imp 30273 30279
imp 30280 89
imp 30269 30281
imp 30257 30282
* 2438 555
s 30284
= 12272 30285
imp 30286 89
all 30287
imp 30288 89
* 1 30285
+ 30290 12270
= 726 30291
imp 30292 89
all 30293
imp 30294 89
imp 30295 89
imp 30289 30296
imp 30297 89
imp 735 30298
imp 2888 30299
all 30300
spec 30301 5 5750
spec 30283 1 30302
mp 2788 30303 5750
all 30242
imp 4251 2485
all 30306
all 30307
= 701 2857
imp 30309 89
all 30310
imp 30311 89
imp 660 30269
imp 30312 30313
imp 30308 30314
imp 5852 735
imp 3985 30316
all 30317
all 30318
imp 878 735
imp 7255 30320
imp 30319 30321
all 30322
imp 7723 2484
imp 547 30324
all 30325
all 30326
imp 564 2484
imp 1910 30328
imp 30327 30329
all 30330
all 30331
* 189 2285
s 30333
= 7 30334
imp 30335 89
all 30336
imp 30337 89
* 1 30334
+ 30339 5
= 2292 30340
imp 30341 89
all 30342
imp 30343 89
imp 30344 89
imp 30338 30345
imp 30346 89
= 2357 557
imp 30348 89
all 30349
imp 30350 89
imp 30351 89
imp 554 30352
imp 30353 89
imp 30347 30354
imp 547 30355
all 30356
all 30357
= 726 679
imp 30359 89
all 30360
imp 30361 89
imp 30362 89
imp 677 30363
imp 30364 89
imp 30365 5852
imp 1910 30366
imp 30358 30367
all 30368
all 30369
all 30370
* 189 2292
s 30372
= 7 30373
imp 30374 89
all 30375
imp 30376 89
* 1 30373
+ 30378 5
= 2720 30379
imp 30380 89
all 30381
imp 30382 89
imp 30383 89
imp 30377 30384
imp 30385 89
imp 30386 564
imp 547 30387
all 30388
all 30389
imp 2495 7723
imp 1910 30391
imp 30390 30392
all 30393
all 30394
all 30395
all 30396
= 2749 2477
imp 30398 89
all 30399
imp 30400 89
imp 30401 89
imp 2475 30402
imp 30403 89
imp 30404 564
imp 547 30405
all 30406
all 30407
= 2292 557
imp 30409 89
all 30410
imp 30411 89
imp 30412 89
imp 554 30413
imp 30414 89
imp 2495 30415
imp 1910 30416
imp 30408 30417
all 30418
all 30419
all 30420
all 30421
all 30422
spec 2504 400 5750
spec 30423 148 30424
spec 30397 133 30425
spec 30371 17 30426
spec 30332 2697 30427
spec 30323 5 30428
spec 30315 1 30429
mp 30305 30430 5750
mp 6370 30431 5750
mp 361 30432 5750
mp 878 30304 30433
mp 30214 30253 30434
intro 30435
imp 1260 5797
imp 142 30437
spec 231 5 5750
spec 30438 555 30439
spec 9806 555 9807
mp 6370 30441 5750
mp 16572 30440 30442
mp 30199 30443 5750
mp 2788 30436 30444
mp 3675 5750 30445
intro 30446
* 17 2357
s 30448
+ 30449 1
s 6
* 30451 148
s 30452
= 30450 30453
imp 30454 89
all 30455
imp 30456 89
* 1 30453
+ 30458 30448
= 400 30459
imp 30460 89
all 30461
imp 30462 89
imp 30463 89
imp 30457 30464
imp 30465 89
subst 986 5 555 5750 8857
* 4255 148
s 30468
= 12187 30469
imp 30470 89
all 30471
imp 30472 89
* 1 30469
+ 30474 12185
= 400 30475
imp 30476 89
all 30477
imp 30478 89
imp 30479 89
imp 30473 30480
imp 30481 89
= 7 25395
imp 30483 89
all 30484
imp 30485 89
* 1 25395
+ 30487 5
= 148 30488
imp 30489 89
all 30490
imp 30491 89
imp 30492 89
imp 30486 30493
imp 30494 89
= 2698 25395
imp 30496 89
all 30497
imp 30498 89
+ 30487 555
= 148 30500
imp 30501 89
all 30502
imp 30503 89
imp 30504 89
imp 30499 30505
imp 30506 89
= 5968 25421
imp 30508 89
all 30509
imp 30510 89
* 1 25421
+ 30512 726
= 400 30513
imp 30514 89
all 30515
imp 30516 89
imp 30517 89
imp 30511 30518
imp 30519 89
= 7 25421
imp 30521 89
all 30522
imp 30523 89
+ 30512 5
= 400 30525
imp 30526 89
all 30527
imp 30528 89
imp 30529 89
imp 30524 30530
imp 30531 89
imp 30532 7515
imp 30520 30533
= 190 20603
imp 30535 89
all 30536
imp 30537 89
* 1 20603
+ 30539 17
= 548 30540
imp 30541 89
all 30542
imp 30543 89
imp 30544 89
imp 30538 30545
imp 30546 89
= 7 20603
imp 30548 89
all 30549
imp 30550 89
+ 30539 5
= 548 30552
imp 30553 89
all 30554
imp 30555 89
imp 30556 89
imp 30551 30557
imp 30558 89
imp 30559 125
imp 30547 30560
all 30561
imp 30269 125
imp 819 30563
all 30564
all 30565
= 726 498
imp 30567 89
all 30568
imp 30569 89
imp 30570 89
imp 496 30571
imp 30572 89
= 726 653
imp 30574 89
all 30575
imp 30576 89
imp 30577 89
imp 652 30578
imp 30579 89
imp 30580 125
imp 30573 30581
all 30582
all 30583
all 30584
spec 666 133 5750
spec 30585 17 30586
spec 30566 555 30587
spec 30562 548 30588
spec 30534 1 30589
* 2892 400
s 30591
= 2698 30592
imp 30593 89
all 30594
imp 30595 89
* 1 30592
+ 30597 555
= 548 30598
imp 30599 89
all 30600
imp 30601 89
imp 30602 89
imp 30596 30603
imp 30604 89
= 5968 2892
imp 30606 89
all 30607
imp 30608 89
= 10664 2857
imp 30610 89
all 30611
imp 30612 89
* 2857 548
s 30614
= 7 30615
imp 30616 89
all 30617
imp 30618 89
* 1 30615
+ 30620 5
= 555 30621
imp 30622 89
all 30623
imp 30624 89
imp 30625 89
imp 30619 30626
imp 30627 89
imp 30628 30532
imp 30613 30629
spec 30242 555 5750
spec 30630 548 30631
spec 107 2697 5750
mp 30609 30632 30633
mp 30605 30634 5750
mp 30507 30590 30635
= 190 461
imp 30637 89
all 30638
imp 30639 89
* 1 461
+ 30641 17
= 400 30642
imp 30643 89
all 30644
imp 30645 89
imp 30646 89
imp 30640 30647
imp 30648 89
subst 30649 5 555 5750 5750
mp 30495 30636 30650
subst 30482 548 1 30651 5750
subst 30466 555 5 30467 30652
mp 3675 5750 30653
intro 30654
mp 30199 30447 30655
intro 30656
dne 30657
intro 30658
intro 30659
gen 30660
gen 30661
mp 18006 5750 30662
mp 30018 30663 5750
intro 30664
mp 30021 30197 30665
intro 30666
mp 30024 30169 30667
intro 30668
mp 30167 30168 30669
intro 30670
intro 30671
mp 30034 5750 5750
intro 30673
intro 30674
mp 30036 5750 30675
intro 30676
dne 30677
mp 30034 30672 30678
intro 30679
mp 30018 5750 5750
intro 30681
intro 30682
mp 30036 5750 30683
intro 30684
dne 30685
mp 30018 30680 30686
intro 30687
mp 30037 30688 5750
mp 30133 5750 30689
intro 30690
gen 30691
mp 30039 5750 30692
intro 30693
dne 30694
mp 30107 5750 30695
intro 30696
gen 30697
mp 30042 30081 30698
intro 30699
dne 30700
intro 30701
mp 715 5750 5750
intro 30703
intro 30704
mp 3508 5750 30705
intro 30706
dne 30707
mp 715 30702 30708
intro 30709
mp 3507 5750 5750
intro 30711
intro 30712
mp 3508 5750 30713
intro 30714
dne 30715
mp 3507 30710 30716
intro 30717
mp 3509 5750 5750
intro 30719
intro 30720
mp 3511 5750 30721
intro 30722
dne 30723
mp 3509 30718 30724
intro 30725
mp 3511 5750 29765
intro 30727
dne 30728
mp 2430 30726 30729
intro 30730
mp 3512 30731 5750
mp 30030 5750 30732
intro 30733
gen 30734
mp 3514 5750 30735
intro 30736
dne 30737
mp 18003 5750 30738
intro 30739
gen 30740
mp 3517 5750 30741
intro 30742
dne 30743
intro 30744
gen 30745
gen 30746
gen 30747
mp 3552 30004 30748
intro 30749
= 51 2423
imp 30751 89
all 30752
imp 30753 89
imp 30754 89
imp 2421 30755
imp 30756 89
= 51 354
imp 30758 89
all 30759
imp 30760 89
imp 30761 89
imp 343 30762
imp 30763 89
s 18338
+ 30765 1
= 30766 2440
imp 30767 89
all 30768
imp 30769 89
+ 2445 18338
= 51 30771
imp 30772 89
all 30773
imp 30774 89
imp 30775 89
imp 30770 30776
imp 30777 89
imp 30764 30778
imp 2434 30779
all 30780
all 30781
imp 30757 89
imp 30782 30783
imp 30784 89
imp 30785 89
imp 30757 30786
imp 30787 89
imp 30788 89
all 30789
imp 30790 89
spec 3485 51 5750
s 1601
= 754 30793
imp 30794 89
all 30795
imp 30796 89
* 1 30793
+ 30798 51
= 51 30799
imp 30800 89
all 30801
imp 30802 89
imp 30803 89
imp 30797 30804
imp 30805 89
* 189 51
s 30807
= 7 30808
imp 30809 89
all 30810
imp 30811 89
* 1 30808
+ 30813 5
= 51 30814
imp 30815 89
all 30816
imp 30817 89
imp 30818 89
imp 30812 30819
imp 30820 89
s 4941
+ 30822 1
* 2438 51
s 30824
= 30823 30825
imp 30826 89
all 30827
imp 30828 89
* 1 30825
+ 30830 4941
= 51 30831
imp 30832 89
all 30833
imp 30834 89
imp 30835 89
imp 30829 30836
imp 30837 89
imp 30821 30838
imp 2434 30839
all 30840
all 30841
imp 30806 89
imp 30842 30843
imp 30844 89
imp 30845 89
imp 30806 30846
imp 30847 89
spec 30789 51 5750
+ 753 0
= 30850 30793
spec 30795 0 5750
= 30850 1
= 1 30793
= 30793 1
= 30793 214
refl 30793
law 30857
subst 30856 1601 51 8125 30858
subst 30855 753 6163 6212 30859
subst 30854 30793 6163 30860 30858
= 30850 22348
refl 30850
law 30863
subst 30862 753 6163 6212 30864
subst 30853 8648 6163 8652 30865
subst 30853 6163 30793 30861 30866
mp 30851 30852 30867
intro 30868
mp 30797 5750 30869
* 0 30793
+ 30871 51
= 51 30872
spec 30801 0 5750
= 1 30872
= 30872 1
= 30872 6160
= 30871 1
* 0 6163
spec 49 6163 5750
= 30871 48
refl 30871
law 30882
subst 30881 30793 6163 30860 30883
subst 30878 30879 0 30880 30884
refl 30872
law 30886
subst 30877 30871 0 30885 30887
subst 30876 7519 51 7520 30888
subst 30875 30872 51 30889 30887
mp 30873 30874 30890
intro 30891
mp 30803 30870 30892
intro 30893
mp 30806 5750 30894
imp 112 5797
imp 22411 30896
spec 8387 0 8388
spec 30897 5 30898
mp 2434 30899 5750
spec 112 5 5750
mp 22385 30900 30901
mp 24876 28537 30902
intro 30903
dne 30904
intro 30905
intro 30906
gen 30907
gen 30908
mp 30842 5750 30909
mp 30806 30910 30894
intro 30911
mp 30845 30895 30912
intro 30913
mp 30848 30849 30914
intro 30915
mp 30791 30792 30916
intro 30917
gen 30918
mp 3488 30750 30919
intro 30920
imp 1823 212
+ 2090 1
= 30923 17
imp 30924 89
imp 1832 30925
imp 30926 89
imp 30927 89
all 30928
imp 30929 89
imp 1828 30930
imp 30931 89
imp 30922 30932
imp 30933 89
imp 30934 89
all 30935
spec 1241 1 5750
spec 1240 753 30937
= 17 1584
imp 30939 89
= 17 1805
imp 30940 30941
imp 30942 89
all 30943
imp 30944 89
imp 1823 986
= 1833 133
imp 30947 89
all 30948
imp 30949 89
imp 30950 89
imp 1832 30951
imp 30952 89
imp 1828 30953
imp 30954 89
imp 30946 30955
imp 30956 89
imp 30957 89
all 30958
imp 2065 89
all 30960
imp 30961 89
spec 1068 5 5750
spec 30962 753 30963
imp 5819 89
= 17 2090
imp 30966 89
= 17 2091
imp 30967 30968
spec 5818 5 5750
+ 5626 1
= 30971 7690
subst 776 1 51 5750 9621
refl 2091
law 30974
subst 30972 51 1 30973 30975
+ 5626 5
= 1 30977
imp 1823 1051
= 30971 133
imp 30980 89
imp 1832 30981
imp 30982 89
imp 30983 89
all 30984
imp 30985 89
imp 1828 30986
imp 30987 89
imp 30979 30988
imp 30989 89
imp 1823 1031
+ 5316 1
= 30992 148
imp 30993 89
imp 1832 30994
imp 30995 89
imp 30996 89
all 30997
imp 30998 89
imp 1828 30999
imp 31000 89
imp 30991 31001
imp 31002 89
imp 1823 1032
= 1833 148
imp 31005 89
all 31006
imp 31007 89
imp 31008 89
imp 1832 31009
imp 31010 89
imp 1828 31011
imp 31012 89
imp 31004 31013
imp 31014 89
imp 31015 30980
imp 31003 31016
= 30971 400
imp 31018 89
imp 1832 31019
imp 31020 89
imp 31021 89
all 31022
imp 31023 89
imp 1828 31024
imp 31025 89
imp 30979 31026
imp 31027 89
imp 1823 7669
= 1833 400
imp 31030 89
all 31031
imp 31032 89
imp 31033 89
imp 1832 31034
imp 31035 89
imp 1828 31036
imp 31037 89
imp 31029 31038
imp 31039 89
= 30923 148
imp 31040 31041
imp 31028 31042
all 31043
= 1216 548
imp 31045 89
imp 1215 31046
imp 31047 89
imp 31048 89
all 31049
imp 31050 89
imp 529 31051
imp 31052 89
imp 1211 31053
imp 31054 89
imp 1031 3020
= 1034 548
imp 31057 89
all 31058
imp 31059 89
imp 31060 89
imp 459 31061
imp 31062 89
imp 529 31063
imp 31064 89
imp 31056 31065
imp 31066 89
= 1017 400
imp 31067 31068
imp 31055 31069
all 31070
all 31071
spec 1282 17 5750
spec 31072 753 31073
spec 31044 5 31074
spec 31017 1 31075
mp 30990 31076 5750
mp 30957 31077 5750
refl 30923
law 31079
subst 30978 30923 17 31078 31080
subst 15029 30923 2091 30976 31081
intro 31082
imp 31015 1845
spec 1847 17 5750
spec 31084 1 31085
mp 30957 31086 5750
= 30971 5626
+ 5626 0
= 31089 1
+ 5 5
= 1 5626
= 5626 1
* 6163 5
= 8056 1
+ 2416 2416
= 8058 1
+ 5 2416
= 8060 25
refl 31098
law 31100
subst 31099 2416 5 27253 31101
+ 1 5611
= 8058 31103
refl 31096
law 31105
subst 31104 2416 5 27253 31106
subst 31097 31098 31091 31102 31107
spec 6185 5 6192
subst 31095 31096 31091 31108 31109
= 5626 2388
refl 2090
law 31112
subst 31111 753 6163 6212 31113
subst 31093 31094 31091 31110 31114
subst 31092 2090 31091 31115 31113
+ 31091 0
add0 31091
law 31118
= 31089 22348
+ 2090 0
refl 31121
law 31122
subst 31120 2090 31091 31115 31123
subst 31090 31117 31091 31119 31124
subst 31090 31091 2090 31116 31125
subst 31088 0 1 23902 31126
subst 15029 30923 2090 31127 31081
mp 30966 5750 31128
intro 31129
mp 213 31087 31130
mp 763 31083 31131
intro 31132
mp 30969 30970 31133
intro 31134
mp 30965 5750 31135
intro 31136
gen 31137
mp 30959 30964 31138
intro 31139
dne 31140
mp 30945 5750 31141
intro 31142
gen 31143
mp 30936 30938 31144
intro 31145
dne 31146
gen 31147
mp 3457 30921 31148
intro 31149
mp 2220 5750 5750
mp 2407 5750 5750
mp 3386 5750 5750
mp 3441 31153 5750
intro 31154
mp 3444 31152 31155
intro 31156
mp 3447 31151 31157
intro 31158
mp 3450 31150 31159
intro 31160
= 70 0
imp 31162 89
imp 213 10003
imp 3134 31164
spec 951 133 5750
spec 31165 70 31166
= 2161 548
imp 31168 89
all 31169
imp 31170 89
imp 31171 89
imp 978 31172
all 31173
= 384 148
= 8 5474
imp 31176 89
all 31177
imp 31178 89
imp 1364 31179
imp 31179 1364
imp 31181 89
imp 31180 31182
imp 31183 89
imp 978 31184
all 31185
imp 404 17668
imp 17668 404
imp 31188 89
imp 31187 31189
imp 31190 89
imp 978 31191
all 31192
s 3274
+ 31194 1
= 31195 555
imp 31196 89
all 31197
imp 31198 89
imp 31199 212
= 6547 3274
imp 31201 89
all 31202
imp 31203 89
= 11057 25518
+ 2711 2749
= 190 31206
imp 31207 89
all 31208
imp 31209 89
imp 31210 2454
all 31211
all 31212
s 5476
* 31214 5
s 31215
= 2719 31216
imp 31217 89
all 31218
imp 31219 89
* 1 31216
+ 31221 400
= 17 31222
imp 31223 89
all 31224
imp 31225 89
imp 31226 89
imp 31220 31227
imp 31228 89
imp 31229 89
imp 31213 31230
imp 31231 89
imp 31232 89
imp 2430 31233
imp 31234 89
imp 31235 89
all 31236
imp 31237 89
imp 31238 89
all 31239
imp 31240 89
imp 31241 11124
imp 31242 89
imp 31243 89
imp 31205 31244
imp 31245 89
imp 31246 89
all 31247
imp 31248 89
imp 31249 89
all 31250
imp 31251 89
imp 31252 89
all 31253
imp 31254 89
imp 31255 89
all 31256
imp 31257 89
imp 31204 31258
imp 31259 89
imp 31200 31260
imp 31261 89
= 1120 1151
imp 31263 89
all 31264
imp 31265 89
imp 31262 31266
imp 31193 31267
imp 31186 31268
imp 31175 31269
imp 31174 31270
imp 1950 31271
imp 2708 31272
= 252 548
imp 31274 89
all 31275
imp 31276 89
= 2161 555
imp 31278 89
all 31279
imp 31280 89
imp 31281 89
imp 978 31282
all 31283
= 1151 400
= 59 555
imp 31286 89
all 31287
imp 31288 89
= 8 3172
imp 31290 89
all 31291
imp 31292 89
imp 31289 31293
imp 31293 31289
imp 31295 89
imp 31294 31296
imp 31297 89
imp 978 31298
all 31299
imp 1364 17686
imp 17686 1364
imp 31302 89
imp 31301 31303
imp 31304 89
imp 978 31305
all 31306
s 5474
+ 31308 1
= 31309 726
imp 31310 89
all 31311
imp 31312 89
imp 31313 212
= 7571 5474
imp 31315 89
all 31316
imp 31317 89
= 16050 3164
+ 6603 2711
= 190 31320
imp 31321 89
all 31322
imp 31323 89
imp 31324 2454
all 31325
all 31326
s 3309
* 31328 5
s 31329
= 2719 31330
imp 31331 89
all 31332
imp 31333 89
* 1 31330
+ 31335 400
= 17 31336
imp 31337 89
all 31338
imp 31339 89
imp 31340 89
imp 31334 31341
imp 31342 89
imp 31343 89
imp 31327 31344
imp 31345 89
imp 31346 89
imp 2430 31347
imp 31348 89
imp 31349 89
all 31350
imp 31351 89
imp 31352 89
all 31353
imp 31354 89
imp 31355 16112
imp 31356 89
imp 31357 89
imp 31319 31358
imp 31359 89
imp 31360 89
all 31361
imp 31362 89
imp 31363 89
all 31364
imp 31365 89
imp 31366 89
all 31367
imp 31368 89
imp 31369 89
all 31370
imp 31371 89
imp 31318 31372
imp 31373 89
imp 31314 31374
imp 31375 89
= 1978 1118
imp 31377 89
all 31378
imp 31379 89
imp 31376 31380
imp 31307 31381
imp 31300 31382
imp 31285 31383
imp 31284 31384
imp 31277 31385
imp 16005 31386
all 31387
= 252 555
imp 31389 89
all 31390
imp 31391 89
= 2161 726
imp 31393 89
all 31394
imp 31395 89
imp 31396 89
imp 978 31397
all 31398
= 69 548
= 59 726
imp 31401 89
all 31402
imp 31403 89
= 8 25518
imp 31405 89
all 31406
imp 31407 89
imp 31404 31408
imp 31408 31404
imp 31410 89
imp 31409 31411
imp 31412 89
imp 978 31413
all 31414
imp 533 7179
imp 7179 533
imp 31417 89
imp 31416 31418
imp 31419 89
imp 978 31420
all 31421
+ 3173 1
= 31423 908
imp 31424 89
all 31425
imp 31426 89
imp 31427 212
= 16869 3172
imp 31429 89
all 31430
imp 31431 89
= 16874 3317
+ 6647 6603
= 190 31434
imp 31435 89
all 31436
imp 31437 89
imp 31438 2454
all 31439
all 31440
s 31206
* 31442 5
s 31443
= 2719 31444
imp 31445 89
all 31446
imp 31447 89
* 1 31444
+ 31449 400
= 17 31450
imp 31451 89
all 31452
imp 31453 89
imp 31454 89
imp 31448 31455
imp 31456 89
imp 31457 89
imp 31441 31458
imp 31459 89
imp 31460 89
imp 2430 31461
imp 31462 89
imp 31463 89
all 31464
imp 31465 89
imp 31466 89
all 31467
imp 31468 89
imp 31469 16902
imp 31470 89
imp 31471 89
imp 31433 31472
imp 31473 89
imp 31474 89
all 31475
imp 31476 89
imp 31477 89
all 31478
imp 31479 89
imp 31480 89
all 31481
imp 31482 89
imp 31483 89
all 31484
imp 31485 89
imp 31432 31486
imp 31487 89
imp 31428 31488
imp 31489 89
= 17773 169
imp 31491 89
all 31492
imp 31493 89
imp 31490 31494
imp 31422 31495
imp 31415 31496
imp 31400 31497
imp 31399 31498
imp 31392 31499
imp 16049 31500
all 31501
all 31502
= 8 3164
imp 31504 89
all 31505
imp 31506 89
imp 404 31507
imp 31507 404
imp 31509 89
imp 31508 31510
imp 31511 89
imp 978 31512
all 31513
= 8 2285
imp 31515 89
all 31516
imp 31517 89
imp 533 31518
imp 31518 533
imp 31520 89
imp 31519 31521
imp 31522 89
imp 978 31523
all 31524
s 25518
+ 31526 1
= 31527 2357
imp 31528 89
all 31529
imp 31530 89
imp 31531 212
= 17075 25518
imp 31533 89
all 31534
imp 31535 89
= 17080 5476
+ 6738 6647
= 190 31538
imp 31539 89
all 31540
imp 31541 89
imp 31542 2454
all 31543
all 31544
s 31320
* 31546 5
s 31547
= 2719 31548
imp 31549 89
all 31550
imp 31551 89
* 1 31548
+ 31553 400
= 17 31554
imp 31555 89
all 31556
imp 31557 89
imp 31558 89
imp 31552 31559
imp 31560 89
imp 31561 89
imp 31545 31562
imp 31563 89
imp 31564 89
imp 2430 31565
imp 31566 89
imp 31567 89
all 31568
imp 31569 89
imp 31570 89
all 31571
imp 31572 89
imp 31573 17108
imp 31574 89
imp 31575 89
imp 31537 31576
imp 31577 89
imp 31578 89
all 31579
imp 31580 89
imp 31581 89
all 31582
imp 31583 89
imp 31584 89
all 31585
imp 31586 89
imp 31587 89
all 31588
imp 31589 89
imp 31536 31590
imp 31591 89
imp 31532 31592
imp 31593 89
imp 31594 3373
imp 31525 31595
imp 31514 31596
imp 3273 31597
imp 3272 31598
imp 395 31599
imp 16873 31600
all 31601
all 31602
all 31603
= 3031 2285
imp 31605 89
all 31606
imp 31607 89
+ 2292 548
= 8 31609
imp 31610 89
all 31611
imp 31612 89
imp 404 31613
imp 31613 404
imp 31615 89
imp 31614 31616
imp 31617 89
imp 978 31618
all 31619
= 8 2292
imp 31621 89
all 31622
imp 31623 89
imp 533 31624
imp 31624 533
imp 31626 89
imp 31625 31627
imp 31628 89
imp 978 31629
all 31630
+ 2285 400
s 31632
+ 31633 1
= 31634 2285
imp 31635 89
all 31636
imp 31637 89
imp 31638 212
= 17314 31632
imp 31640 89
all 31641
imp 31642 89
+ 2749 726
= 17319 31644
+ 6855 2720
= 190 31646
imp 31647 89
all 31648
imp 31649 89
imp 31650 2454
all 31651
all 31652
+ 6647 2285
s 31654
* 31655 5
s 31656
= 2719 31657
imp 31658 89
all 31659
imp 31660 89
* 1 31657
+ 31662 400
= 17 31663
imp 31664 89
all 31665
imp 31666 89
imp 31667 89
imp 31661 31668
imp 31669 89
imp 31670 89
imp 31653 31671
imp 31672 89
imp 31673 89
imp 2430 31674
imp 31675 89
imp 31676 89
all 31677
imp 31678 89
imp 31679 89
all 31680
imp 31681 89
imp 31682 17347
imp 31683 89
imp 31684 89
imp 31645 31685
imp 31686 89
imp 31687 89
all 31688
imp 31689 89
imp 31690 89
all 31691
imp 31692 89
imp 31693 89
all 31694
imp 31695 89
imp 31696 89
all 31697
imp 31698 89
imp 31643 31699
imp 31700 89
imp 31639 31701
imp 31702 89
imp 31703 3373
imp 31631 31704
imp 31620 31705
imp 3273 31706
imp 3272 31707
imp 395 31708
imp 31608 31709
all 31710
all 31711
all 31712
all 31713
spec 3385 400 5750
spec 31714 148 31715
spec 31604 133 31716
spec 31503 17 31717
spec 31388 5 31718
spec 31273 1 31719
mp 3265 31720 5750
mp 395 31721 5750
mp 3272 31722 5750
mp 3273 31723 5750
mp 3285 31724 5750
mp 3296 31725 5750
mp 3369 31726 5750
mp 3373 31167 31727
= 0 70
spec 7665 70 7666
= 252 1151
imp 31731 89
all 31732
imp 31733 89
imp 265 31734
imp 395 31735
spec 272 17 5750
spec 31736 1 31737
mp 529 31738 5750
imp 31262 265
imp 31204 31740
= 25 5474
imp 31742 89
all 31743
imp 31744 89
= 31309 17
imp 31746 89
all 31747
imp 31748 89
imp 31749 212
= 2317 3164
imp 31355 3397
imp 31752 89
imp 31753 89
imp 31751 31754
imp 31755 89
imp 31756 89
all 31757
imp 31758 89
imp 31759 89
all 31760
imp 31761 89
imp 31762 89
all 31763
imp 31764 89
imp 31765 89
all 31766
imp 31767 89
imp 31745 31768
imp 31769 89
imp 31750 31770
imp 31771 89
imp 31772 265
imp 31745 31773
all 31774
spec 3422 4084 5750
spec 31775 400 31776
spec 31741 1 31777
imp 6551 6551
imp 25024 31779
imp 129 7575
imp 16577 31781
all 31782
spec 146 400 5750
spec 31783 400 31784
spec 31780 4084 31785
spec 107 400 5750
mp 11320 31786 31787
= 6547 17059
imp 31789 89
all 31790
imp 31791 89
spec 118 400 5750
spec 31792 148 31793
mp 3307 31788 31794
mp 3307 31778 31795
mp 3369 31796 5750
mp 265 31739 31797
mp 20114 31730 31798
= 1 169
refl 70
law 31801
subst 31800 70 0 5750 31802
mp 31729 31799 31803
intro 31804
mp 31163 31728 31805
intro 31806
intro 31807
intro 31808
intro 31809
intro 31810
intro 31811
intro 31812
intro 31813
gen 31814
gen 31815
gen 31816
gen 31817
gen 31818
gen 31819
mp 3441 31161 31820
intro 31821
= 0 148
imp 31823 89
spec 7509 148 7510
spec 112 148 5750
mp 16374 31825 31826
= 0 17
spec 7665 17 7666
spec 20119 17 20120
mp 2884 31830 5750
mp 529 31829 31831
subst 1032 17 0 5750 8852
mp 31828 31832 31833
intro 31834
= 82 0
subst 3020 148 0 5750 6507
* 69 0
= 31838 1
* 64 0
mul0 64
law 31841
= 31838 7526
refl 3766
law 31844
subst 31843 59 64 23693 31845
subst 31839 31840 0 31842 31846
subst 31836 0 148 31837 31847
= 1 25118
imp 16000 13680
imp 15710 23270
imp 31851 89
imp 31852 89
imp 16006 31853
imp 31854 89
imp 31855 89
all 31856
imp 31857 89
imp 31858 89
all 31859
imp 31860 89
imp 31861 89
all 31862
imp 31863 89
imp 31864 89
all 31865
imp 31866 89
imp 16005 31867
imp 31868 89
imp 31850 31869
imp 31870 89
imp 18220 26137
imp 2884 31872
imp 18398 31873
imp 18707 31874
imp 31871 31875
imp 20092 26145
imp 3102 31877
imp 23260 31878
imp 28463 31879
imp 21435 31880
all 31881
imp 20836 14978
imp 4549 31883
imp 4525 31884
imp 28440 31885
imp 21460 31886
all 31887
all 31888
imp 2784 26161
imp 2748 31890
imp 2710 31891
imp 21517 31892
all 31893
all 31894
all 31895
spec 23661 148 23671
spec 31896 133 31897
spec 31889 17 31898
spec 31882 5 31899
spec 31876 1 31900
mp 2848 31901 5750
mp 2849 31902 5750
mp 2884 31903 5750
mp 2919 31904 5750
mp 2818 31905 5750
refl 2920
law 31907
subst 31849 2920 17 31906 31908
subst 15029 2920 0 31848 31909
mp 1031 31835 31910
intro 31911
subst 212 0 148 5750 7543
mp 1944 31912 31913
intro 31914
mp 31824 31827 31915
mp 1950 5750 31916
intro 31917
gen 31918
mp 20100 20101 31919
intro 31920
dne 31921
mp 395 5750 31922
intro 31923
gen 31924
mp 18222 18223 31925
intro 31926
dne 31927
mp 529 5750 31928
intro 31929
gen 31930
mp 18222 18223 31931
intro 31932
dne 31933
mp 261 5750 31934
intro 31935
gen 31936
mp 410 5750 31937
intro 31938
dne 31939
intro 31940
intro 31941
gen 31942
gen 31943
gen 31944
mp 3423 31822 31945
intro 31946
imp 2616 265
all 31948
imp 3388 31949
all 31950
imp 2590 265
all 31952
ind 3388
spec 2591 1 5750
mp 2590 31955 5750
subst 776 1 51 31956 9621
spec 256 0 5750
subst 265 51 1 31957 31958
intro 31959
gen 31960
mp 31953 31954 31961
imp 4910 2454
all 31963
all 31964
imp 31965 4929
imp 31966 89
imp 31967 89
imp 2430 31968
imp 31969 89
imp 31970 89
all 31971
imp 31972 89
imp 31973 89
all 31974
imp 31975 89
= 5 324
imp 31977 89
imp 2818 31978
imp 31979 89
imp 31980 89
all 31981
imp 31982 89
imp 31976 31983
spec 2660 5 5750
spec 31984 1 31985
mp 2616 31986 5750
subst 986 5 2651 5750 8857
= 252 319
imp 31989 89
all 31990
imp 31991 89
= 252 604
imp 31993 89
all 31994
imp 31995 89
imp 265 31996
imp 7293 31997
spec 272 189 5750
spec 31998 1 31999
spec 256 17 5750
mp 31992 32000 32001
imp 2818 265
spec 32003 1 5750
mp 2650 32004 5750
mp 265 32002 32005
subst 265 2651 5 31988 32006
intro 32007
mp 2652 5750 5750
intro 32009
intro 32010
mp 2654 5750 32011
intro 32012
dne 32013
mp 2652 32008 32014
intro 32015
mp 2650 5750 5750
intro 32017
intro 32018
mp 2654 5750 32019
intro 32020
dne 32021
mp 2650 32016 32022
intro 32023
mp 2655 32024 5750
mp 261 5750 32025
intro 32026
gen 32027
mp 2657 31987 32028
intro 32029
dne 32030
intro 32031
gen 32032
intro 32033
gen 32034
mp 31951 31962 32035
mp 3389 31947 32036
intro 32037
imp 978 1070
all 32039
spec 2414 1 5750
spec 2413 5 32041
= 0 5
imp 32043 89
spec 7509 5 7510
mp 22385 32045 30901
= 384 1
= 384 274
refl 69
law 32049
subst 32048 5 0 5750 32050
subst 32047 12135 0 12139 32051
= 1 384
subst 32053 69 133 5750 32050
subst 7675 69 0 32052 32054
mp 1296 7674 32055
intro 32056
subst 212 0 5 5750 7543
mp 1051 32057 32058
intro 32059
mp 32044 32046 32060
mp 261 32042 32061
spec 31173 1 5750
mp 978 32063 5750
* 1736 1
= 32065 148
imp 32066 89
all 32067
imp 32068 89
= 32065 5
imp 32070 89
all 32071
imp 32072 89
imp 3252 32073
imp 32069 32074
* 5285 1
= 32076 17
imp 32077 89
all 32078
imp 32079 89
= 32076 5
imp 32081 89
all 32082
imp 32083 89
imp 852 32084
imp 32080 32085
all 32086
* 1 1
spec 860 32088 5750
spec 32087 17 32089
spec 32075 148 32090
mp 2165 32091 5750
= 1384 384
= 274 1243
imp 32094 89
spec 32095 133 5750
= 1 1243
subst 32097 384 1384 19693 22933
mp 32093 32096 32098
intro 32099
subst 3252 384 148 5750 32100
mp 1356 32092 32101
mp 3269 32064 32102
intro 32103
intro 32104
gen 32105
mp 2168 32062 32106
imp 31199 1051
imp 31241 11379
imp 32109 89
imp 32110 89
imp 31205 32111
imp 32112 89
imp 32113 89
all 32114
imp 32115 89
imp 32116 89
all 32117
imp 32118 89
imp 32119 89
all 32120
imp 32121 89
imp 32122 89
all 32123
imp 32124 89
imp 31204 32125
imp 32126 89
imp 32108 32127
imp 32128 89
imp 31376 852
= 25 17298
imp 32131 89
all 32132
imp 32133 89
+ 908 17
s 32135
+ 32136 1
= 32137 908
imp 32138 89
all 32139
imp 32140 89
imp 32141 212
= 16869 32135
imp 32143 89
all 32144
imp 32145 89
+ 2292 400
= 16874 32147
+ 6647 2357
= 190 32149
imp 32150 89
all 32151
imp 32152 89
imp 32153 2454
all 32154
all 32155
+ 2711 726
s 32157
* 32158 5
s 32159
= 2719 32160
imp 32161 89
all 32162
imp 32163 89
* 1 32160
+ 32165 400
= 17 32166
imp 32167 89
all 32168
imp 32169 89
imp 32170 89
imp 32164 32171
imp 32172 89
imp 32173 89
imp 32156 32174
imp 32175 89
imp 32176 89
imp 2430 32177
imp 32178 89
imp 32179 89
all 32180
imp 32181 89
imp 32182 89
all 32183
imp 32184 89
imp 32185 16902
imp 32186 89
imp 32187 89
imp 32148 32188
imp 32189 89
imp 32190 89
all 32191
imp 32192 89
imp 32193 89
all 32194
imp 32195 89
imp 32196 89
all 32197
imp 32198 89
imp 32199 89
all 32200
imp 32201 89
imp 32146 32202
imp 32203 89
imp 32142 32204
imp 32205 89
imp 32206 856
all 32207
imp 32134 32208
imp 415 32209
imp 6532 32210
imp 992 32211
spec 3260 1 5750
spec 3259 548 32213
spec 32212 400 32214
mp 978 32215 5750
imp 3289 89
spec 595 1 5750
spec 594 548 32218
spec 31192 1 5750
mp 978 32220 5750
mp 3291 5750 5750
intro 32222
intro 32223
mp 3293 32221 32224
intro 32225
dne 32226
mp 3289 32227 5750
= 32065 548
imp 32229 89
all 32230
imp 32231 89
= 70 148
imp 32233 89
all 32234
= 32076 555
imp 32236 89
all 32237
imp 32238 89
* 1736 59
= 32240 548
spec 32237 59 5750
* 5285 69
= 32243 1
* 69 70
* 384 169
= 32246 1
* 548 169
= 32248 1
= 32248 1978
refl 18682
law 32251
subst 32250 70 148 5750 32252
subst 32249 6084 548 5750 32253
* 1 169
= 32246 32255
refl 32245
law 32257
subst 32256 69 400 5750 32258
subst 32247 18682 548 32254 32259
* 5 1736
* 1 32261
= 1 32246
* 16587 2388
* 1384 4941
= 32265 1
* 1 1736
* 5 32267
* 5 5285
* 17 32269
= 32270 1
* 64 1736
spec 23687 1736 23688
* 59 1736
* 69 5285
* 1 5285
= 32275 32276
refl 32274
law 32278
subst 32277 59 64 23693 32279
= 1 32275
spec 84 1736 27213
subst 32281 32274 32268 32282 32279
subst 32271 32274 32272 32280 32283
subst 32271 32272 32262 32273 32284
* 17 2388
* 5 32286
* 133 4941
* 17 32288
= 32289 70
= 32288 1
* 2388 17
spec 19144 17 19146
* 70 17
* 169 133
= 32295 3632
refl 32294
law 32297
subst 32296 70 2388 19151 32298
= 1 32295
spec 18628 17 19156
subst 32300 32294 32286 32301 32298
subst 32291 32294 32292 32299 32302
subst 32291 32292 32267 32293 32303
refl 32287
law 32305
subst 32290 32286 32267 32304 32306
spec 18625 2388 18631
subst 32266 32287 32268 32307 32308
subst 32266 32268 32262 32285 32309
* 16587 70
* 1384 169
= 32312 18623
refl 32311
law 32314
subst 32313 70 2388 19151 32315
subst 32256 69 16587 18638 32258
subst 32247 32311 32264 32316 32317
subst 32247 32264 32262 32310 32318
subst 32263 32245 32262 32319 32258
* 1736 64
* 5285 16587
= 32322 1
* 1 16587
* 17 32324
* 5 1384
* 133 32326
= 32327 1
* 17 16587
* 1 32329
* 133 1384
* 5 32331
= 32332 59
= 32331 1
* 16587 17
spec 18625 17 18631
* 69 17
* 384 133
= 32338 3632
refl 32337
law 32340
subst 32339 69 16587 18638 32341
= 1 32338
spec 18644 17 18650
subst 32343 32337 32329 32344 32341
subst 32334 32337 32335 32342 32345
subst 32334 32335 32261 32336 32346
refl 32330
law 32348
subst 32333 32329 32261 32347 32349
* 2388 16587
spec 19144 16587 19146
* 70 16587
* 169 1384
* 1 1384
= 32354 32355
refl 32353
law 32357
subst 32356 70 2388 19151 32358
= 1 32354
spec 18628 16587 19156
subst 32360 32353 32325 32361 32358
subst 32328 32353 32351 32359 32362
subst 32328 32351 32330 32352 32363
subst 32328 32330 32262 32350 32364
* 17 64
* 17 32366
* 133 16587
* 133 32368
= 32369 274
= 32368 1
* 1 69
* 5 384
= 32373 59
refl 32372
law 32375
subst 32374 69 16587 18638 32376
* 2388 5
spec 19144 5 19146
* 70 5
* 169 17
= 32381 2388
refl 32380
law 32383
subst 32382 70 2388 19151 32384
= 1 32381
spec 18628 5 19156
subst 32386 32380 32366 32387 32384
subst 32371 32380 32378 32385 32388
subst 32371 32378 32372 32379 32389
subst 32371 32372 32324 32377 32390
refl 32367
law 32392
subst 32370 32366 32324 32391 32393
* 133 274
= 32076 32395
spec 18648 17 18649
spec 32396 64 32397
subst 32323 32367 32325 32394 32398
subst 32323 32325 32262 32365 32399
= 32243 32076
refl 32240
law 32402
subst 32401 59 64 23693 32403
subst 32244 32321 32262 32400 32404
subst 32244 32262 32245 32320 32405
subst 32244 32245 548 32260 32406
mp 32241 32242 32407
intro 32408
mp 32239 5750 32409
intro 32410
gen 32411
mp 32235 5750 32412
intro 32413
dne 32414
mp 32232 5750 32415
intro 32416
gen 32417
mp 532 32228 32418
intro 32419
dne 32420
mp 3269 32064 32421
intro 32422
mp 32217 32219 32423
mp 5911 32216 32424
imp 6536 5911
imp 24405 32426
spec 6539 2521 6540
spec 32427 1 32428
spec 6556 548 6557
mp 2708 32430 5750
mp 15417 32429 32431
mp 5911 32432 32424
mp 7589 32425 32433
spec 31185 1 5750
mp 978 32435 5750
mp 3279 5750 5750
intro 32437
intro 32438
mp 3282 32436 32439
intro 32440
dne 32441
imp 32235 89
imp 3252 852
imp 32443 32444
spec 860 1 5750
spec 859 17 32446
spec 32445 148 32447
mp 452 32448 5750
mp 1356 32449 32101
mp 404 32442 32450
mp 3278 32434 32451
spec 32130 5 32452
mp 32129 32453 5750
intro 32454
intro 32455
gen 32456
mp 32040 32107 32457
= 1120 167
imp 32459 89
all 32460
imp 32461 89
spec 32460 1 5750
= 1118 1
* 1243 5
= 32465 1
* 148 169
= 32467 1153
refl 18643
law 32469
subst 32468 70 5 5750 32470
= 1 32467
= 32467 1
* 133 2388
* 148 4941
= 32475 1
* 5 1243
= 32477 59
refl 20378
law 32479
subst 32478 384 1384 19693 32480
* 3632 17
spec 28872 17 28873
* 274 17
* 1151 133
= 32485 3632
refl 32484
law 32487
subst 32486 274 3632 28876 32488
= 1 32485
spec 18647 17 28881
subst 32490 32484 32474 32491 32488
subst 32476 32484 32482 32489 32492
subst 32476 32482 20378 32483 32493
subst 32476 20378 32355 32481 32494
subst 32468 70 2388 19151 32470
subst 32473 32474 32355 32495 32496
subst 32472 18643 32355 32497 32470
* 11914 5
= 32499 1
* 17 3632
* 133 18338
= 32502 1
* 2388 133
spec 19144 133 19146
* 70 133
* 169 148
= 32507 6195
refl 32506
law 32509
subst 32508 70 2388 19151 32510
= 1 32507
spec 18628 133 19156
subst 32512 32506 32501 32513 32510
subst 32503 32506 32504 32511 32514
subst 32503 32504 32355 32505 32515
* 133 1151
= 32517 274
refl 18624
law 32519
subst 32518 274 3632 28876 32520
* 133 1153
= 20497 32522
spec 18648 133 18649
spec 32523 1 32524
subst 32500 18624 32501 32521 32525
subst 32500 32501 32355 32516 32526
= 32465 64
refl 1338
law 32529
subst 32528 384 1384 19693 32530
subst 32466 18623 32355 32527 32531
subst 32466 32355 18643 32498 32532
subst 32466 18643 169 32471 32533
= 1118 64
subst 32097 384 148 5750 22933
refl 1153
law 32537
subst 32535 148 384 32536 32538
subst 32464 1338 169 32534 32539
mp 3370 32463 32540
intro 32541
mp 32462 5750 32542
intro 32543
gen 32544
mp 851 32458 32545
intro 32546
dne 32547
intro 32548
intro 32549
intro 32550
intro 32551
intro 32552
intro 32553
intro 32554
gen 32555
gen 32556
gen 32557
gen 32558
gen 32559
gen 32560
mp 3386 32038 32561
intro 32562
= 18 18
= 149 1870
imp 32565 89
all 32566
imp 32567 89
imp 764 7669
imp 404 32569
all 32570
imp 32571 89
imp 13248 32572
imp 32573 89
= 3031 3730
imp 32575 89
all 32576
imp 32577 89
= 1870 1870
s 3730
+ 32580 1
= 32581 148
imp 32582 89
all 32583
imp 32584 89
imp 32585 212
= 149 3730
imp 32587 89
all 32588
imp 32589 89
= 3042 3274
= 190 3317
imp 32592 89
all 32593
imp 32594 89
imp 32595 2454
all 32596
all 32597
* 31526 5
s 32599
= 2719 32600
imp 32601 89
all 32602
imp 32603 89
* 1 32600
+ 32605 400
= 17 32606
imp 32607 89
all 32608
imp 32609 89
imp 32610 89
imp 32604 32611
imp 32612 89
imp 32613 89
imp 32598 32614
imp 32615 89
imp 32616 89
imp 2430 32617
imp 32618 89
imp 32619 89
all 32620
imp 32621 89
imp 32622 89
all 32623
imp 32624 89
imp 32625 3109
imp 32626 89
imp 32627 89
imp 32591 32628
imp 32629 89
imp 32630 89
all 32631
imp 32632 89
imp 32633 89
all 32634
imp 32635 89
imp 32636 89
all 32637
imp 32638 89
imp 32639 89
all 32640
imp 32641 89
imp 32590 32642
imp 32643 89
imp 32586 32644
imp 32645 89
imp 32646 3134
imp 32579 32647
imp 32578 32648
imp 804 32649
imp 3030 32650
imp 3026 32651
= 754 548
imp 32653 89
all 32654
imp 32655 89
imp 764 7782
imp 31289 32657
all 32658
imp 32659 89
imp 32656 32660
imp 32661 89
= 2704 17
imp 32663 89
all 32664
imp 32665 89
= 3730 5
imp 547 212
= 4500 400
imp 3067 4552
imp 32670 89
imp 32671 89
imp 32669 32672
imp 32673 89
imp 32674 89
all 32675
imp 32676 89
imp 32677 89
all 32678
imp 32679 89
imp 32680 89
all 32681
imp 32682 89
imp 32683 89
all 32684
imp 32685 89
imp 3035 32686
imp 32687 89
imp 32668 32688
imp 32689 89
= 1978 5
imp 32691 89
all 32692
imp 32693 89
imp 32690 32694
imp 32667 32695
imp 32666 32696
imp 24092 32697
imp 15529 32698
imp 32662 32699
all 32700
= 754 555
imp 32702 89
all 32703
imp 32704 89
imp 764 6114
imp 31404 32706
all 32707
imp 32708 89
imp 32705 32709
imp 32710 89
= 14558 5
imp 719 212
= 2709 400
imp 3067 3348
imp 32715 89
imp 32716 89
imp 32714 32717
imp 32718 89
imp 32719 89
all 32720
imp 32721 89
imp 32722 89
all 32723
imp 32724 89
imp 32725 89
all 32726
imp 32727 89
imp 32728 89
all 32729
imp 32730 89
imp 32666 32731
imp 32732 89
imp 32713 32733
imp 32734 89
= 17773 5
imp 32736 89
all 32737
imp 32738 89
imp 32735 32739
imp 32712 32740
imp 16611 32741
imp 901 32742
imp 15616 32743
imp 32711 32744
all 32745
all 32746
= 754 726
imp 32748 89
all 32749
imp 32750 89
= 59 908
imp 32752 89
all 32753
imp 32754 89
imp 764 25945
imp 32755 32756
all 32757
imp 32758 89
imp 32751 32759
imp 32760 89
= 598 726
imp 32762 89
all 32763
imp 32764 89
= 20284 5
imp 32766 89
all 32767
imp 32768 89
imp 3130 32769
imp 3036 32770
imp 16577 32771
imp 2284 32772
imp 32765 32773
imp 32761 32774
all 32775
all 32776
all 32777
spec 3144 133 5750
spec 32778 17 32779
spec 32747 5 32780
spec 32701 18 32781
spec 32652 1 32782
mp 32574 32783 5750
mp 4245 32784 5750
mp 1302 32785 5750
mp 32568 32786 5750
refl 18
law 32788
mp 32564 32787 32789
mp 3248 32790 5750
intro 32791
gen 32792
intro 32793
intro 32794
intro 32795
intro 32796
gen 32797
gen 32798
gen 32799
mp 3261 32563 32800
intro 32801
imp 2650 89
all 32803
spec 2565 5 5750
= 1978 17
imp 32806 89
all 32807
imp 32808 89
= 17773 133
imp 32810 89
all 32811
imp 32812 89
= 20284 148
imp 32814 89
all 32815
imp 32816 89
= 20284 1151
imp 32818 89
all 32819
imp 32820 89
imp 32821 32817
imp 32817 32821
imp 32823 89
imp 32822 32824
imp 32755 1399
all 32826
= 59 7203
imp 32828 89
all 32829
imp 32830 89
imp 32831 404
imp 404 32831
imp 32833 89
imp 32832 32834
imp 32835 89
imp 1420 32836
= 59 7218
imp 32838 89
all 32839
imp 32840 89
imp 32841 1364
imp 1364 32841
imp 32843 89
imp 32842 32844
imp 32845 89
imp 1420 32846
all 32847
spec 1432 133 5750
spec 32848 1 32849
spec 32837 555 32850
= 21815 17
imp 32852 89
all 32853
imp 32854 89
= 16869 555
imp 32856 89
all 32857
imp 32858 89
= 2698 908
imp 32860 89
all 32861
imp 32862 89
= 5968 2357
imp 32864 89
all 32865
imp 32866 89
= 17075 5
imp 32868 89
all 32869
imp 32870 89
imp 32871 6536
imp 32867 32872
spec 28426 726 28427
spec 32873 548 32874
mp 32863 32875 5750
* 2357 1
= 32877 5
imp 32878 89
all 32879
imp 32880 89
= 17075 726
imp 32882 89
all 32883
imp 32884 89
imp 32881 32885
imp 19513 32886
* 2285 1
= 32888 5
imp 32889 89
all 32890
imp 32891 89
= 17314 17
imp 32893 89
all 32894
imp 32895 89
imp 32892 32896
imp 2520 32897
all 32898
= 754 908
imp 32900 89
all 32901
imp 32902 89
= 59 2357
imp 32904 89
all 32905
imp 32906 89
= 1 908
imp 764 32908
imp 32907 32909
all 32910
imp 32911 89
imp 32903 32912
imp 32913 89
spec 2666 726 5750
mp 32914 32915 5750
spec 32899 548 32916
spec 32887 5 32917
mp 3224 32918 5750
mp 32855 32919 5750
mp 32859 32876 32920
mp 25019 28421 32921
intro 32922
mp 32911 5750 5750
intro 32924
intro 32925
mp 32913 5750 32926
intro 32927
dne 32928
spec 32910 1 32929
mp 32755 32930 5750
mp 764 32931 5750
subst 452 1 726 32932 5750
mp 32855 32923 32933
intro 32934
dne 32935
intro 32936
intro 32937
gen 32938
mp 32827 32851 32939
mp 32822 5750 5750
intro 32941
intro 32942
mp 32825 32940 32943
intro 32944
dne 32945
= 20284 18673
imp 32947 89
all 32948
imp 32949 89
imp 32950 32821
imp 32821 32950
imp 32952 89
imp 32951 32953
imp 32755 1418
all 32955
= 59 18674
imp 32957 89
all 32958
imp 32959 89
imp 32960 32831
imp 32831 32960
imp 32962 89
imp 32961 32963
imp 32964 89
imp 1436 32965
* 6333 17
= 59 32967
imp 32968 89
all 32969
imp 32970 89
= 59 6333
imp 32972 89
all 32973
imp 32974 89
imp 32971 32975
imp 32975 32971
imp 32977 89
imp 32976 32978
imp 32979 89
imp 1420 32980
all 32981
spec 1432 274 5750
spec 32982 5 32983
spec 32966 555 32984
= 21815 133
imp 32986 89
all 32987
imp 32988 89
= 5968 726
imp 32990 89
all 32991
imp 32992 89
spec 202 555 5750
imp 32871 19060
imp 18845 32995
= 16148 17
imp 32997 89
all 32998
imp 32999 89
= 16148 5
imp 33001 89
all 33002
imp 33003 89
imp 129 33004
imp 33000 33005
all 33006
spec 146 2697 5750
spec 33007 726 33008
spec 32996 555 33009
mp 18777 33010 5750
imp 32881 17304
imp 21372 33012
spec 32899 555 32916
spec 33013 17 33014
mp 4157 33015 5750
mp 32989 33016 5750
mp 17065 33011 33017
mp 32993 32994 33018
intro 33019
subst 533 1 726 32932 5750
mp 32989 33020 33021
intro 33022
dne 33023
intro 33024
intro 33025
gen 33026
mp 32956 32985 33027
mp 32951 5750 5750
intro 33029
intro 33030
mp 32954 33028 33031
intro 33032
dne 33033
= 21815 5
imp 33035 89
all 33036
imp 33037 89
* 274 5
= 1 18673
= 18673 1
* 3632 5
= 18667 1
= 18661 59
spec 19691 5 19692
refl 32255
law 33046
subst 33044 169 4941 33045 33047
spec 28872 5 28873
subst 33043 32255 23682 33048 33049
= 18673 2388
refl 33039
law 33052
subst 33051 274 3632 28876 33053
subst 33041 33042 23682 33050 33054
subst 33040 33039 23682 33055 33053
subst 23684 23682 33039 33056 23697
= 3162 148
imp 24181 1296
= 6547 400
imp 33060 89
all 33061
imp 33062 89
= 11057 726
imp 11121 14982
imp 33065 89
imp 33066 89
imp 3944 33067
imp 33068 89
imp 33069 89
imp 33064 33070
imp 33071 89
imp 33072 89
all 33073
imp 33074 89
imp 33075 89
all 33076
imp 33077 89
imp 33078 89
all 33079
imp 33080 89
imp 33081 89
all 33082
imp 33083 89
imp 33063 33084
imp 33085 89
imp 33059 33086
imp 33087 89
= 4494 726
imp 33089 89
all 33090
imp 33091 89
imp 33092 1944
= 7571 548
imp 33094 89
all 33095
imp 33096 89
= 16050 908
imp 16109 2824
imp 33099 89
imp 33100 89
imp 4525 33101
imp 33102 89
imp 33103 89
imp 33098 33104
imp 33105 89
imp 33106 89
all 33107
imp 33108 89
imp 33109 89
all 33110
imp 33111 89
imp 33112 89
all 33113
imp 33114 89
imp 33115 89
all 33116
imp 33117 89
imp 33097 33118
imp 33119 89
imp 33093 33120
imp 33121 89
= 3274 400
imp 20836 23525
imp 4157 33124
imp 22831 33125
imp 33123 33126
imp 33122 33127
imp 32863 13680
= 16874 2357
imp 16899 13728
imp 33131 89
imp 33132 89
imp 2748 33133
imp 33134 89
imp 33135 89
imp 33130 33136
imp 33137 89
imp 33138 89
all 33139
imp 33140 89
imp 33141 89
all 33142
imp 33143 89
imp 33144 89
all 33145
imp 33146 89
imp 33147 89
all 33148
imp 33149 89
imp 32859 33150
imp 33151 89
imp 33129 33152
imp 33153 89
= 5474 548
imp 2856 5953
imp 33156 89
imp 33157 89
imp 2430 33158
imp 33159 89
imp 33160 89
all 33161
imp 33162 89
imp 33163 89
all 33164
imp 33165 89
imp 4549 26347
imp 33166 33167
imp 33155 33168
imp 33154 33169
all 33170
imp 32867 13759
= 17080 2285
imp 17105 13807
imp 33174 89
imp 33175 89
imp 15710 33176
imp 33177 89
imp 33178 89
imp 33173 33179
imp 33180 89
imp 33181 89
all 33182
imp 33183 89
imp 33184 89
all 33185
imp 33186 89
imp 33187 89
all 33188
imp 33189 89
imp 33190 89
all 33191
imp 33192 89
imp 32885 33193
imp 33194 89
imp 33172 33195
imp 33196 89
= 3172 555
imp 2784 26380
imp 4157 33199
imp 33198 33200
imp 33197 33201
all 33202
all 33203
= 10664 2285
imp 33205 89
all 33206
imp 33207 89
imp 33208 13899
= 17314 908
imp 33210 89
all 33211
imp 33212 89
= 17319 2292
imp 17344 13948
imp 33215 89
imp 33216 89
imp 16085 33217
imp 33218 89
imp 33219 89
imp 33214 33220
imp 33221 89
imp 33222 89
all 33223
imp 33224 89
imp 33225 89
all 33226
imp 33227 89
imp 33228 89
all 33229
imp 33230 89
imp 33231 89
all 33232
imp 33233 89
imp 33213 33234
imp 33235 89
imp 33209 33236
imp 33237 89
imp 11121 23621
imp 3944 33239
imp 33064 33240
imp 33238 33241
all 33242
all 33243
all 33244
= 16148 2292
imp 33246 89
all 33247
imp 33248 89
imp 33249 1944
= 18423 2357
imp 33251 89
all 33252
imp 33253 89
= 18428 2720
imp 16192 26172
imp 33256 89
imp 33257 89
imp 33255 33258
imp 33259 89
imp 33260 89
all 33261
imp 33262 89
imp 33263 89
all 33264
imp 33265 89
imp 33266 89
all 33267
imp 33268 89
imp 33269 89
all 33270
imp 33271 89
imp 33254 33272
imp 33273 89
imp 33250 33274
imp 33275 89
imp 4525 26194
imp 33098 33277
imp 33276 33278
all 33279
all 33280
all 33281
all 33282
imp 22736 1944
imp 16985 2827
imp 33285 89
imp 33286 89
imp 22742 33287
imp 33288 89
imp 33289 89
all 33290
imp 33291 89
imp 33292 89
all 33293
imp 33294 89
imp 33295 89
all 33296
imp 33297 89
imp 33298 89
all 33299
imp 33300 89
imp 22741 33301
imp 33302 89
imp 33284 33303
imp 33304 89
imp 2748 2923
imp 19988 33306
imp 33305 33307
all 33308
all 33309
all 33310
all 33311
all 33312
spec 2932 148 5750
spec 33313 548 33314
spec 33283 133 33315
spec 33245 400 33316
spec 33204 17 33317
spec 33171 5 33318
spec 33128 1 33319
mp 33088 33320 5750
mp 33058 33321 5750
mp 3842 33322 5750
mp 3224 33323 5750
mp 20092 33324 5750
subst 23683 23471 17 33325 23695
imp 20092 33038
= 7571 400
imp 33328 89
all 33329
imp 33330 89
= 252 726
imp 33332 89
all 33333
imp 33334 89
= 252 908
imp 33336 89
all 33337
imp 33338 89
= 16869 5
imp 33340 89
all 33341
imp 33342 89
imp 2520 32881
all 33344
imp 33343 33345
imp 33339 33346
spec 3014 555 5750
spec 33347 148 33348
imp 972 265
imp 1828 33350
imp 129 265
imp 261 33352
all 33353
spec 146 51 5750
spec 33354 753 33355
spec 33351 555 33356
spec 123 51 5750
mp 1828 33357 33358
mp 32751 5750 5750
intro 33360
intro 33361
mp 32760 5750 33362
intro 33363
dne 33364
mp 32751 33359 33365
mp 33335 33349 33366
mp 33331 33367 5750
spec 33327 17 33368
mp 3842 33369 5750
subst 33038 17 23471 33326 33370
subst 33038 23471 33039 33057 33371
mp 32950 33034 33372
mp 32821 32946 33373
mp 32817 5750 33374
intro 33375
gen 33376
mp 20094 20095 33377
intro 33378
dne 33379
mp 32813 5750 33380
intro 33381
gen 33382
mp 20094 20095 33383
intro 33384
dne 33385
mp 32809 5750 33386
intro 33387
gen 33388
mp 32804 32805 33389
intro 33390
dne 33391
intro 33392
intro 33393
intro 33394
intro 33395
intro 33396
intro 33397
gen 33398
gen 33399
gen 33400
gen 33401
gen 33402
mp 3145 32802 33403
intro 33404
= 1153 17
imp 33406 89
all 33407
imp 33408 89
= 1120 17
imp 33410 89
all 33411
imp 33412 89
imp 852 3134
imp 33413 33414
imp 852 32694
imp 32809 33416
all 33417
spec 860 133 5750
spec 33418 1 33419
spec 33415 5 33420
imp 18220 3134
imp 1950 33422
spec 2936 133 5750
spec 33423 1 33424
mp 395 33425 5750
mp 2818 33426 5750
mp 3252 33421 33427
imp 2818 852
imp 3765 33429
imp 18220 852
imp 2919 33431
all 33432
imp 3224 3003
all 33434
all 33435
imp 10003 33436
spec 3008 133 5750
spec 33437 17 33438
mp 153 33439 5750
spec 33433 1 33440
spec 33430 5 33441
mp 2818 33442 5750
mp 2691 33443 5750
mp 304 33428 33444
mp 33409 5750 33445
intro 33446
gen 33447
mp 20100 20101 33448
intro 33449
dne 33450
intro 33451
gen 33452
intro 33453
intro 33454
gen 33455
gen 33456
mp 3015 33405 33457
intro 33458
+ 908 400
= 190 33460
imp 33461 89
all 33462
imp 33463 89
imp 33464 2454
all 33465
all 33466
s 3042
* 33468 5
s 33469
= 598 33470
imp 33471 89
all 33472
imp 33473 89
* 1 33470
+ 33475 148
= 17 33476
imp 33477 89
all 33478
imp 33479 89
imp 33480 89
imp 33474 33481
imp 33482 89
imp 33483 89
imp 33467 33484
imp 33485 89
imp 33486 89
imp 2430 33487
imp 33488 89
imp 33489 89
all 33490
imp 33491 89
imp 33492 89
all 33493
imp 33494 89
+ 2357 548
= 190 33496
imp 33497 89
all 33498
imp 33499 89
imp 33500 2454
all 33501
all 33502
+ 726 148
s 33504
* 33505 5
s 33506
= 701 33507
imp 33508 89
all 33509
imp 33510 89
* 1 33507
+ 33512 133
= 17 33513
imp 33514 89
all 33515
imp 33516 89
imp 33517 89
imp 33511 33518
imp 33519 89
imp 33520 89
imp 33503 33521
imp 33522 89
imp 33523 89
imp 2430 33524
imp 33525 89
imp 33526 89
all 33527
imp 33528 89
imp 33529 89
all 33530
imp 33531 89
imp 33532 3252
+ 2285 548
= 190 33534
imp 33535 89
all 33536
imp 33537 89
imp 33538 2454
all 33539
all 33540
+ 908 148
s 33542
* 33543 5
s 33544
= 701 33545
imp 33546 89
all 33547
imp 33548 89
* 1 33545
+ 33550 133
= 17 33551
imp 33552 89
all 33553
imp 33554 89
imp 33555 89
imp 33549 33556
imp 33557 89
imp 33558 89
imp 33541 33559
imp 33560 89
imp 33561 89
imp 2430 33562
imp 33563 89
imp 33564 89
all 33565
imp 33566 89
imp 33567 89
all 33568
imp 33569 89
imp 33570 3134
all 33571
= 190 31609
imp 33573 89
all 33574
imp 33575 89
imp 33576 2454
all 33577
all 33578
+ 2357 148
s 33580
* 33581 5
s 33582
= 701 33583
imp 33584 89
all 33585
imp 33586 89
* 1 33583
+ 33588 133
= 17 33589
imp 33590 89
all 33591
imp 33592 89
imp 33593 89
imp 33587 33594
imp 33595 89
imp 33596 89
imp 33579 33597
imp 33598 89
imp 33599 89
imp 2430 33600
imp 33601 89
imp 33602 89
all 33603
imp 33604 89
imp 33605 89
all 33606
imp 33607 89
imp 33608 856
all 33609
all 33610
imp 20092 33611
spec 2977 148 5750
spec 33612 17 33613
mp 3842 33614 5750
spec 33572 1 33615
spec 33533 5 33616
imp 19476 28698
imp 33618 89
imp 33619 89
imp 2430 33620
imp 33621 89
imp 33622 89
all 33623
imp 33624 89
imp 33625 89
all 33626
imp 33627 89
= 1 511
refl 149
law 33630
subst 33629 149 133 5750 33631
subst 33628 133 149 33632 5750
mp 33495 33617 33633
mp 278 5750 33634
intro 33635
gen 33636
mp 152 5750 33637
intro 33638
dne 33639
intro 33640
intro 33641
gen 33642
gen 33643
intro 33644
gen 33645
gen 33646
mp 3009 33459 33647
intro 33648
imp 28556 2454
all 33650
all 33651
= 701 28563
imp 33653 89
all 33654
imp 33655 89
+ 28568 133
= 17 33657
imp 33658 89
all 33659
imp 33660 89
imp 33661 89
imp 33656 33662
imp 33663 89
imp 33664 89
imp 33652 33665
imp 33666 89
imp 33667 89
imp 2430 33668
imp 33669 89
imp 33670 89
all 33671
imp 33672 89
imp 33673 89
all 33674
imp 33675 89
imp 33676 856
all 33677
imp 2974 33678
all 33679
imp 28596 2454
all 33681
all 33682
= 701 28601
imp 33684 89
all 33685
imp 33686 89
+ 28606 133
= 17 33688
imp 33689 89
all 33690
imp 33691 89
imp 33692 89
imp 33687 33693
imp 33694 89
imp 33695 89
imp 33683 33696
imp 33697 89
imp 33698 89
imp 2430 33699
imp 33700 89
imp 33701 89
all 33702
imp 33703 89
imp 33704 89
all 33705
imp 33706 89
imp 33707 852
all 33708
ind 2974
imp 1259 856
spec 1397 5 5750
spec 33711 1 33712
imp 2818 1259
imp 23073 33714
imp 18220 125
imp 3765 33716
all 33717
spec 2695 17 5750
spec 33718 5 33719
spec 33715 1 33720
mp 2691 33721 5750
= 598 4992
imp 33723 89
all 33724
imp 33725 89
+ 4997 148
= 17 33727
imp 33728 89
all 33729
imp 33730 89
imp 33731 89
imp 33726 33732
imp 33733 89
imp 33734 89
imp 19476 33735
imp 33736 89
imp 33737 89
imp 2430 33738
imp 33739 89
imp 33740 89
all 33741
imp 33742 89
imp 33743 89
all 33744
imp 33745 89
subst 33746 8159 17 8163 5750
mp 2650 33722 33747
mp 125 33713 33748
intro 33749
gen 33750
mp 33709 33710 33751
imp 28989 2454
all 33753
all 33754
= 701 28995
imp 33756 89
all 33757
imp 33758 89
+ 29000 133
= 17 33760
imp 33761 89
all 33762
imp 33763 89
imp 33764 89
imp 33759 33765
imp 33766 89
imp 33767 89
imp 33755 33768
imp 33769 89
imp 33770 89
imp 2430 33771
imp 33772 89
imp 33773 89
all 33774
imp 33775 89
imp 33776 89
all 33777
imp 33778 89
* 2336 1
= 5 33780
imp 33781 89
imp 33779 33782
imp 33783 89
imp 33784 89
all 33785
= 190 29029
imp 33787 89
all 33788
imp 33789 89
imp 33790 2454
all 33791
all 33792
s 2324
* 33794 5
s 33795
= 701 33796
imp 33797 89
all 33798
imp 33799 89
* 1 33796
+ 33801 133
= 17 33802
imp 33803 89
all 33804
imp 33805 89
imp 33806 89
imp 33800 33807
imp 33808 89
imp 33809 89
imp 33793 33810
imp 33811 89
imp 33812 89
imp 2430 33813
imp 33814 89
imp 33815 89
all 33816
imp 33817 89
imp 33818 89
all 33819
imp 33820 89
s 28985
= 190 33822
imp 33823 89
all 33824
imp 33825 89
imp 33826 2454
all 33827
all 33828
s 28993
* 33830 5
s 33831
= 701 33832
imp 33833 89
all 33834
imp 33835 89
* 1 33832
+ 33837 133
= 17 33838
imp 33839 89
all 33840
imp 33841 89
imp 33842 89
imp 33836 33843
imp 33844 89
imp 33845 89
imp 33829 33846
imp 33847 89
imp 33848 89
imp 2430 33849
imp 33850 89
imp 33851 89
all 33852
imp 33853 89
imp 33854 89
all 33855
imp 33856 89
imp 29025 2454
all 33858
all 33859
imp 33860 29045
imp 33861 89
imp 33862 89
imp 2430 33863
imp 33864 89
imp 33865 89
all 33866
imp 33867 89
imp 33868 89
all 33869
imp 33870 89
* 2318 1
= 5 33872
imp 33873 89
imp 33871 33874
imp 33875 89
imp 33876 89
all 33877
imp 33878 89
imp 33857 33879
spec 2660 156 5750
spec 33880 1 33881
+ 133 6
s 156
= 28917 1
+ 51 1897
= 1 2336
= 2336 1
+ 1897 51
= 28941 1
+ 5 6126
+ 17 252
+ 51 25
= 33892 33893
+ 5 134
= 19887 33895
all 33896
spec 34 5 5750
spec 33897 51 33898
spec 33894 133 33899
+ 5 6138
= 28947 25
refl 33901
law 33903
subst 33902 6138 6126 6145 33904
+ 1849 1
+ 17 149
= 33906 33907
spec 19889 133 19890
spec 33908 51 33909
subst 33890 33901 33891 33905 33910
subst 33890 33891 33886 33900 33911
s 1897
= 1 28941
+ 1897 0
s 33915
= 28963 214
add0 1897
law 33918
refl 33916
law 33920
subst 33917 33915 1897 33919 33921
addS 1897 0
law 33923
subst 33890 33916 33913 33922 33924
refl 33889
law 33926
subst 33914 33889 33913 33925 33927
= 2336 214
spec 6143 5 6144
refl 33884
law 33931
subst 33929 156 1897 33930 33932
subst 33888 33913 33889 33928 33933
subst 33888 33889 33886 33912 33934
subst 33887 33884 33886 33935 33932
+ 133 6186
= 28923 1
+ 51 156
= 28926 252
refl 33939
law 33941
subst 33940 156 1897 33930 33942
spec 6130 5 6136
subst 33938 33939 33886 33943 33944
= 28917 149
= 189 1
+ 5 51
= 25 42
spec 15 5 5750
spec 33949 51 33950
= 1 8003
= 8003 1
s 22356
= 8160 214
refl 33954
law 33956
subst 33955 22356 5 25074 33957
addS 5 0
law 33959
subst 33953 33954 6 33958 33960
refl 33948
law 33962
subst 33952 33948 6 33961 33963
subst 33947 33948 6186 33951 33964
refl 33883
law 33966
subst 33946 6 6186 33965 33967
subst 33885 33937 33886 33945 33968
subst 33885 33886 33884 33936 33969
subst 33746 33883 33884 33970 5750
mp 33821 33882 33971
subst 986 5 33780 5750 8857
* 1 2336
* 5 2318
= 33975 1
+ 2388 6195
+ 1 33977
* 2318 5
= 1 33979
= 33979 1
* 28919 1
+ 51 28942
* 33983 5
= 33984 1
* 1849 1
+ 55 33986
* 28942 5
+ 2416 33988
= 33989 1
+ 1 33986
+ 5 33988
= 33992 8
= 33988 1
+ 70 1153
+ 169 1118
= 33996 1
+ 2388 1153
+ 4941 1118
= 33999 19138
spec 12369 1 12370
refl 33998
law 34002
subst 34000 1153 6195 34001 34003
+ 1 1118
= 33996 34005
refl 33995
law 34007
subst 34006 70 2388 19151 34008
subst 33997 33998 33977 34004 34009
* 28942 1
+ 274 1120
= 34011 34012
spec 19252 148 19253
spec 34013 1 34014
subst 33994 33995 33977 34010 34015
refl 33991
law 34017
subst 33993 33986 33977 34016 34018
+ 1 33988
= 33989 34020
refl 33987
law 34022
subst 34021 55 1 11950 34023
subst 33990 33991 33978 34019 34024
* 33983 1
+ 55 34011
= 34026 34027
spec 6190 1849 6191
spec 34028 1 34029
subst 33985 33987 33978 34025 34030
= 33979 64
refl 33780
law 34033
subst 34032 2336 28919 28983 34034
subst 33981 33982 33978 34031 34035
subst 33980 33780 33978 34036 34034
* 1 28919
* 5 33983
= 34039 1
* 1 1849
+ 52 34041
* 5 28942
+ 4973 34043
= 34044 1
+ 1 34041
+ 5 34043
= 34047 8
* 5 134
+ 4941 59
= 34049 34050
spec 73 17 19196
spec 34051 148 34052
refl 34046
law 34054
subst 34048 34041 33977 34053 34055
+ 1 34043
= 34044 34057
refl 34042
law 34059
subst 34058 52 1 8535 34060
subst 34045 34046 33978 34056 34061
spec 19195 1849 19197
subst 34040 34042 33978 34062 34063
= 33975 59
refl 33974
law 34066
subst 34065 2336 28919 28983 34067
subst 33976 34038 33978 34064 34068
subst 33976 33978 33780 34037 34069
= 1120 69
imp 34071 89
all 34072
imp 34073 89
imp 33413 34074
= 1978 69
imp 34076 89
all 34077
imp 34078 89
imp 32809 34079
all 34080
spec 285 133 5750
spec 34081 1 34082
spec 34075 2336 34083
imp 33871 3134
spec 34085 1 5750
mp 33779 34086 5750
mp 3252 34084 34087
subst 3134 33974 33780 34070 34088
subst 3134 33780 5 33973 34089
intro 34090
mp 33781 5750 5750
intro 34092
intro 34093
mp 33783 5750 34094
intro 34095
dne 34096
mp 33781 34091 34097
intro 34098
mp 33779 5750 5750
intro 34100
intro 34101
mp 33783 5750 34102
intro 34103
dne 34104
mp 33779 34099 34105
intro 34106
mp 33784 34107 5750
mp 33409 5750 34108
intro 34109
gen 34110
mp 33786 33972 34111
intro 34112
dne 34113
intro 34114
gen 34115
intro 34116
gen 34117
mp 33680 33752 34118
intro 34119
gen 34120
gen 34121
mp 2978 33649 34122
intro 34123
= 17 214
imp 34125 89
all 34126
spec 373 5 5750
mp 261 34128 5750
= 17 58
imp 34130 89
imp 2520 34131
imp 34132 89
imp 34133 89
all 34134
imp 15805 2454
all 34136
all 34137
= 598 15810
imp 34139 89
all 34140
imp 34141 89
+ 15815 148
= 17 34143
imp 34144 89
all 34145
imp 34146 89
imp 34147 89
imp 34142 34148
imp 34149 89
imp 34150 89
imp 34138 34151
imp 34152 89
imp 34153 89
imp 2430 34154
imp 34155 89
imp 34156 89
all 34157
imp 34158 89
imp 34159 89
all 34160
imp 34161 89
spec 2660 1 5750
spec 2659 5 34163
subst 33628 17 214 5750 5750
mp 34162 34164 34165
spec 1176 1 5750
= 1151 1
subst 1032 17 58 5750 8852
= 1151 64
refl 274
law 34171
subst 34170 133 6 5750 34172
subst 34168 58 17 34169 34173
mp 275 34167 34174
intro 34175
intro 34176
mp 34130 5750 5750
intro 34178
intro 34179
mp 34132 5750 34180
intro 34181
dne 34182
mp 34130 34177 34183
intro 34184
mp 2520 5750 5750
intro 34186
intro 34187
mp 34132 5750 34188
intro 34189
dne 34190
mp 2520 34185 34191
intro 34192
mp 34133 34193 5750
mp 1178 5750 34194
intro 34195
gen 34196
mp 34135 34166 34197
intro 34198
dne 34199
mp 278 5750 34200
intro 34201
gen 34202
mp 34127 34129 34203
intro 34204
dne 34205
intro 34206
intro 34207
gen 34208
gen 34209
mp 2937 34124 34210
intro 34211
mp 2845 5750 5750
intro 34213
intro 34214
mp 2847 5750 34215
intro 34216
dne 34217
mp 2708 34218 28433
= 25118 133
= 25119 148
* 1243 555
= 34222 400
* 6084 726
= 34224 548
* 27334 908
= 34226 1
= 10664 2723
imp 34228 89
all 34229
imp 34230 89
+ 2728 908
= 17 34232
imp 34233 89
all 34234
imp 34235 89
imp 34236 89
imp 34231 34237
imp 34238 89
imp 34239 89
imp 2718 34240
imp 34241 89
imp 34242 89
imp 2430 34243
imp 34244 89
imp 34245 89
all 34246
imp 34247 89
imp 34248 89
all 34249
imp 34250 89
= 16148 15685
imp 34252 89
all 34253
imp 34254 89
+ 15690 2357
= 17 34256
imp 34257 89
all 34258
imp 34259 89
imp 34260 89
imp 34255 34261
imp 34262 89
imp 34263 89
imp 15683 34264
imp 34265 89
imp 34266 89
imp 2430 34267
imp 34268 89
imp 34269 89
all 34270
imp 34271 89
imp 34272 89
all 34273
imp 34274 89
= 701 15685
imp 34276 89
all 34277
imp 34278 89
+ 15690 133
= 17 34280
imp 34281 89
all 34282
imp 34283 89
imp 34284 89
imp 34279 34285
imp 34286 89
imp 34287 89
imp 15683 34288
imp 34289 89
imp 34290 89
imp 2430 34291
imp 34292 89
imp 34293 89
all 34294
imp 34295 89
imp 34296 89
all 34297
imp 34298 89
imp 34299 7515
imp 34275 34300
= 701 16060
imp 34302 89
all 34303
imp 34304 89
+ 16065 133
= 17 34306
imp 34307 89
all 34308
imp 34309 89
imp 34310 89
imp 34305 34311
imp 34312 89
imp 34313 89
imp 16058 34314
imp 34315 89
imp 34316 89
imp 2430 34317
imp 34318 89
imp 34319 89
all 34320
imp 34321 89
imp 34322 89
all 34323
imp 34324 89
imp 34325 125
imp 16899 34326
all 34327
spec 2695 2357 5750
spec 34328 548 34329
spec 34301 17 34330
mp 34251 34331 5750
mp 2748 34332 5750
subst 6114 548 17 34333 6116
* 10915 908
= 34335 133
= 5968 2759
imp 34337 89
all 34338
imp 34339 89
+ 2764 726
= 17 34341
imp 34342 89
all 34343
imp 34344 89
imp 34345 89
imp 34340 34346
imp 34347 89
imp 34348 89
imp 2756 34349
imp 34350 89
imp 34351 89
imp 2430 34352
imp 34353 89
imp 34354 89
all 34355
imp 34356 89
imp 34357 89
all 34358
imp 34359 89
imp 2718 14691
imp 34361 89
imp 34362 89
imp 2430 34363
imp 34364 89
imp 34365 89
all 34366
imp 34367 89
imp 34368 89
all 34369
imp 34370 89
imp 34371 18327
imp 34251 34372
imp 34299 125
imp 16109 34374
all 34375
spec 2695 908 5750
spec 34376 400 34377
spec 34373 5 34378
mp 34360 34379 5750
mp 2784 34380 5750
subst 7782 400 5 34381 8213
* 70 908
= 34383 133
= 2698 3077
imp 34385 89
all 34386
imp 34387 89
+ 3082 555
= 17 34389
imp 34390 89
all 34391
imp 34392 89
imp 34393 89
imp 34388 34394
imp 34395 89
imp 34396 89
imp 3074 34397
imp 34398 89
imp 34399 89
imp 2430 34400
imp 34401 89
imp 34402 89
all 34403
imp 34404 89
imp 34405 89
all 34406
imp 34407 89
= 5968 3919
imp 34409 89
all 34410
imp 34411 89
+ 3924 726
= 17 34413
imp 34414 89
all 34415
imp 34416 89
imp 34417 89
imp 34412 34418
imp 34419 89
imp 34420 89
imp 3916 34421
imp 34422 89
imp 34423 89
imp 2430 34424
imp 34425 89
imp 34426 89
all 34427
imp 34428 89
imp 34429 89
all 34430
imp 34431 89
imp 21372 6017
imp 34432 34433
imp 21329 125
imp 2784 34435
all 34436
spec 2695 555 5750
spec 34437 148 34438
spec 34434 1 34439
mp 34408 34440 5750
= 2709 28985
= 6142 20407
= 148 726
imp 34443 34444
= 10835 13
= 400 5
imp 34446 34447
all 34448
spec 46 133 5750
spec 34449 555 34450
spec 34445 908 34451
= 33580 1
= 1 29021
refl 28985
law 34455
subst 34454 28985 2357 5750 34456
subst 34453 2357 28985 34457 5750
mp 34442 34452 34458
subst 33746 133 555 34459 5750
mp 19513 34441 34460
subst 3020 148 1 34461 6507
subst 34384 1 148 34462 5750
subst 34336 5 400 34382 34463
subst 34227 17 548 34334 34464
intro 34465
mp 2820 5750 5750
intro 34467
intro 34468
mp 2822 5750 34469
intro 34470
dne 34471
mp 2820 34466 34472
intro 34473
intro 28502
intro 34475
mp 2822 5750 34476
intro 34477
dne 34478
mp 2818 34474 34479
intro 34480
mp 2823 5750 5750
intro 34482
intro 34483
mp 2825 5750 34484
intro 34485
dne 34486
mp 2823 34481 34487
intro 34488
mp 2784 5750 5750
intro 34490
intro 34491
mp 2825 5750 34492
intro 34493
dne 34494
mp 2784 34489 34495
intro 34496
mp 2826 5750 5750
intro 34498
intro 34499
mp 2828 5750 34500
intro 34501
dne 34502
mp 2826 34497 34503
intro 34504
mp 2748 5750 5750
intro 34506
intro 34507
mp 2828 5750 34508
intro 34509
dne 34510
mp 2748 34505 34511
intro 34512
mp 2829 5750 5750
intro 34514
intro 34515
mp 2831 5750 34516
intro 34517
dne 34518
mp 2829 34513 34519
intro 34520
mp 2710 5750 5750
intro 34522
intro 34523
mp 2831 5750 34524
intro 34525
dne 34526
mp 2710 34521 34527
intro 34528
mp 2832 34529 5750
mp 34225 5750 34530
intro 34531
gen 34532
mp 2834 5750 34533
intro 34534
dne 34535
mp 34223 5750 34536
intro 34537
gen 34538
mp 2837 5750 34539
intro 34540
dne 34541
mp 34221 5750 34542
intro 34543
gen 34544
mp 2840 5750 34545
intro 34546
dne 34547
mp 34220 5750 34548
intro 34549
gen 34550
mp 2843 34219 34551
intro 34552
dne 34553
intro 34554
intro 34555
intro 34556
intro 34557
intro 34558
gen 34559
gen 34560
gen 34561
gen 34562
gen 34563
gen 34564
gen 34565
mp 2933 34212 34566
intro 34567
imp 31965 29210
imp 34569 89
imp 34570 89
imp 2430 34571
imp 34572 89
imp 34573 89
all 34574
imp 34575 89
imp 34576 89
all 34577
imp 34578 89
imp 31976 125
imp 34579 34580
all 34581
all 34582
imp 2695 34583
all 34584
imp 2590 125
imp 3866 34586
all 34587
all 34588
ind 2695
spec 2591 5 5750
mp 3866 34591 5750
subst 1259 51 1 31957 34592
intro 34593
intro 34594
gen 34595
gen 34596
mp 34589 34590 34597
= 17 324
imp 34599 89
imp 2818 34600
imp 34601 89
imp 34602 89
all 34603
imp 6370 2454
all 34605
all 34606
imp 34607 13113
imp 34608 89
imp 34609 89
imp 2430 34610
imp 34611 89
imp 34612 89
all 34613
imp 34614 89
imp 34615 89
all 34616
imp 34617 89
= 5 607
imp 34619 89
imp 18220 34620
imp 34621 89
imp 34622 89
all 34623
imp 34624 89
imp 34618 34625
spec 2660 17 5750
spec 34626 5 34627
mp 34579 34628 5750
= 17 607
imp 34630 89
imp 18220 34631
imp 34632 89
imp 34633 89
all 34634
imp 34607 6390
imp 34636 89
imp 34637 89
imp 2430 34638
imp 34639 89
imp 34640 89
all 34641
imp 34642 89
imp 34643 89
all 34644
imp 34645 89
imp 16337 6425
imp 34647 89
imp 34648 89
imp 2430 34649
imp 34650 89
imp 34651 89
all 34652
imp 34653 89
imp 34654 89
all 34655
imp 34656 89
= 5 25391
imp 34658 89
imp 20092 34659
imp 34660 89
imp 34661 89
all 34662
imp 34663 89
imp 34657 34664
spec 2660 133 5750
spec 34665 5 34666
mp 34646 34667 5750
= 25940 1
mp 34630 5750 5750
intro 34670
intro 34671
mp 34632 5750 34672
intro 34673
dne 34674
subst 1032 17 607 34675 8852
= 25940 25391
imp 20092 1259
imp 3067 34678
imp 20836 125
imp 3224 34680
all 34681
spec 34682 5 5750
spec 34679 1 34683
= 133 604
imp 34685 89
imp 3765 34686
mp 3765 5750 5750
intro 34688
intro 34689
mp 34687 5750 34690
intro 34691
dne 34692
mp 3765 34684 34693
mp 18220 5750 5750
intro 34695
intro 34696
mp 34632 5750 34697
intro 34698
dne 34699
mp 18220 34694 34700
refl 604
law 34702
subst 34677 5 1 34701 34703
subst 34669 607 17 34676 34704
mp 34685 5750 5750
intro 34706
intro 34707
mp 34687 5750 34708
intro 34709
dne 34710
subst 7675 604 17 34705 34711
mp 24375 5750 34712
intro 34713
gen 34714
mp 34635 34668 34715
intro 34716
dne 34717
mp 37 5750 34718
intro 34719
gen 34720
mp 34604 34629 34721
intro 34722
dne 34723
intro 34724
intro 34725
gen 34726
gen 34727
intro 34728
gen 34729
mp 34585 34598 34730
mp 2696 34568 34731
intro 34732
= 134 189
imp 34734 89
all 34735
imp 34736 89
imp 856 34737
imp 2616 34738
all 34739
imp 2664 34740
all 34741
imp 852 23792
imp 2590 34743
all 34744
ind 2664
= 70 51
imp 34747 89
all 34748
imp 34749 89
spec 980 5 5750
mp 992 34751 5750
subst 856 1 51 31956 5750
mp 34750 34752 34753
intro 34754
dne 34755
intro 34756
intro 34757
gen 34758
mp 34745 34746 34759
= 149 319
imp 34761 89
all 34762
imp 34763 89
= 1153 319
imp 34765 89
all 34766
imp 34767 89
imp 34768 89
imp 671 10003
imp 4740 34770
imp 129 11411
imp 32666 34772
all 34773
spec 146 133 5750
spec 34774 17 34775
spec 34771 189 34776
imp 3134 4740
imp 2818 34778
spec 34779 1 5750
mp 2650 34780 5750
= 1153 4671
imp 34782 89
all 34783
imp 34784 89
imp 34785 3252
imp 3252 34785
imp 34787 89
imp 34786 34788
imp 762 763
imp 404 34790
all 34791
imp 1479 763
imp 304 34793
all 34794
= 59 19602
imp 34796 89
all 34797
imp 34798 89
imp 34799 304
imp 304 34799
imp 34801 89
imp 34800 34802
imp 34803 89
imp 34795 34804
= 59 2521
imp 34806 89
all 34807
imp 34808 89
imp 34809 763
imp 304 34810
all 34811
= 59 25940
imp 34813 89
all 34814
imp 34815 89
imp 34816 304
imp 304 34816
imp 34818 89
imp 34817 34819
imp 34820 89
imp 34812 34821
all 34822
spec 1444 189 5750
spec 34823 1 34824
spec 34805 133 34825
= 1120 597
imp 34827 89
all 34828
imp 34829 89
mp 3023 5750 5750
intro 34831
intro 34832
mp 3025 5750 34833
intro 34834
dne 34835
spec 3022 1 34836
mp 404 34837 5750
mp 764 34838 5750
subst 1479 1 148 34839 5750
mp 34830 5750 34840
intro 34841
dne 34842
intro 34843
intro 34844
gen 34845
mp 34792 34826 34846
mp 34786 5750 5750
intro 34848
intro 34849
mp 34789 34847 34850
intro 34851
dne 34852
subst 3134 5 2651 5750 5750
mp 34785 34853 34854
mp 3252 34781 34855
mp 153 34777 34856
mp 24812 34857 24818
mp 34764 5750 34858
intro 34859
= 189 0
imp 34861 89
spec 31165 189 31166
mp 34768 34863 5750
nz 17
law 34865
mp 34862 34864 34866
mp 34764 5750 34867
intro 34868
mp 34769 34860 34869
intro 34870
dne 34871
intro 34872
mp 2652 34873 32014
intro 34874
mp 2650 34875 32022
intro 34876
mp 2655 34877 5750
mp 34764 5750 34878
intro 34879
gen 34880
mp 2657 31987 34881
intro 34882
dne 34883
intro 34884
intro 34885
gen 34886
intro 34887
gen 34888
mp 34742 34760 34889
intro 34890
gen 34891
mp 2667 34733 34892
intro 34893
imp 34604 89
= 133 607
imp 34896 89
imp 18220 34897
imp 34898 89
imp 34899 89
all 34900
imp 34901 89
= 148 25391
imp 34903 89
imp 20092 34904
imp 34905 89
imp 34906 89
all 34907
imp 34908 89
spec 34907 1 5750
= 548 2446
imp 34911 89
all 34912
imp 34913 89
imp 34914 89
imp 2444 34915
imp 34916 89
imp 29448 34917
imp 2788 34918
all 34919
all 34920
imp 34921 29472
imp 34922 89
imp 34923 89
imp 29441 34924
imp 34925 89
imp 34926 89
all 34927
imp 34928 89
spec 18218 17 5750
= 2437 29483
imp 34931 89
all 34932
imp 34933 89
+ 29488 2435
= 400 34935
imp 34936 89
all 34937
imp 34938 89
imp 34939 89
imp 34934 34940
imp 34941 89
imp 2495 34942
imp 2620 34943
all 34944
all 34945
imp 34946 29411
imp 34947 89
imp 34948 89
imp 5625 34949
imp 34950 89
spec 34927 5 5750
+ 4992 1
= 34953 5670
imp 34954 89
all 34955
imp 34956 89
+ 5675 4671
= 548 34958
imp 34959 89
all 34960
imp 34961 89
imp 34962 89
imp 34957 34963
imp 34964 89
imp 29519 34965
imp 13549 34966
= 2437 29535
imp 34968 89
all 34969
imp 34970 89
+ 29540 2435
= 555 34972
imp 34973 89
all 34974
imp 34975 89
imp 34976 89
imp 34971 34977
imp 34978 89
imp 564 34979
imp 6405 34980
all 34981
spec 34982 5 5750
spec 34967 1 34983
mp 4910 34984 29560
mp 2495 34985 5750
intro 34986
intro 34987
gen 34988
gen 34989
mp 34946 5750 34990
mp 29410 34991 5750
intro 34992
mp 34948 29507 34993
intro 34994
mp 34951 34952 34995
intro 34996
mp 34929 34930 34997
intro 34998
mp 18220 5750 34999
+ 2625 1
= 35001 29578
imp 35002 89
all 35003
imp 35004 89
+ 29583 2624
= 133 35006
imp 35007 89
all 35008
imp 35009 89
imp 35010 89
imp 35005 35011
imp 35012 89
spec 29632 607 29689
mp 29603 35014 5750
+ 2793 1
= 35016 29605
imp 35017 89
all 35018
imp 35019 89
+ 29610 2792
= 148 35021
imp 35022 89
all 35023
imp 35024 89
imp 35025 89
imp 35020 35026
imp 35027 89
imp 29705 35028
imp 7473 35029
imp 4910 34943
all 35031
spec 35032 148 5750
spec 35030 1 35033
mp 7462 35034 29724
mp 29410 35035 5750
mp 35013 35015 35036
mp 34896 35000 35037
intro 35038
mp 34899 34910 35039
intro 35040
mp 34909 5750 35041
intro 35042
gen 35043
mp 29412 29426 35044
intro 35045
dne 35046
intro 35047
mp 2606 5750 29741
intro 35049
dne 35050
mp 2604 35048 35051
intro 35052
mp 2528 5750 5750
intro 35054
intro 35055
mp 2606 5750 35056
intro 35057
dne 35058
mp 2528 35053 35059
intro 35060
mp 2607 5750 5750
intro 35062
intro 35063
mp 2609 5750 35064
intro 35065
dne 35066
mp 2607 35061 35067
intro 35068
mp 2609 5750 29765
intro 35070
dne 35071
mp 2430 35069 35072
intro 35073
mp 2610 35074 5750
mp 34902 5750 35075
intro 35076
gen 35077
mp 2612 5750 35078
intro 35079
dne 35080
mp 34895 5750 35081
intro 35082
gen 35083
mp 2615 5750 35084
intro 35085
dne 35086
intro 35087
gen 35088
gen 35089
mp 2661 34894 35090
intro 35091
mp 2580 5750 29872
intro 35093
dne 35094
mp 2578 29869 35095
intro 35096
mp 2457 5750 5750
intro 35098
intro 35099
mp 2580 5750 35100
intro 35101
dne 35102
mp 2457 35097 35103
intro 35104
mp 2581 5750 5750
intro 35106
intro 35107
mp 2583 5750 35108
intro 35109
dne 35110
mp 2581 35105 35111
intro 35112
mp 2583 5750 29765
intro 35114
dne 35115
mp 2430 35113 35116
intro 35117
mp 2584 35118 5750
mp 1803 5750 35119
intro 35120
gen 35121
mp 2586 5750 35122
intro 35123
dne 35124
mp 1663 5750 35125
intro 35126
gen 35127
mp 2589 5750 35128
intro 35129
dne 35130
intro 35131
gen 35132
mp 2592 35092 35133
intro 35134
imp 2616 89
all 35136
imp 35137 89
imp 2565 35138
all 35139
imp 2590 89
all 35141
imp 35142 89
ind 2565
spec 35141 51 5750
mp 2469 35145 5750
intro 35146
mp 35143 35144 35147
imp 31976 89
all 35149
imp 35150 89
spec 35149 58 5750
s 19777
+ 35153 1
= 35154 4915
imp 35155 89
all 35156
imp 35157 89
+ 4920 19777
= 17 35159
imp 35160 89
all 35161
imp 35162 89
imp 35163 89
imp 35158 35164
imp 35165 89
imp 35166 89
imp 31965 35167
imp 35168 89
imp 35169 89
imp 2430 35170
imp 35171 89
imp 35172 89
all 35173
imp 35174 89
imp 35175 89
all 35176
imp 35177 89
imp 2650 35178
spec 2561 5 5750
spec 35179 1 35180
mp 2520 35181 5750
mp 2559 35152 35182
intro 35183
mp 35151 5750 35184
intro 35185
gen 35186
mp 2564 5750 35187
intro 35188
dne 35189
intro 35190
gen 35191
mp 35140 35148 35192
mp 2566 35135 35193
intro 35194
* 599 148
s 35196
+ 35197 1
= 35198 4915
imp 35199 89
all 35200
imp 35201 89
+ 4920 35196
= 17 35203
imp 35204 89
all 35205
imp 35206 89
imp 35207 89
imp 35202 35208
imp 35209 89
imp 35210 89
imp 31965 35211
imp 35212 89
imp 35213 89
imp 2430 35214
imp 35215 89
imp 35216 89
all 35217
imp 35218 89
imp 35219 89
all 35220
imp 35221 89
* 2521 400
s 35223
+ 35224 1
= 35225 6376
imp 35226 89
all 35227
imp 35228 89
+ 6381 35223
= 17 35230
imp 35231 89
all 35232
imp 35233 89
imp 35234 89
imp 35229 35235
imp 35236 89
imp 35237 89
imp 34607 35238
imp 35239 89
imp 35240 89
imp 2430 35241
imp 35242 89
imp 35243 89
all 35244
imp 35245 89
imp 35246 89
all 35247
imp 35248 89
imp 35237 30035
imp 35250 89
imp 35251 89
all 35252
imp 35253 89
imp 35254 89
all 35255
* 319 17
spec 30055 35257 30080
* 2697 548
s 35259
+ 35260 1
= 35261 6411
imp 35262 89
all 35263
imp 35264 89
+ 6416 35259
= 17 35266
imp 35267 89
all 35268
imp 35269 89
imp 35270 89
imp 35265 35271
imp 35272 89
imp 35273 89
imp 16337 35274
imp 35275 89
imp 35276 89
imp 2430 35277
imp 35278 89
imp 35279 89
all 35280
imp 35281 89
imp 35282 89
all 35283
imp 35284 89
* 2892 555
s 35286
+ 35287 1
= 35288 7261
imp 35289 89
all 35290
imp 35291 89
+ 7266 35286
= 17 35293
imp 35294 89
all 35295
imp 35296 89
imp 35297 89
imp 35292 35298
imp 35299 89
imp 35300 89
imp 24282 35301
imp 35302 89
imp 35303 89
imp 2430 35304
imp 35305 89
imp 35306 89
all 35307
imp 35308 89
imp 35309 89
all 35310
imp 35311 89
= 400 2446
imp 35313 89
all 35314
imp 35315 89
imp 35316 89
imp 2444 35317
imp 35318 89
imp 29419 35319
imp 6405 35320
all 35321
all 35322
= 133 35266
imp 35324 89
all 35325
imp 35326 89
imp 35327 89
imp 35265 35328
imp 35329 89
imp 35330 89
imp 35323 35331
imp 35332 89
imp 35333 89
imp 30140 35334
imp 35335 89
imp 35336 89
all 35337
imp 35338 89
spec 35310 5 5750
spec 35337 1 5750
= 2437 30201
imp 35342 89
all 35343
imp 35344 89
+ 30206 2435
= 548 35346
imp 35347 89
all 35348
imp 35349 89
imp 35350 89
imp 35345 35351
imp 35352 89
spec 30239 58 30243
mp 30218 35354 30252
= 34953 822
imp 35356 89
all 35357
imp 35358 89
+ 827 4671
= 555 35360
imp 35361 89
all 35362
imp 35363 89
imp 35364 89
imp 35359 35365
imp 35366 89
imp 30269 35367
imp 30257 35368
= 2437 30285
imp 35370 89
all 35371
imp 35372 89
+ 30290 2435
= 726 35374
imp 35375 89
all 35376
imp 35377 89
imp 35378 89
imp 35373 35379
imp 35380 89
imp 735 35381
imp 2888 35382
all 35383
spec 35384 5 5750
spec 35369 1 35385
mp 2788 35386 5750
mp 878 35387 30433
mp 35353 35355 35388
intro 35389
mp 2788 35390 30444
mp 2453 5750 35391
intro 35392
* 6 17
s 35394
+ 35395 1
= 35396 30453
imp 35397 89
all 35398
imp 35399 89
+ 30458 35394
= 400 35401
imp 35402 89
all 35403
imp 35404 89
imp 35405 89
imp 35400 35406
imp 35407 89
+ 2859 1
= 35409 30469
imp 35410 89
all 35411
imp 35412 89
+ 30474 2858
= 400 35414
imp 35415 89
all 35416
imp 35417 89
imp 35418 89
imp 35413 35419
imp 35420 89
subst 35421 548 1 30651 5750
subst 35408 555 5 30467 35422
mp 2453 5750 35423
intro 35424
mp 30199 35393 35425
intro 35426
dne 35427
intro 35428
intro 35429
gen 35430
gen 35431
mp 34607 5750 35432
mp 35237 35433 5750
intro 35434
mp 35240 30197 35435
intro 35436
mp 35243 35341 35437
intro 35438
mp 35339 35340 35439
intro 35440
intro 35441
mp 35250 5750 30675
intro 35443
dne 35444
mp 30034 35442 35445
intro 35446
mp 35237 5750 5750
intro 35448
intro 35449
mp 35250 5750 35450
intro 35451
dne 35452
mp 35237 35447 35453
intro 35454
mp 35251 35455 5750
mp 35312 5750 35456
intro 35457
gen 35458
mp 35253 5750 35459
intro 35460
dne 35461
mp 35285 5750 35462
intro 35463
gen 35464
mp 35256 35258 35465
intro 35466
dne 35467
intro 35468
mp 2510 5750 30705
intro 35470
dne 35471
mp 715 35469 35472
intro 35473
mp 2508 5750 5750
intro 35475
intro 35476
mp 2510 5750 35477
intro 35478
dne 35479
mp 2508 35474 35480
intro 35481
mp 2511 5750 5750
intro 35483
intro 35484
mp 2513 5750 35485
intro 35486
dne 35487
mp 2511 35482 35488
intro 35489
mp 2513 5750 29765
intro 35491
dne 35492
mp 2430 35490 35493
intro 35494
mp 2514 35495 5750
mp 35249 5750 35496
intro 35497
gen 35498
mp 2516 5750 35499
intro 35500
dne 35501
mp 35222 5750 35502
intro 35503
gen 35504
mp 2519 5750 35505
intro 35506
dne 35507
intro 35508
gen 35509
gen 35510
mp 2562 35195 35511
intro 35512
= 7 1531
imp 35514 89
all 35515
imp 35516 89
+ 1536 5
= 726 35518
imp 35519 89
all 35520
imp 35521 89
imp 35522 89
imp 35517 35523
imp 35524 89
imp 35525 89
all 35526
imp 2484 89
all 35528
imp 35529 89
= 2357 354
imp 35531 89
all 35532
imp 35533 89
imp 35534 89
imp 343 35535
imp 35536 89
imp 35537 89
all 35538
imp 35539 89
all 35540
spec 371 548 5750
spec 35541 400 35542
spec 35530 5 35543
* 597 726
s 35545
= 7 35546
imp 35547 89
all 35548
imp 35549 89
* 1 35546
+ 35551 5
= 908 35552
imp 35553 89
all 35554
imp 35555 89
imp 35556 89
imp 35550 35557
imp 35558 89
* 597 548
s 35560
= 190 35561
imp 35562 89
all 35563
imp 35564 89
* 1 35561
+ 35566 17
= 555 35567
imp 35568 89
all 35569
imp 35570 89
imp 35571 89
imp 35565 35572
imp 35573 89
= 7 35561
imp 35575 89
all 35576
imp 35577 89
+ 35566 5
= 555 35579
imp 35580 89
all 35581
imp 35582 89
imp 35583 89
imp 35578 35584
imp 35585 89
imp 35586 125
imp 35574 35587
= 190 5697
imp 35589 89
all 35590
imp 35591 89
+ 5702 17
= 726 35593
imp 35594 89
all 35595
imp 35596 89
imp 35597 89
imp 35592 35598
imp 35599 89
= 7 5697
imp 35601 89
all 35602
imp 35603 89
+ 5702 5
= 726 35605
imp 35606 89
all 35607
imp 35608 89
imp 35609 89
imp 35604 35610
imp 35611 89
imp 35612 125
imp 35600 35613
all 35614
= 7 903
imp 35616 89
all 35617
imp 35618 89
+ 909 5
= 908 35620
imp 35621 89
all 35622
imp 35623 89
imp 35624 89
imp 35619 35625
imp 35626 89
imp 35627 125
imp 917 35628
all 35629
all 35630
= 2357 498
imp 35632 89
all 35633
imp 35634 89
imp 35635 89
imp 496 35636
imp 35637 89
= 2357 653
imp 35639 89
all 35640
imp 35641 89
imp 35642 89
imp 652 35643
imp 35644 89
imp 35645 125
imp 35638 35646
all 35647
all 35648
all 35649
spec 666 400 5750
spec 35650 148 35651
spec 35631 17 35652
spec 35615 1 35653
spec 35588 5 35654
imp 35559 35586
imp 3030 35656
imp 719 30316
all 35658
spec 35659 17 5750
spec 35657 1 35660
mp 4245 35661 5750
mp 35525 35662 5750
mp 29519 35655 35663
mp 5668 35664 5750
subst 35559 1 5 35665 5750
mp 1544 5750 35666
intro 35667
gen 35668
mp 35527 35544 35669
intro 35670
dne 35671
intro 35672
intro 35673
intro 35674
gen 35675
gen 35676
gen 35677
gen 35678
gen 35679
gen 35680
gen 35681
mp 2505 35513 35682
intro 35683
= 51 2446
imp 35685 89
all 35686
imp 35687 89
imp 35688 89
imp 2444 35689
imp 35690 89
imp 30764 35691
imp 2434 35692
all 35693
all 35694
imp 35695 30783
imp 35696 89
imp 35697 89
imp 30757 35698
imp 35699 89
imp 35700 89
all 35701
imp 35702 89
spec 2467 51 5750
= 2437 30825
imp 35705 89
all 35706
imp 35707 89
+ 30830 2435
= 51 35709
imp 35710 89
all 35711
imp 35712 89
imp 35713 89
imp 35708 35714
imp 35715 89
imp 30821 35716
imp 2434 35717
all 35718
all 35719
imp 35720 30843
imp 35721 89
imp 35722 89
imp 30806 35723
imp 35724 89
spec 35701 51 5750
mp 35720 5750 30909
mp 30806 35727 30894
intro 35728
mp 35722 30895 35729
intro 35730
mp 35725 35726 35731
intro 35732
mp 35703 35704 35733
intro 35734
mp 2469 35684 35735
intro 35736
imp 304 533
imp 978 35738
all 35739
imp 35740 452
imp 2187 35741
imp 265 35742
imp 415 35743
all 35744
all 35745
imp 5770 35743
imp 304 404
imp 978 35748
all 35749
imp 35750 533
imp 2187 35751
imp 265 35752
imp 415 35753
all 35754
spec 35755 214 5750
spec 35747 1 35756
mp 5766 35757 5781
gen 35758
intro 35759
all 35747
imp 35745 35761
all 35762
imp 3814 2413
all 35764
ind 35745
mp 35765 35766 5811
spec 1821 1 5750
mp 764 35768 5750
imp 304 1364
imp 978 35770
all 35771
imp 304 31289
imp 978 35773
all 35774
imp 35775 1364
imp 2187 35776
imp 265 35777
imp 1215 35778
spec 35779 1 5750
= 7 384
imp 35781 89
all 35782
imp 35783 89
+ 5612 1
= 35785 169
imp 35786 89
all 35787
imp 35788 89
imp 129 35789
imp 261 35790
imp 1449 35791
= 35785 1151
imp 35793 89
all 35794
imp 35795 89
imp 129 35796
imp 261 35797
imp 13248 35798
all 35799
all 35792
all 35801
spec 1691 51 5750
spec 35802 5 35803
spec 35800 1 35804
spec 35792 1 35805
mp 985 5750 5750
intro 35807
intro 35808
mp 991 5750 35809
intro 35810
dne 35811
mp 985 35806 35812
mp 529 31829 5750
mp 31828 35814 31833
intro 35815
= 69 1
* 5 0
mul0 5
law 35819
subst 23074 1 0 5750 20132
subst 35817 35818 0 35820 35821
subst 20130 59 17 5750 20132
subst 15029 59 0 35822 35823
mp 1031 35816 35824
intro 35825
mp 212 35826 7685
intro 35827
mp 7507 7664 35828
mp 265 35813 35829
mp 107 35830 7635
subst 35784 55 1 11950 35831
subst 207 59 17 5750 35832
mp 459 35780 35833
mp 265 35834 35829
= 2161 148
imp 35836 89
all 35837
imp 35838 89
spec 3271 1 5750
mp 978 35840 5750
= 32065 133
imp 35842 89
all 35843
imp 35844 89
imp 856 32073
imp 35845 35846
spec 32087 5 32089
spec 35847 133 35848
mp 2184 35849 5750
= 16587 69
= 70 384
imp 35852 89
spec 35853 17 5750
subst 32053 69 16587 18638 32050
mp 35851 35854 35855
intro 35856
subst 856 69 133 5750 35857
mp 32443 35850 35858
mp 35839 35841 35859
intro 35860
intro 35861
gen 35862
mp 2187 35835 35863
imp 404 31289
imp 978 35865
spec 35866 1 5750
mp 978 35867 5750
imp 856 852
imp 2035 35869
spec 859 5 32446
spec 35870 133 35871
mp 304 35872 5750
mp 32443 35873 35858
mp 533 35868 35874
intro 35875
intro 35876
gen 35877
mp 35772 35864 35878
= 1153 548
imp 35880 89
all 35881
imp 35882 89
imp 856 89
= 32076 148
imp 35885 89
all 35886
imp 35887 89
spec 3271 17 5750
mp 1455 35889 5750
* 148 148
* 35891 1
= 35892 400
imp 35893 89
all 35894
imp 35895 89
spec 35894 1 5750
* 35891 5
= 35898 1
* 148 1151
= 35900 1
= 35900 1153
refl 32395
law 35903
subst 35902 274 17 5750 35904
subst 35901 384 148 5750 35905
= 1 35900
* 133 3632
* 148 18338
= 35909 1
* 3632 133
spec 28872 133 28873
* 274 133
* 1151 148
= 35914 6195
refl 35913
law 35916
subst 35915 274 3632 28876 35917
= 1 35914
spec 18647 133 28881
subst 35919 35913 35908 35920 35917
subst 35910 35913 35911 35918 35921
subst 35910 35911 32276 35912 35922
subst 35902 274 3632 28876 35904
subst 35901 35908 32276 35923 35924
subst 35907 32395 32276 35925 35904
* 148 1153
= 35892 35927
spec 26968 133 26969
spec 35928 1 35929
subst 35899 32395 35908 35924 35930
subst 35899 35908 32276 35923 35931
subst 35899 32276 32395 35926 35932
subst 35899 32395 148 35906 35933
mp 35885 35897 35934
intro 35935
mp 35896 5750 35936
intro 35937
gen 35938
mp 277 5750 35939
intro 35940
dne 35941
mp 35888 35890 35942
intro 35943
= 274 16587
imp 35945 89
all 35946
imp 35947 89
imp 35884 278
imp 35948 35949
imp 35949 35948
imp 35951 89
imp 35950 35952
= 1153 69
imp 35954 89
all 35955
imp 35956 89
imp 33409 89
imp 35958 3252
imp 35957 35959
imp 35959 35957
imp 35961 89
imp 35960 35962
imp 35963 89
imp 32574 35964
imp 33413 89
imp 35966 3134
imp 34074 35967
imp 35967 34074
imp 35969 89
imp 35968 35970
imp 35971 89
imp 3026 35972
all 35973
spec 1465 17 5750
spec 35974 1 35975
spec 35965 5 35976
mp 1455 35977 5750
mp 35950 5750 5750
intro 35979
intro 35980
mp 35953 35978 35981
intro 35982
dne 35983
subst 20130 59 400 5750 20132
subst 18327 59 64 23693 35985
spec 35866 17 5750
mp 1455 35987 5750
mp 1360 35988 5750
subst 3252 400 64 35986 35989
mp 35948 35984 35990
mp 35884 35991 5750
mp 278 35944 35992
intro 35993
dne 35994
mp 856 5750 35995
intro 35996
mp 856 5750 5750
intro 35998
mp 35884 35997 35999
intro 36000
dne 36001
= 1120 555
imp 36003 89
all 36004
imp 36005 89
spec 36004 1 5750
= 32517 1
subst 32518 274 5 5750 32520
subst 36008 69 548 5750 36009
= 1 32517
subst 36008 32501 32355 32516 32521
subst 36011 18624 32355 36012 32520
subst 32466 32355 18624 36013 32532
subst 32466 18624 548 36010 36014
subst 32464 1338 548 36015 32539
mp 35880 36007 36016
intro 36017
mp 36006 5750 36018
intro 36019
gen 36020
mp 855 36002 36021
intro 36022
dne 36023
mp 35883 5750 36024
intro 36025
gen 36026
mp 403 35879 36027
intro 36028
dne 36029
mp 1356 5750 36030
intro 36031
gen 36032
mp 303 5750 36033
intro 36034
dne 36035
intro 36036
mp 304 5750 5750
intro 36038
intro 36039
mp 1816 5750 36040
intro 36041
dne 36042
mp 304 36037 36043
intro 36044
mp 978 5750 5750
intro 36046
intro 36047
mp 1816 5750 36048
intro 36049
dne 36050
mp 978 36045 36051
intro 36052
mp 1817 36053 5750
mp 32443 5750 36054
intro 36055
gen 36056
mp 1819 35769 36057
intro 36058
dne 36059
mp 452 5750 36060
intro 36061
spec 97 17 5750
subst 533 51 1 30973 36063
mp 452 5750 36064
intro 36065
mp 764 36062 36066
intro 36067
dne 36068
intro 36069
intro 36070
intro 36071
intro 36072
imp 35772 404
imp 2187 36074
imp 265 36075
imp 1215 36076
spec 36077 1 5750
mp 459 36078 9810
intro 36079
gen 36080
mp 35755 36073 36081
intro 36082
gen 36083
intro 36084
gen 36085
mp 35763 35767 36086
mp 35746 35760 36087
gen 36088
mp 2415 35737 36089
intro 36090
mp 752 5750 5750
mp 2404 36092 5750
intro 36093
mp 2407 36091 36094
intro 36095
* 2521 908
s 36097
= 2719 36098
imp 36099 89
all 36100
imp 36101 89
* 1 36098
+ 36103 400
= 2357 36104
imp 36105 89
all 36106
imp 36107 89
imp 36108 89
imp 36102 36109
imp 36110 89
* 2521 555
s 36112
= 7 36113
imp 36114 89
all 36115
imp 36116 89
* 1 36113
+ 36118 5
= 726 36119
imp 36120 89
all 36121
imp 36122 89
imp 36123 89
imp 36117 36124
imp 36125 89
imp 36126 4473
imp 36111 36127
imp 11320 36128
* 2697 2357
s 36130
= 190 36131
imp 36132 89
all 36133
imp 36134 89
* 1 36131
+ 36136 17
= 2285 36137
imp 36138 89
all 36139
imp 36140 89
imp 36141 89
imp 36135 36142
imp 36143 89
* 2697 726
s 36145
= 7 36146
imp 36147 89
all 36148
imp 36149 89
* 1 36146
+ 36151 5
= 908 36152
imp 36153 89
all 36154
imp 36155 89
imp 36156 89
imp 36150 36157
imp 36158 89
= 5 70
imp 36159 36160
imp 36144 36161
imp 25024 36162
all 36163
= 5 274
imp 8806 36165
imp 2301 36166
imp 15675 36167
all 36168
all 36169
= 190 2303
imp 36171 89
all 36172
imp 36173 89
+ 2308 17
= 2292 36175
imp 36176 89
all 36177
imp 36178 89
imp 36179 89
imp 36174 36180
imp 36181 89
imp 2381 36165
imp 36182 36183
imp 2284 36184
all 36185
all 36186
imp 36170 36187
all 36188
* 51 2357
s 36190
= 190 36191
imp 36192 89
all 36193
imp 36194 89
* 1 36191
+ 36196 17
= 2285 36197
imp 36198 89
all 36199
imp 36200 89
imp 36201 89
imp 36195 36202
imp 36203 89
imp 2235 36160
imp 36204 36205
imp 22466 36206
all 36207
all 36208
ind 36170
= 8558 274
= 754 2222
imp 36212 89
all 36213
imp 36214 89
+ 2227 51
= 908 36216
imp 36217 89
all 36218
imp 36219 89
imp 36220 89
imp 36215 36221
imp 36222 89
* 51 908
s 36224
= 190 36225
imp 36226 89
all 36227
imp 36228 89
* 1 36225
+ 36230 17
= 2357 36231
imp 36232 89
all 36233
imp 36234 89
imp 36235 89
imp 36229 36236
imp 36237 89
= 7 36225
imp 36239 89
all 36240
imp 36241 89
+ 36230 5
= 2357 36243
imp 36244 89
all 36245
imp 36246 89
imp 36247 89
imp 36242 36248
imp 36249 89
imp 36250 125
imp 36238 36251
= 7 36191
imp 36253 89
all 36254
imp 36255 89
+ 36196 5
= 2285 36257
imp 36258 89
all 36259
imp 36260 89
imp 36261 89
imp 36256 36262
imp 36263 89
imp 36264 125
imp 36204 36265
all 36266
= 7 2287
imp 36268 89
all 36269
imp 36270 89
+ 2293 5
= 2292 36272
imp 36273 89
all 36274
imp 36275 89
imp 36276 89
imp 36271 36277
imp 36278 89
imp 36279 125
imp 2301 36280
all 36281
all 36282
= 2720 498
imp 36284 89
all 36285
imp 36286 89
imp 36287 89
imp 496 36288
imp 36289 89
= 2720 653
imp 36291 89
all 36292
imp 36293 89
imp 36294 89
imp 652 36295
imp 36296 89
imp 36297 125
imp 36290 36298
all 36299
all 36300
all 36301
spec 666 726 5750
spec 36302 555 36303
spec 36283 0 36304
spec 36267 1 36305
spec 36252 51 36306
mp 2235 36307 5750
mp 36223 36308 5750
subst 776 1 51 36309 9621
refl 8516
law 36311
subst 36211 51 1 36310 36312
= 1 8558
subst 36314 8516 17 19641 36312
subst 15029 8516 70 36313 36315
= 701 36191
imp 36317 89
all 36318
imp 36319 89
+ 36196 133
= 2285 36321
imp 36322 89
all 36323
imp 36324 89
imp 36325 89
imp 36320 36326
imp 36327 89
* 51 2285
s 36329
= 701 36330
imp 36331 89
all 36332
imp 36333 89
* 1 36330
+ 36335 133
= 2292 36336
imp 36337 89
all 36338
imp 36339 89
imp 36340 89
imp 36334 36341
imp 36342 89
= 7 36330
imp 36344 89
all 36345
imp 36346 89
+ 36335 5
= 2292 36348
imp 36349 89
all 36350
imp 36351 89
imp 36352 89
imp 36347 36353
imp 36354 89
imp 36355 1259
imp 36343 36356
* 51 2292
s 36358
= 190 36359
imp 36360 89
all 36361
imp 36362 89
* 1 36359
+ 36364 17
= 2720 36365
imp 36366 89
all 36367
imp 36368 89
imp 36369 89
imp 36363 36370
imp 36371 89
= 7 36359
imp 36373 89
all 36374
imp 36375 89
+ 36364 5
= 2720 36377
imp 36378 89
all 36379
imp 36380 89
imp 36381 89
imp 36376 36382
imp 36383 89
imp 36384 125
imp 36372 36385
all 36386
= 7 7307
imp 36388 89
all 36389
imp 36390 89
+ 7312 5
= 2749 36392
imp 36393 89
all 36394
imp 36395 89
imp 36396 89
imp 36391 36397
imp 36398 89
imp 36399 125
imp 7320 36400
all 36401
all 36402
= 2711 498
imp 36404 89
all 36405
imp 36406 89
imp 36407 89
imp 496 36408
imp 36409 89
= 2711 653
imp 36411 89
all 36412
imp 36413 89
imp 36414 89
imp 652 36415
imp 36416 89
imp 36417 125
imp 36410 36418
all 36419
all 36420
all 36421
spec 666 2357 5750
spec 36422 908 36423
spec 36403 0 36424
spec 36387 5 36425
spec 36357 17 36426
mp 36204 36427 5750
mp 36328 36428 5750
subst 1259 17 70 36316 36429
intro 36430
intro 36431
intro 36432
gen 36433
gen 36434
mp 36209 36210 36435
* 597 2292
s 36437
= 7 36438
imp 36439 89
all 36440
imp 36441 89
* 1 36438
+ 36443 5
= 2720 36444
imp 36445 89
all 36446
imp 36447 89
imp 36448 89
imp 36442 36449
imp 36450 89
imp 36451 89
all 36452
* 189 2720
s 36454
= 7 36455
imp 36456 89
all 36457
imp 36458 89
* 1 36455
+ 36460 5
= 2749 36461
imp 36462 89
all 36463
imp 36464 89
imp 36465 89
imp 36459 36466
imp 36467 89
imp 36468 89
all 36469
imp 36470 89
= 2711 354
imp 36472 89
all 36473
imp 36474 89
imp 36475 89
imp 343 36476
imp 36477 89
imp 36478 89
all 36479
imp 36480 89
all 36481
spec 371 2285 5750
spec 36482 2357 36483
spec 36471 17 36484
= 17 1151
= 7 5434
imp 36487 89
all 36488
imp 36489 89
+ 5439 5
= 2292 36491
imp 36492 89
all 36493
imp 36494 89
imp 36495 89
imp 36490 36496
imp 36497 89
imp 36498 89
all 36499
imp 30386 89
all 36501
imp 36502 89
= 2749 354
imp 36504 89
all 36505
imp 36506 89
imp 36507 89
imp 343 36508
imp 36509 89
imp 36510 89
all 36511
imp 36512 89
all 36513
spec 371 2357 5750
spec 36514 908 36515
spec 36503 133 36516
= 133 7203
= 754 28993
imp 36519 89
all 36520
imp 36521 89
= 59 29029
imp 36523 89
all 36524
imp 36525 89
= 1 28993
imp 764 36527
imp 36526 36528
all 36529
imp 36530 89
imp 36522 36531
imp 36532 89
imp 36533 89
= 1976 1978
* 1 2324
= 17 36536
imp 36533 36537
imp 36534 1259
imp 36539 89
imp 36538 36540
= 701 6689
imp 36542 89
all 36543
imp 36544 89
+ 6694 133
= 2292 36546
imp 36547 89
all 36548
imp 36549 89
imp 36550 89
imp 36545 36551
imp 36552 89
= 2719 2357
imp 36554 89
all 36555
imp 36556 89
= 4494 2285
imp 36558 89
all 36559
imp 36560 89
* 2521 2292
s 36562
= 190 36563
imp 36564 89
all 36565
imp 36566 89
* 1 36563
+ 36568 17
= 2720 36569
imp 36570 89
all 36571
imp 36572 89
imp 36573 89
imp 36567 36574
imp 36575 89
= 7 6778
imp 36577 89
all 36578
imp 36579 89
+ 6783 5
= 2720 36581
imp 36582 89
all 36583
imp 36584 89
imp 36585 89
imp 36580 36586
imp 36587 89
= 754 29029
imp 36589 89
all 36590
imp 36591 89
= 59 33822
imp 36593 89
all 36594
imp 36595 89
= 1 29029
imp 764 36597
imp 36596 36598
all 36599
imp 36600 89
imp 36592 36601
imp 36602 89
* 5 28993
= 1 36604
imp 36603 36605
imp 36603 89
imp 36607 776
imp 36608 89
imp 36606 36609
imp 36610 89
imp 36588 36611
imp 36576 36612
imp 36561 36613
= 2698 2292
imp 36615 89
all 36616
imp 36617 89
* 2697 2720
s 36619
= 190 36620
imp 36621 89
all 36622
imp 36623 89
* 1 36620
+ 36625 17
= 2749 36626
imp 36627 89
all 36628
imp 36629 89
imp 36630 89
imp 36624 36631
imp 36632 89
= 7 6897
imp 36634 89
all 36635
imp 36636 89
+ 6902 5
= 2749 36638
imp 36639 89
all 36640
imp 36641 89
imp 36642 89
imp 36637 36643
imp 36644 89
= 754 33822
imp 36646 89
all 36647
imp 36648 89
= 59 29057
imp 36650 89
all 36651
imp 36652 89
= 1 33822
imp 764 36654
imp 36653 36655
all 36656
imp 36657 89
imp 36649 36658
imp 36659 89
* 5 29029
= 1 36661
imp 36660 36662
imp 36660 89
imp 36664 776
imp 36665 89
imp 36663 36666
imp 36667 89
imp 36645 36668
imp 36633 36669
imp 36618 36670
all 36671
= 701 2720
imp 36673 89
all 36674
imp 36675 89
* 319 2749
s 36677
= 190 36678
imp 36679 89
all 36680
imp 36681 89
* 1 36678
+ 36683 17
= 2711 36684
imp 36685 89
all 36686
imp 36687 89
imp 36688 89
imp 36682 36689
imp 36690 89
* 820 2749
s 36692
= 7 36693
imp 36694 89
all 36695
imp 36696 89
* 1 36693
+ 36698 5
= 2711 36699
imp 36700 89
all 36701
imp 36702 89
imp 36703 89
imp 36697 36704
imp 36705 89
s 11057
= 754 36707
imp 36708 89
all 36709
imp 36710 89
+ 2285 148
s 36712
= 59 36713
imp 36714 89
all 36715
imp 36716 89
= 1 36707
imp 764 36718
imp 36717 36719
all 36720
imp 36721 89
imp 36711 36722
imp 36723 89
* 5 32136
= 1 36725
imp 36724 36726
imp 36724 89
imp 36728 776
imp 36729 89
imp 36727 36730
imp 36731 89
imp 36706 36732
imp 36691 36733
imp 36676 36734
all 36735
all 36736
spec 36737 148 5750
spec 36672 1 36738
spec 36614 17 36739
mp 36557 36740 5750
mp 36498 36741 5750
mp 36553 36742 5750
mp 36539 5750 5750
intro 36744
intro 36745
mp 36541 36743 36746
intro 36747
dne 36748
mp 36534 36749 5750
subst 1032 17 1 36750 8852
refl 1120
law 36752
subst 36535 1 17 36751 36753
* 599 2720
s 36755
= 190 36756
imp 36757 89
all 36758
imp 36759 89
* 1 36756
+ 36761 17
= 2749 36762
imp 36763 89
all 36764
imp 36765 89
imp 36766 89
imp 36760 36767
imp 36768 89
* 2521 2749
s 36770
= 701 36771
imp 36772 89
all 36773
imp 36774 89
* 1 36771
+ 36776 133
= 2711 36777
imp 36778 89
all 36779
imp 36780 89
imp 36781 89
imp 36775 36782
imp 36783 89
= 7 36563
imp 36785 89
all 36786
imp 36787 89
+ 36568 5
= 2720 36789
imp 36790 89
all 36791
imp 36792 89
imp 36793 89
imp 36788 36794
imp 36795 89
= 17 1978
imp 36796 36797
imp 36784 36798
imp 22741 36799
= 6547 2292
imp 36801 89
all 36802
imp 36803 89
* 2697 2711
s 36805
= 190 36806
imp 36807 89
all 36808
imp 36809 89
* 1 36806
+ 36811 17
= 6603 36812
imp 36813 89
all 36814
imp 36815 89
imp 36816 89
imp 36810 36817
imp 36818 89
= 7 36620
imp 36820 89
all 36821
imp 36822 89
+ 36625 5
= 2749 36824
imp 36825 89
all 36826
imp 36827 89
imp 36828 89
imp 36823 36829
imp 36830 89
= 5 17773
imp 36831 36832
imp 36819 36833
imp 36804 36834
all 36835
spec 36836 5 5750
spec 36800 1 36837
imp 7589 11411
imp 10156 36839
spec 16614 597 16615
spec 36840 908 36841
mp 10142 36842 10928
mp 36557 36843 5750
mp 16157 36838 36844
mp 36769 36845 5750
mp 36498 36846 5750
subst 1259 1120 7203 36754 36847
* 5 2324
= 133 36849
imp 36533 36850
imp 36534 1258
imp 36852 89
imp 36851 36853
* 4041 2720
s 36855
= 598 36856
imp 36857 89
all 36858
imp 36859 89
* 1 36856
+ 36861 148
= 2749 36862
imp 36863 89
all 36864
imp 36865 89
imp 36866 89
imp 36860 36867
imp 36868 89
* 6374 2749
s 36870
= 7 36871
imp 36872 89
all 36873
imp 36874 89
* 1 36871
+ 36876 5
= 2711 36877
imp 36878 89
all 36879
imp 36880 89
imp 36881 89
imp 36875 36882
imp 36883 89
* 17 28993
= 1 36885
imp 36603 36886
imp 36607 986
imp 36888 89
imp 36887 36889
imp 36890 89
imp 36884 36891
imp 36784 36892
imp 36561 36893
* 6409 2711
s 36895
= 7 36896
imp 36897 89
all 36898
imp 36899 89
* 1 36896
+ 36901 5
= 6603 36902
imp 36903 89
all 36904
imp 36905 89
imp 36906 89
imp 36900 36907
imp 36908 89
imp 36909 36668
imp 36819 36910
imp 36618 36911
all 36912
* 319 6603
s 36914
= 190 36915
imp 36916 89
all 36917
imp 36918 89
* 1 36915
+ 36920 17
= 6647 36921
imp 36922 89
all 36923
imp 36924 89
imp 36925 89
imp 36919 36926
imp 36927 89
* 820 6603
s 36929
= 7 36930
imp 36931 89
all 36932
imp 36933 89
* 1 36930
+ 36935 5
= 6647 36936
imp 36937 89
all 36938
imp 36939 89
imp 36940 89
imp 36934 36941
imp 36942 89
imp 36943 36732
imp 36928 36944
imp 36676 36945
all 36946
all 36947
spec 36948 148 5750
spec 36913 5 36949
spec 36894 133 36950
mp 36557 36951 5750
mp 36769 36952 5750
mp 36869 36953 5750
mp 36852 5750 5750
intro 36955
intro 36956
mp 36854 36954 36957
intro 36958
dne 36959
mp 36534 36960 5750
subst 7675 5 7203 36848 36961
mp 36518 5750 36962
intro 36963
= 36885 1
* 1120 2324
* 1976 28993
= 36967 1
* 400 36536
* 548 36604
= 36970 1978
mp 36538 5750 5750
intro 36972
intro 36973
mp 36541 36743 36974
intro 36975
dne 36976
mp 36533 36977 5750
subst 1032 17 36536 36978 8852
refl 36969
law 36980
subst 36971 36536 17 36979 36981
* 1 26493
+ 10915 27373
+ 36983 36984
= 1 36970
= 36970 1
+ 6195 19125
+ 1 36988
* 400 36989
+ 3458 3489
+ 5 36991
* 548 36992
= 36993 1
+ 36983 27373
+ 10915 36995
+ 27656 1
+ 3558 36997
+ 3558 1
+ 27656 36999
= 36998 37000
+ 20207 8
+ 20207 1
+ 5 37003
= 37002 37004
all 37005
spec 34 10915 5750
spec 37006 36983 37007
spec 37001 27373 37008
* 400 36988
+ 1120 37010
* 548 36991
+ 1976 37012
= 37013 1
+ 10915 37010
+ 3558 37012
= 37016 36999
= 37012 1
* 400 6195
* 400 19125
+ 37019 37020
* 548 3458
* 548 3489
+ 37022 37023
= 37024 1
+ 36983 37020
+ 27656 37023
= 37027 36997
= 37023 1
* 10915 548
spec 27012 548 27013
* 1120 548
* 1976 555
= 37033 17774
refl 37032
law 37035
subst 37034 1120 10915 27019 37036
= 1 37033
spec 18686 548 27024
subst 37038 37032 37020 37039 37036
subst 37029 37032 37030 37037 37040
subst 37029 37030 27373 37031 37041
refl 37026
law 37043
subst 37028 37020 27373 37042 37044
+ 1 37023
= 37024 37046
= 37022 1
* 1 6084
* 5 27334
= 37050 59
refl 37049
law 37052
subst 37051 6084 26493 27541 37053
* 10915 148
spec 27012 148 27013
* 1120 148
* 1976 400
= 37058 10915
refl 37057
law 37060
subst 37059 1120 10915 27019 37061
= 1 37058
spec 18686 148 27024
subst 37063 37057 37019 37064 37061
subst 37048 37057 37055 37062 37065
subst 37048 37055 37049 37056 37066
subst 37048 37049 36983 37054 37067
refl 37021
law 37069
subst 37047 37019 36983 37068 37070
subst 37025 37026 36995 37045 37071
+ 3458 1
* 548 37073
+ 37022 1978
= 37074 37075
spec 20400 6195 20401
spec 37076 19125 37077
subst 37018 37021 36995 37072 37078
refl 37015
law 37080
subst 37017 37010 36995 37079 37081
+ 1 37012
= 37013 37083
refl 37011
law 37085
subst 37084 1120 10915 27019 37086
subst 37014 37015 36996 37082 37087
spec 20400 1 20401
spec 12387 36988 37089
subst 36994 37011 36996 37088 37090
subst 36994 36996 36985 37009 37091
= 36604 1
+ 148 548
+ 51 37094
* 1 37095
+ 400 555
+ 51 37097
* 5 37098
= 37099 1
* 1 37094
+ 52 37101
* 5 37097
+ 4973 37103
= 37104 1
+ 1 37101
+ 5 37103
= 37107 8
* 5 3031
+ 3458 59
= 37109 37110
spec 73 148 19196
spec 37111 548 37112
refl 37106
law 37114
subst 37108 37101 36988 37113 37115
+ 1 37103
= 37104 37117
refl 37102
law 37119
subst 37118 52 1 8535 37120
subst 37105 37106 36989 37116 37121
spec 19195 37094 19197
subst 37100 37102 36989 37122 37123
= 36604 59
= 28993 1
+ 37094 51
+ 37097 51
= 37128 1
+ 148 19088
spec 10869 548 10875
+ 148 4792
+ 400 5137
= 37133 3031
refl 37132
law 37135
subst 37134 4792 19088 19094 37136
+ 37097 1
+ 400 6547
= 37138 37139
spec 10888 548 10889
spec 37140 51 37141
subst 37129 37132 37130 37137 37142
subst 37129 37130 37095 37131 37143
s 37094
= 1 37128
+ 37094 0
s 37147
+ 37097 0
s 37149
= 37150 214
add0 37094
law 37152
refl 37148
law 37154
subst 37151 37147 37094 37153 37155
addS 37094 0
law 37157
subst 37129 37148 37145 37156 37158
refl 37127
law 37160
subst 37146 37127 37145 37159 37161
= 28993 214
spec 19092 148 19093
refl 2324
law 37165
subst 37163 2323 37094 37164 37166
subst 37126 37145 37127 37162 37167
subst 37126 37127 37095 37144 37168
refl 36536
law 37170
subst 37125 2324 37095 37169 37171
subst 37093 37096 36989 37124 37172
subst 36971 36536 36989 37173 36981
subst 36987 36990 36985 37092 37174
subst 36986 36969 36985 37175 36981
* 10915 37095
* 3558 37098
= 37178 1
* 10915 51
* 10915 37094
+ 37180 37181
* 3558 51
* 3558 37097
+ 37183 37184
= 37185 1
+ 10915 37181
+ 3558 37184
= 37188 36999
= 37184 1
+ 37055 37030
* 3558 400
* 3558 555
+ 37192 37193
= 37194 1
+ 36983 37030
+ 27656 37193
= 37197 36997
refl 37196
law 37199
subst 37198 37030 27373 37031 37200
+ 1 37193
= 37194 37202
= 37192 1
subst 37204 37049 36983 37054 37056
refl 37191
law 37206
subst 37203 37055 36983 37205 37207
subst 37195 37196 36995 37201 37208
* 3558 3031
+ 37192 27010
= 37210 37211
all 28163
spec 74 10915 5750
spec 37213 148 37214
spec 37212 548 37215
subst 37190 37191 36995 37209 37216
refl 37187
law 37218
subst 37189 37181 36995 37217 37219
+ 1 37184
= 37185 37221
spec 53 10915 5750
refl 37182
law 37224
subst 37222 37180 10915 37223 37225
subst 37186 37187 36996 37220 37226
* 3558 252
+ 37183 27010
= 37228 37229
spec 37213 51 37214
spec 37230 37094 37231
subst 37179 37182 36996 37227 37232
subst 37179 36996 36985 37009 37233
* 10915 2324
* 3558 28993
= 37236 27010
refl 37235
law 37238
subst 37237 2324 37095 37169 37239
* 1 28993
= 36967 37241
refl 36966
law 37243
subst 37242 1120 10915 27019 37244
subst 36968 37235 37177 37240 37245
subst 36968 37177 36985 37234 37246
subst 36968 36985 36969 37176 37247
subst 36968 36969 7203 36982 37248
= 36885 37241
refl 36849
law 37251
subst 37250 5 1120 36847 37252
subst 36965 36966 7203 37249 37253
mp 36851 5750 5750
intro 37255
intro 37256
mp 36854 36954 37257
intro 37258
dne 37259
mp 36533 37260 5750
subst 7675 36849 7203 37254 37261
mp 36518 5750 37262
intro 37263
mp 36534 36964 37264
intro 37265
dne 37266
mp 36518 5750 37267
intro 37268
gen 37269
mp 36500 36517 37270
intro 37271
dne 37272
mp 36486 5750 37273
intro 37274
gen 37275
mp 36453 36485 37276
intro 37277
dne 37278
intro 37279
intro 37280
intro 37281
gen 37282
gen 37283
intro 37284
gen 37285
mp 36189 36436 37286
spec 36170 148 37287
spec 36164 133 37288
spec 36129 17 37289
spec 107 148 5750
mp 11310 37290 37291
mp 2265 37292 5750
mp 2280 37293 5750
intro 37294
intro 37295
intro 37296
intro 37297
intro 37298
intro 37299
gen 37300
gen 37301
gen 37302
gen 37303
gen 37304
gen 37305
gen 37306
gen 37307
gen 37308
mp 2404 36096 37309
intro 37310
mp 2160 5750 5750
mp 2194 5750 5750
mp 2202 5750 5750
mp 2211 37314 5750
intro 37315
mp 2214 37313 37316
intro 37317
mp 2217 37312 37318
intro 37319
mp 2220 37311 37320
intro 37321
imp 2187 452
imp 399 37323
imp 265 37324
imp 415 37325
all 37326
all 37327
imp 5770 37325
imp 2187 533
imp 9789 37330
imp 265 37331
imp 415 37332
all 37333
spec 37334 214 5750
spec 37329 1 37335
mp 5766 37336 5781
gen 37337
intro 37338
all 37329
imp 37327 37340
all 37341
imp 3814 2207
all 37343
ind 37327
mp 37344 37345 5811
imp 2187 1364
imp 3289 37347
imp 265 37348
imp 1215 37349
spec 37350 1 5750
mp 459 37351 35833
mp 265 37352 35829
imp 671 129
imp 897 37354
spec 145 17 8528
spec 37355 400 37356
= 25 189
imp 37358 89
all 37359
imp 37360 89
imp 207 129
imp 37361 37362
spec 145 214 8528
spec 37363 17 37364
spec 123 1 5750
mp 123 37365 37366
mp 459 37367 35833
mp 300 37357 37368
mp 24691 37369 5750
mp 13642 37353 37370
mp 2187 37371 35863
= 134 555
imp 37373 89
all 37374
imp 37375 89
imp 17668 31289
imp 978 37377
spec 37378 17 5750
mp 1455 37379 5750
= 149 555
imp 37381 89
all 37382
imp 37383 89
imp 10003 671
imp 3908 37385
spec 10006 133 10007
spec 37386 548 37387
imp 213 671
imp 3252 37389
spec 951 17 5750
spec 37390 133 37391
mp 1360 37392 5750
mp 13441 37393 7674
mp 4132 37388 37394
mp 37384 37395 5750
mp 37376 37380 37396
subst 3252 400 64 35986 37397
mp 35948 35984 37398
mp 35884 37399 5750
mp 278 35944 37400
intro 37401
dne 37402
mp 856 5750 37403
intro 37404
mp 35884 37405 35999
intro 37406
dne 37407
mp 855 37408 36021
intro 37409
dne 37410
mp 35883 5750 37411
intro 37412
gen 37413
mp 403 37372 37414
intro 37415
dne 37416
mp 1356 5750 37417
intro 37418
gen 37419
mp 303 5750 37420
intro 37421
dne 37422
intro 37423
mp 304 37424 36043
intro 37425
mp 978 37426 36051
intro 37427
mp 1817 37428 5750
mp 32443 5750 37429
intro 37430
gen 37431
mp 1819 35769 37432
intro 37433
dne 37434
mp 452 5750 37435
intro 37436
mp 764 37437 36066
intro 37438
dne 37439
intro 37440
intro 37441
intro 37442
intro 37443
imp 2187 404
imp 13642 37445
imp 265 37446
imp 1215 37447
spec 37448 1 5750
mp 459 37449 9810
intro 37450
gen 37451
mp 37334 37444 37452
intro 37453
gen 37454
intro 37455
gen 37456
mp 37342 37346 37457
mp 37328 37339 37458
intro 37459
gen 37460
gen 37461
mp 2211 37322 37462
intro 37463
imp 35839 89
imp 978 37465
spec 37466 1 5750
mp 978 37467 5750
= 2161 1736
imp 37469 89
all 37470
imp 37471 89
= 32065 5285
imp 37473 89
all 37474
imp 37475 89
imp 32084 32073
imp 37476 37477
spec 32087 375 32089
spec 37478 17 37479
* 375 32088
= 37481 1736
spec 37474 32088 5750
* 1736 375
= 37484 1
* 59 59
* 69 69
= 37487 1
* 133 69
= 37489 274
refl 83
law 37491
subst 37490 59 17 5750 37492
= 37487 32372
refl 37486
law 37495
subst 37494 59 17 5750 37496
subst 37488 83 1736 37493 37497
* 1 375
* 1 37499
= 1 37487
* 64 64
* 16587 16587
= 37503 1
* 5 64
* 1 37505
* 5 32329
= 37507 59
= 32329 1
* 64 5
spec 23687 5 23688
* 59 5
= 32337 2388
refl 37512
law 37514
subst 37513 59 64 23693 37515
= 1 32337
spec 84 5 27213
subst 37517 37512 37505 37518 37515
subst 37509 37512 37510 37516 37519
subst 37509 37510 37499 37511 37520
refl 37506
law 37522
subst 37508 37505 37499 37521 37523
spec 23687 64 23688
subst 37504 37506 37500 37524 37525
* 64 59
* 16587 69
= 37528 23685
refl 37527
law 37530
subst 37529 59 64 23693 37531
subst 37494 59 64 23693 37496
subst 37488 37527 37502 37532 37533
subst 37488 37502 37500 37526 37534
subst 37501 37486 37500 37535 37496
* 1 64
* 5 37537
* 5 16587
* 17 37539
= 37540 1
* 59 64
* 69 16587
= 37543 32324
refl 37542
law 37545
subst 37544 59 64 23693 37546
= 1 37543
spec 84 64 27213
subst 37548 37542 37538 37549 37546
subst 37541 37542 37502 37547 37550
subst 37541 37502 37506 37525 37551
subst 37541 37506 37500 37524 37552
* 5 32088
* 5 37554
* 17 375
* 17 37556
= 37557 70
= 37556 1
* 1 59
* 5 69
= 37561 59
refl 37560
law 37563
subst 37562 59 64 23693 37564
* 64 1
spec 23687 1 23688
* 59 1
* 69 5
= 37569 64
refl 37568
law 37571
subst 37570 59 64 23693 37572
= 1 37569
spec 84 1 27213
subst 37574 37568 37554 37575 37572
subst 37559 37568 37566 37573 37576
subst 37559 37566 37560 37567 37577
subst 37559 37560 37537 37565 37578
refl 37555
law 37580
subst 37558 37554 37537 37579 37581
* 17 70
= 32065 37583
spec 18629 5 18630
spec 37584 32088 37585
subst 37485 37555 37538 37582 37586
subst 37485 37538 37500 37553 37587
subst 37485 37500 37486 37536 37588
subst 37485 37486 1736 37498 37589
mp 37482 37483 37590
intro 37591
mp 37476 5750 37592
intro 37593
gen 37594
mp 303 5750 37595
intro 37596
dne 37597
mp 37472 37480 37598
mp 35845 37599 5750
mp 2165 37468 37600
intro 37601
dne 37602
intro 37603
mp 304 37604 36043
intro 37605
mp 978 37606 36051
intro 37607
mp 1817 37608 5750
mp 1663 5750 37609
intro 37610
gen 37611
mp 1819 35769 37612
intro 37613
dne 37614
mp 763 5750 37615
intro 37616
mp 763 5750 5750
intro 37618
mp 764 37617 37619
intro 37620
dne 37621
intro 37622
gen 37623
intro 37624
mp 2197 5750 37625
imp 13359 89
imp 972 37627
spec 210 51 5750
spec 37628 1 37629
mp 972 5750 5750
intro 37631
intro 37632
mp 977 5750 37633
intro 37634
dne 37635
mp 972 37630 37636
mp 13359 37637 30973
intro 37638
imp 2165 763
spec 37640 1 5750
mp 2184 37641 5750
mp 763 37639 37642
intro 37643
intro 37644
gen 37645
intro 37646
mp 2198 37626 37647
intro 37648
gen 37649
mp 2202 37464 37650
intro 37651
imp 2140 89
imp 2187 37653
imp 304 399
imp 399 304
imp 37656 89
imp 37655 37657
imp 37658 89
imp 978 37659
all 37660
imp 37661 89
imp 2187 37662
imp 37663 89
imp 660 37664
imp 8587 37665
imp 37654 89
imp 878 37667
imp 897 37668
all 37669
= 7 30201
imp 37671 89
all 37672
imp 37673 89
+ 30206 5
= 548 37675
imp 37676 89
all 37677
imp 37678 89
imp 37679 89
imp 37674 37680
imp 37681 89
imp 304 24337
imp 24337 304
imp 37684 89
imp 37683 37685
imp 37686 89
imp 978 37687
all 37688
imp 37689 89
imp 2187 37690
imp 37691 89
imp 37682 37692
imp 1302 37693
all 37694
imp 37670 37695
all 37696
imp 304 1004
imp 1004 304
imp 37699 89
imp 37698 37700
imp 37701 89
imp 978 37702
all 37703
imp 37704 89
imp 2187 37705
imp 37706 89
imp 30189 37707
imp 22416 37708
all 37709
ind 37670
spec 980 1 5750
mp 978 37712 5750
= 2161 51
imp 37714 89
all 37715
imp 37716 89
= 59 375
imp 37718 89
all 37719
imp 37720 89
= 70 1736
imp 37722 89
all 37723
imp 37724 89
imp 32073 852
imp 37725 37726
spec 859 32088 32446
spec 37727 51 37728
= 32088 32088
spec 37719 1 5750
refl 32088
law 37732
mp 37730 37731 37733
intro 37734
mp 37721 37729 37735
s 10898
= 754 37737
imp 37738 89
all 37739
imp 37740 89
* 1 37737
+ 37742 51
= 548 37743
imp 37744 89
all 37745
imp 37746 89
imp 37747 89
imp 37741 37748
imp 37749 89
= 190 37737
imp 37751 89
all 37752
imp 37753 89
+ 37742 17
= 548 37755
imp 37756 89
all 37757
imp 37758 89
imp 37759 89
imp 37754 37760
imp 37761 89
= 701 2237
imp 37763 89
all 37764
imp 37765 89
+ 2242 133
= 555 37767
imp 37768 89
all 37769
imp 37770 89
imp 37771 89
imp 37766 37772
imp 37773 89
= 7 2237
imp 37775 89
all 37776
imp 37777 89
+ 2242 5
= 555 37779
imp 37780 89
all 37781
imp 37782 89
imp 37783 89
imp 37778 37784
imp 37785 89
imp 37786 1259
imp 37774 37787
s 22106
= 190 37789
imp 37790 89
all 37791
imp 37792 89
* 1 37789
+ 37794 17
= 726 37795
imp 37796 89
all 37797
imp 37798 89
imp 37799 89
imp 37793 37800
imp 37801 89
= 7 37789
imp 37803 89
all 37804
imp 37805 89
+ 37794 5
= 726 37807
imp 37808 89
all 37809
imp 37810 89
imp 37811 89
imp 37806 37812
imp 37813 89
imp 37814 125
imp 37802 37815
all 37816
spec 35631 0 35652
spec 37817 5 37818
spec 37788 51 37819
mp 37762 37820 5750
mp 37750 37821 5750
subst 32073 5 51 37822 5750
mp 37717 37736 37823
mp 966 37713 37824
intro 37825
intro 37826
gen 37827
mp 2187 5750 37828
subst 852 5 51 37822 5750
mp 966 37713 37830
intro 37831
dne 37832
intro 37833
mp 37698 5750 37834
= 754 51
imp 37836 89
all 37837
imp 37838 89
spec 202 51 5750
= 8 51
imp 37841 89
all 37842
imp 37843 89
imp 129 972
imp 985 37845
all 37846
spec 146 753 5750
spec 37847 1 37848
spec 37846 51 37849
mp 972 37850 37636
= 2 51
imp 37852 89
all 37853
imp 37854 89
imp 112 129
imp 23792 37856
spec 145 0 8528
spec 37857 51 37858
mp 1004 37859 5750
spec 112 51 5750
mp 37855 37860 37861
mp 37844 37851 37862
mp 37839 37840 37863
intro 37864
dne 37865
intro 37866
mp 37699 37835 37867
intro 37868
intro 37869
gen 37870
mp 37704 37829 37871
intro 37872
intro 37873
intro 37874
gen 37875
mp 37710 37711 37876
imp 30269 89
all 37878
imp 735 89
all 37880
imp 37881 89
= 908 354
imp 37883 89
all 37884
imp 37885 89
imp 37886 89
imp 343 37887
imp 37888 89
imp 37889 89
all 37890
imp 37891 89
all 37892
spec 371 400 5750
spec 37893 148 37894
spec 37882 5 37895
imp 452 1498
imp 1498 452
imp 37898 89
imp 37897 37899
imp 37900 89
imp 978 37901
all 37902
imp 37903 89
imp 2168 37904
imp 37905 89
= 5 4672
imp 771 37907
imp 775 125
imp 37909 89
imp 37908 37910
= 190 822
imp 37912 89
all 37913
imp 37914 89
+ 827 17
= 555 37916
imp 37917 89
all 37918
imp 37919 89
imp 37920 89
imp 37915 37921
imp 37922 89
= 190 8740
imp 37924 89
all 37925
imp 37926 89
+ 8745 17
= 726 37928
imp 37929 89
all 37930
imp 37931 89
imp 37932 89
imp 37927 37933
imp 37934 89
* 2532 555
s 37936
= 7 37937
imp 37938 89
all 37939
imp 37940 89
* 1 37937
+ 37942 5
= 726 37943
imp 37944 89
all 37945
imp 37946 89
imp 37947 89
imp 37941 37948
imp 37949 89
= 1 4745
imp 1486 37951
imp 1490 776
imp 37953 89
imp 37952 37954
imp 37955 89
imp 37950 37956
imp 37935 37957
imp 24092 37958
* 4041 726
s 37960
= 7 37961
imp 37962 89
all 37963
imp 37964 89
* 1 37961
+ 37966 5
= 908 37967
imp 37968 89
all 37969
imp 37970 89
imp 37971 89
imp 37965 37972
imp 37973 89
= 754 599
imp 37975 89
all 37976
imp 37977 89
= 1 599
imp 764 37979
imp 34809 37980
all 37981
imp 37982 89
imp 37978 37983
imp 37984 89
* 5 597
= 1 37986
imp 37985 37987
imp 37985 89
imp 37989 776
imp 37990 89
imp 37988 37991
imp 37992 89
imp 37974 37993
imp 8779 37994
imp 24181 37995
all 37996
imp 2381 780
imp 2366 37998
imp 2284 37999
all 38000
all 38001
spec 38002 17 5750
spec 37997 1 38003
spec 37959 5 38004
mp 804 38005 5750
mp 30269 38006 5750
mp 37923 38007 5750
mp 37909 5750 5750
intro 38009
intro 38010
mp 37911 38008 38011
intro 38012
dne 38013
mp 775 38014 5750
subst 986 5 1 38015 8857
imp 304 9789
imp 9789 304
imp 38018 89
imp 38017 38019
imp 38020 89
imp 978 38021
all 38022
imp 38023 89
imp 2187 38024
imp 38025 89
imp 8765 38026
imp 14546 38027
spec 38028 1 5750
imp 7237 671
imp 20027 38030
spec 10006 189 10007
spec 38031 148 38032
mp 24812 38033 24818
mp 804 38034 5750
mp 14536 38029 38035
mp 30269 38036 5750
mp 2187 5750 5750
intro 38038
intro 38039
mp 37663 38037 38040
intro 38041
dne 38042
subst 2187 1 5 38016 38043
mp 2168 5750 38044
intro 38045
mp 37908 5750 5750
intro 38047
intro 38048
mp 37911 38008 38049
intro 38050
dne 38051
mp 771 38052 5750
subst 986 5 4672 38053 8857
= 324 5
imp 38055 89
all 38056
imp 38057 89
imp 38058 89
spec 2179 1 5750
spec 2178 189 38060
mp 2187 38061 38043
mp 771 38062 5750
spec 202 17 5750
imp 38058 24535
imp 24535 38058
imp 38066 89
imp 38065 38067
mp 37661 5750 5750
intro 38069
intro 38070
mp 37663 38037 38071
intro 38072
dne 38073
spec 37660 189 38074
mp 771 38075 5750
mp 38065 5750 5750
intro 38077
intro 38078
mp 38068 38076 38079
intro 38080
dne 38081
mp 38058 38082 5750
mp 24535 38064 38083
intro 38084
mp 38059 38063 38085
subst 2187 4672 5 38054 38086
mp 2168 5750 38087
intro 38088
mp 775 38046 38089
intro 38090
dne 38091
mp 2168 5750 38092
= 17 4745
imp 1486 38094
imp 1490 37
imp 38096 89
imp 38095 38097
imp 38098 89
imp 452 9789
imp 9789 452
imp 38101 89
imp 38100 38102
imp 38103 89
= 133 19581
imp 37985 38105
imp 37989 24375
imp 38107 89
imp 38106 38108
imp 38109 89
imp 533 24832
imp 24832 533
imp 38112 89
imp 38111 38113
imp 38114 89
imp 38110 38115
imp 38104 38116
imp 978 38117
imp 533 13642
imp 13642 533
imp 38120 89
imp 38119 38121
imp 38122 89
= 754 2521
imp 38124 89
all 38125
imp 38126 89
= 59 2697
imp 38128 89
all 38129
imp 38130 89
= 1 2521
imp 764 38132
imp 38131 38133
all 38134
imp 38135 89
imp 38127 38136
imp 38137 89
= 5 19587
imp 38138 38139
imp 38138 89
imp 38141 1945
imp 38142 89
imp 38140 38143
imp 38144 89
imp 304 24057
imp 24057 304
imp 38147 89
imp 38146 38148
imp 38149 89
imp 38145 38150
imp 38123 38151
imp 978 38152
all 38153
imp 452 3289
imp 3289 452
imp 38156 89
imp 38155 38157
imp 38158 89
= 754 2697
imp 38160 89
all 38161
imp 38162 89
= 59 2892
imp 38164 89
all 38165
imp 38166 89
imp 764 19089
imp 38167 38168
all 38169
imp 38170 89
imp 38163 38171
imp 38172 89
* 17 2521
= 5 38174
imp 38173 38175
imp 38173 89
imp 38177 1297
imp 38178 89
imp 38176 38179
imp 38180 89
= 8 2697
imp 38182 89
all 38183
imp 38184 89
imp 304 38185
imp 38185 304
imp 38187 89
imp 38186 38188
imp 38189 89
imp 38181 38190
imp 38159 38191
imp 978 38192
all 38193
all 38194
spec 1509 133 5750
spec 38195 5 38196
spec 38154 17 38197
spec 38118 1 38198
mp 978 38199 5750
imp 978 38104
all 38201
imp 38202 89
imp 2168 38203
imp 304 13642
imp 13642 304
imp 38206 89
imp 38205 38207
imp 38208 89
imp 978 38209
all 38210
imp 38211 89
imp 2187 38212
imp 38213 89
imp 8791 38214
imp 23178 38215
spec 38216 5 5750
imp 7579 10003
imp 10142 38218
spec 34774 319 34775
spec 38219 400 38220
mp 20027 38221 20037
mp 24092 38222 5750
mp 14546 38217 38223
mp 37935 38224 5750
mp 38202 5750 5750
intro 38226
intro 38227
mp 38204 38225 38228
intro 38229
dne 38230
spec 38201 1 38231
mp 978 38232 5750
mp 37659 38200 38233
= 701 37937
imp 38235 89
all 38236
imp 38237 89
+ 37942 133
= 726 38239
imp 38240 89
all 38241
imp 38242 89
imp 38243 89
imp 38238 38244
imp 38245 89
= 701 2252
imp 38247 89
all 38248
imp 38249 89
+ 2257 133
= 908 38251
imp 38252 89
all 38253
imp 38254 89
imp 38255 89
imp 38250 38256
imp 38257 89
= 1 19581
imp 37985 38259
imp 37989 986
imp 38261 89
imp 38260 38262
imp 38263 89
imp 37974 38264
imp 38258 38265
imp 24181 38266
= 190 36098
imp 38268 89
all 38269
imp 38270 89
+ 36103 17
= 2357 38272
imp 38273 89
all 38274
imp 38275 89
imp 38276 89
imp 38271 38277
imp 38278 89
* 6374 908
s 38280
= 7 38281
imp 38282 89
all 38283
imp 38284 89
* 1 38281
+ 38286 5
= 2357 38287
imp 38288 89
all 38289
imp 38290 89
imp 38291 89
imp 38285 38292
imp 38293 89
* 5 599
= 1 38295
imp 38138 38296
imp 38141 776
imp 38298 89
imp 38297 38299
imp 38300 89
imp 38294 38301
imp 38279 38302
imp 33092 38303
all 38304
* 319 2357
s 38306
= 190 38307
imp 38308 89
all 38309
imp 38310 89
* 1 38307
+ 38312 17
= 2285 38313
imp 38314 89
all 38315
imp 38316 89
imp 38317 89
imp 38311 38318
imp 38319 89
* 820 2357
s 38321
= 7 38322
imp 38323 89
all 38324
imp 38325 89
* 1 38322
+ 38327 5
= 2285 38328
imp 38329 89
all 38330
imp 38331 89
imp 38332 89
imp 38326 38333
imp 38334 89
imp 38335 780
imp 38320 38336
imp 30257 38337
all 38338
all 38339
spec 38340 133 5750
spec 38305 5 38341
spec 38267 17 38342
mp 24092 38343 5750
mp 37935 38344 5750
mp 38246 38345 5750
mp 38099 38234 38346
intro 38347
gen 38348
mp 37903 38093 38349
intro 38350
mp 37906 5750 38351
intro 38352
gen 38353
mp 37879 37896 38354
intro 38355
dne 38356
intro 38357
intro 38358
gen 38359
intro 38360
gen 38361
mp 37697 37877 38362
spec 37670 5 38363
spec 37666 1 38364
spec 107 5 5750
mp 8577 38365 38366
mp 361 38367 5750
mp 37654 38368 38040
intro 38369
dne 38370
intro 38371
intro 38372
intro 38373
gen 38374
gen 38375
gen 38376
gen 38377
mp 2194 37652 38378
intro 38379
imp 304 776
imp 776 304
imp 38382 89
imp 38381 38383
spec 1000 1 5750
spec 999 5 38385
mp 978 38386 5750
mp 992 38387 5750
mp 38381 5750 5750
intro 38389
intro 38390
mp 38384 38388 38391
intro 38392
dne 38393
mp 304 38394 5750
mp 776 5750 38395
intro 38396
imp 1772 304
imp 1424 38398
imp 38398 1424
imp 38400 89
imp 38399 38401
= 70 1151
imp 38403 89
all 38404
imp 38405 89
imp 32443 89
imp 38407 852
imp 38406 38408
imp 38408 38406
imp 38410 89
imp 38409 38411
imp 38412 89
imp 992 38413
spec 1465 1 5750
spec 1464 17 38415
spec 38414 5 38416
mp 978 38417 5750
mp 38399 5750 5750
intro 38419
intro 38420
mp 38402 38418 38421
intro 38422
dne 38423
spec 37727 69 37728
mp 37721 38425 37735
mp 2172 38426 5750
mp 1424 38424 38427
mp 1772 38428 5750
mp 304 38397 38429
intro 38430
dne 38431
mp 452 5750 38432
intro 38433
mp 452 5750 5750
intro 38435
mp 1772 38434 38436
intro 38437
dne 38438
= 32065 1243
imp 38440 89
all 38441
= 32076 400
imp 38443 89
all 38444
imp 38445 89
= 70 4941
imp 1360 24377
imp 24377 1360
imp 38449 89
imp 38448 38450
imp 3252 15029
imp 15029 3252
imp 38453 89
imp 38452 38454
imp 38455 89
imp 978 38456
imp 32574 38457
spec 1000 17 5750
spec 38458 133 38459
mp 1455 38460 5750
mp 32574 38461 5750
mp 38448 5750 5750
intro 38463
intro 38464
mp 38451 38462 38465
intro 38466
dne 38467
mp 1360 38468 5750
mp 24377 5750 38469
intro 38470
= 274 1379
imp 38472 89
all 38473
imp 38474 89
imp 1456 1360
imp 38475 38476
imp 38476 38475
imp 38478 89
imp 38477 38479
imp 1178 89
imp 38481 3252
imp 3373 38482
imp 38482 3373
imp 38484 89
imp 38483 38485
imp 38486 89
imp 32574 38487
spec 35974 5 35975
spec 38488 133 38489
mp 1455 38490 5750
mp 38477 5750 5750
intro 38492
intro 38493
mp 38480 38491 38494
intro 38495
dne 38496
spec 38473 1 5750
mp 38447 38498 5750
intro 38499
mp 38475 38497 38500
mp 1456 38501 5750
mp 1360 38471 38502
intro 38503
dne 38504
mp 278 5750 38505
intro 38506
mp 278 5750 5750
intro 38508
mp 1456 38507 38509
intro 38510
dne 38511
= 35892 548
imp 38513 89
all 38514
imp 38515 89
spec 38514 1 5750
subst 35901 384 400 5750 35905
subst 35899 32395 400 38518 35933
mp 38443 38517 38519
intro 38520
mp 38516 5750 38521
intro 38522
gen 38523
mp 277 38512 38524
intro 38525
dne 38526
intro 38527
= 133 214
imp 38529 89
all 38530
spec 219 17 5750
spec 33351 17 33356
mp 1828 38533 33358
mp 1449 5750 5750
intro 38535
intro 38536
mp 1454 5750 38537
intro 38538
dne 38539
mp 1449 38534 38540
mp 529 31829 38541
mp 31828 38542 31833
intro 38543
mp 1347 38532 38544
= 169 1379
* 169 214
* 1379 214
= 38547 38548
* 167 214
* 3522 214
= 38550 38551
= 167 3522
imp 38552 38553
* 3694 214
= 38555 242
= 3694 5
imp 38556 38557
all 38558
spec 250 169 5750
spec 38559 1379 38560
spec 38554 1 38561
* 167 1
* 3522 1
= 38563 38564
* 167 148
= 38566 1
* 5285 5
* 1379 133
* 35891 17
= 38570 1
= 27334 1
* 384 148
* 1243 400
= 38574 1
* 17 11914
* 3522 148
= 1 38577
= 38577 1
* 17 1243
* 133 6084
= 38581 274
spec 12369 133 12370
refl 38580
law 38584
subst 38582 1243 11914 38583 38585
* 133 1120
= 38564 38587
spec 18648 148 18649
spec 38588 133 38589
subst 38579 38580 38576 38586 38590
refl 38569
law 38592
subst 38578 38569 38576 38591 38593
* 1384 148
spec 32523 148 32524
= 38574 10915
refl 38573
law 38598
subst 38597 384 1384 19693 38599
subst 38575 38595 38576 38596 38600
subst 38575 38576 38569 38594 38601
= 27334 10915
subst 32097 384 400 5750 22933
refl 6084
law 38605
subst 38603 400 384 38604 38606
subst 38572 38573 38569 38602 38607
subst 38571 6084 38569 38608 5750
= 1 38570
* 148 1379
= 38611 1
* 4941 133
* 1379 1
* 17 1153
= 38614 38615
spec 18629 133 18630
spec 38616 133 38617
= 38566 6195
refl 32295
law 38620
subst 38619 169 4941 33045 38621
= 1 38566
* 148 70
= 38563 38624
spec 26968 5 26969
spec 38625 133 38626
subst 38623 32295 32288 38627 38621
subst 38612 32295 38613 38622 38628
subst 38612 38613 32269 38618 38629
* 133 169
* 148 167
= 38632 1153
refl 38631
law 38634
subst 38633 169 4941 33045 38635
spec 35928 5 35929
subst 38571 38631 32288 38636 38637
subst 38571 32288 32269 38630 38638
refl 38568
law 38640
subst 38610 38568 32269 38639 38641
subst 38567 38613 32269 38618 38622
subst 38567 32269 38568 38642 38643
subst 38567 38568 38569 38609 38644
subst 38565 133 214 5750 38645
mp 38549 38562 38646
mp 38546 5750 38647
intro 38648
gen 38649
mp 38531 38545 38650
intro 38651
dne 38652
mp 38447 38528 38653
mp 38446 5750 38654
intro 38655
gen 38656
mp 38442 5750 38657
intro 38658
dne 38659
mp 32069 5750 38660
intro 38661
gen 38662
mp 451 38439 38663
intro 38664
dne 38665
mp 2165 37468 38666
mp 89 5750 38667
intro 38668
spec 32234 1 5750
spec 219 5 5750
spec 7665 5 7666
spec 33351 5 33356
mp 1828 38673 33358
mp 985 38674 35812
mp 261 38672 38675
subst 986 5 0 5750 8857
mp 32043 38676 38677
intro 38678
mp 1719 38671 38679
= 69 148
* 69 214
* 148 214
= 38682 38683
* 384 214
= 38685 25100
= 384 400
imp 38686 38687
* 1243 214
= 38689 242
= 1243 5
imp 38690 38691
all 38692
spec 250 69 5750
spec 38693 148 38694
spec 38688 1 38695
= 1338 1120
= 32338 1
* 1736 5
* 5285 17
= 38700 1
= 6084 1120
subst 38702 133 17 24385 18704
subst 38701 1243 167 38703 5750
= 1 38700
* 17 69
* 133 384
= 38707 274
refl 38706
law 38709
subst 38708 69 16587 18638 38710
spec 32396 5 32397
subst 38701 38706 32329 38711 38712
subst 38701 32329 32261 32347 38713
refl 38699
law 38715
subst 38705 38699 32261 38714 38716
subst 38698 32335 32261 32336 32342
subst 38698 32261 38699 38717 38718
subst 38698 38699 167 38704 38719
subst 38697 17 214 5750 38720
mp 38684 38696 38721
mp 38681 5750 38722
intro 38723
gen 38724
mp 34127 38680 38725
intro 38726
dne 38727
mp 449 38670 38728
intro 38729
subst 404 5 17 5750 38730
mp 1360 5750 38731
mp 89 5750 38732
intro 38733
gen 38734
mp 2171 5750 38735
intro 38736
dne 38737
mp 89 5750 38738
intro 38739
mp 1706 38669 38740
intro 38741
dne 38742
intro 38743
intro 38744
gen 38745
intro 38746
intro 38747
intro 38748
gen 38749
gen 38750
mp 2180 38380 38751
intro 38752
mp 848 5750 5750
mp 948 5750 5750
mp 1578 5750 5750
mp 1815 5750 5750
mp 2145 38757 5750
intro 38758
mp 2148 38756 38759
intro 38760
mp 2151 38755 38761
intro 38762
mp 2154 38754 38763
intro 38764
mp 2157 36092 38765
intro 38766
mp 2160 38753 38767
intro 38768
mp 265 7662 5750
= 2134 6
imp 38771 89
all 38772
imp 38773 89
imp 38774 972
spec 288 753 5750
spec 38775 1 38776
* 2118 1
= 38778 17
imp 38779 89
all 38780
imp 38781 89
= 38778 5
imp 38783 89
all 38784
imp 38785 89
imp 213 8862
imp 38786 38787
spec 951 2118 5750
spec 38788 5 38789
= 2134 133
imp 38791 89
all 38792
imp 38793 89
imp 38782 38794
imp 38794 38782
imp 38796 89
imp 38795 38797
imp 978 1471
spec 38799 2118 5750
mp 2133 38800 5750
mp 38796 5750 5750
intro 38802
intro 38803
mp 38798 38801 38804
intro 38805
dne 38806
mp 38794 38807 5750
mp 38782 38790 38808
mp 261 38672 5750
mp 32043 38810 38677
intro 38811
mp 1719 38809 38812
subst 8862 5 214 5750 38813
mp 38774 38777 38814
mp 972 37630 38815
mp 13359 38816 30973
intro 38817
mp 764 35768 38818
imp 142 7579
imp 23124 38820
spec 7592 5 7593
spec 38821 17 38822
imp 129 7579
imp 23002 38824
spec 7592 1 7593
spec 38825 5 38826
imp 399 89
spec 594 133 32218
= 59 8003
imp 38830 89
all 38831
imp 38832 89
= 70 156
imp 38834 89
all 38835
imp 38836 89
imp 38837 852
imp 2035 38838
spec 1099 1 5750
spec 1098 5 38840
spec 38839 51 38841
mp 304 38842 5750
subst 33952 33948 6186 33951 33963
subst 33947 6186 33948 38844 33965
subst 15029 6 33948 38845 5750
imp 533 9789
imp 9789 533
imp 38848 89
imp 38847 38849
imp 38850 89
imp 978 38851
spec 38852 1 5750
mp 978 38853 5750
mp 1468 5750 5750
intro 38855
intro 38856
mp 1470 38854 38857
intro 38858
dne 38859
mp 399 38860 5750
subst 852 17 33948 38846 38861
mp 38833 38843 38862
mp 966 37713 38863
intro 38864
mp 38828 38829 38865
mp 7237 38827 38866
spec 951 1 5750
spec 950 5 38868
mp 304 38869 5750
= 2134 189
imp 38871 89
all 38872
imp 38873 89
spec 38775 5 38776
= 38778 133
imp 38876 89
all 38877
imp 38878 89
spec 38788 17 38789
= 2134 148
imp 38881 89
all 38882
imp 38883 89
imp 38879 38884
imp 38884 38879
imp 38886 89
imp 38885 38887
spec 38852 2118 5750
mp 2133 38889 5750
mp 38886 5750 5750
intro 38891
intro 38892
mp 38888 38890 38893
intro 38894
dne 38895
mp 38884 38896 5750
mp 38879 38880 38897
mp 1347 38898 35816
subst 8862 17 6 5750 38899
mp 38874 38875 38900
mp 985 38674 38901
mp 261 38672 38902
mp 32043 38903 38677
intro 38904
mp 1719 38870 38905
mp 225 38867 38906
mp 4381 38823 38907
subst 1032 17 6 5750 8852
spec 123 5 5750
subst 142 6 17 38909 38910
mp 411 38908 38911
intro 38912
mp 304 38913 36043
intro 38914
mp 978 38915 36051
intro 38916
mp 1817 38917 5750
mp 1679 5750 38918
intro 38919
gen 38920
mp 1819 38819 38921
intro 38922
dne 38923
mp 3393 5750 38924
intro 38925
gen 38926
mp 217 38770 38927
intro 38928
dne 38929
intro 38930
intro 38931
intro 38932
gen 38933
gen 38934
mp 2145 38769 38935
intro 38936
imp 2126 89
imp 978 38938
imp 38939 89
imp 38940 89
all 38941
= 2118 51
imp 38943 89
spec 1821 2118 5750
= 51 2118
spec 37628 2118 37629
spec 123 753 5750
mp 2122 38947 38948
subst 2127 2118 51 5750 8664
mp 38946 38949 38950
intro 38951
mp 38944 38945 38952
imp 2127 89
= 1584 2118
imp 38955 89
all 38956
imp 38957 89
= 2118 1805
imp 38959 89
all 38960
imp 38961 89
spec 2116 2118 5750
* 753 51
+ 38964 51
= 2118 38965
spec 38960 51 5750
= 1 38965
= 38965 1
= 38965 6160
= 38964 1
* 6163 51
= 38972 1
spec 6185 51 6192
subst 38973 9523 6163 9535 38974
= 38964 52
refl 38964
law 38977
subst 38976 753 6163 6212 38978
subst 38971 38972 6163 38975 38979
refl 38965
law 38981
subst 38970 38964 6163 38980 38982
subst 38969 8610 8604 8617 38983
subst 38968 38965 8604 38984 38982
subst 8644 8604 38965 38985 8667
mp 38966 38967 38986
intro 38987
mp 38962 38963 38988
subst 2126 1 753 5750 5750
mp 38958 38989 38990
intro 38991
dne 38992
intro 38993
= 8 753
imp 38995 89
all 38996
imp 38997 89
spec 234 753 22358
= 7 2118
imp 39000 89
all 39001
imp 39002 89
spec 288 1 5750
spec 287 753 39004
= 8 2118
imp 39006 89
all 39007
imp 39008 89
spec 231 1 5750
spec 230 2118 39010
= 2118 0
imp 39012 89
spec 950 2118 38868
mp 2126 39014 5750
= 0 2118
= 252 2118
imp 39017 89
all 39018
imp 39019 89
spec 7665 2118 7666
spec 256 753 5750
mp 39020 39021 39022
subst 2127 2118 0 5750 8664
mp 39016 39023 39024
intro 39025
mp 39013 39015 39026
mp 39009 39011 39027
mp 38954 39028 5750
mp 39003 39005 39029
mp 38998 38999 39030
mp 972 39031 37636
mp 1789 38994 39032
mp 2133 5750 39033
intro 39034
subst 978 1 2118 5750 5750
mp 2133 5750 39036
intro 39037
mp 38954 39035 39038
intro 39039
dne 39040
intro 39041
mp 2126 5750 5750
intro 39043
intro 39044
mp 38939 5750 39045
intro 39046
dne 39047
mp 2126 39042 39048
intro 39049
mp 38939 5750 36048
intro 39051
dne 39052
mp 978 39050 39053
intro 39054
mp 38940 39055 5750
mp 2133 5750 39056
intro 39057
gen 39058
mp 38942 38953 39059
intro 39060
dne 39061
mp 2133 38937 39062
intro 39063
spec 2113 1 5750
mp 2110 5750 5750
intro 39066
intro 39067
mp 2112 39065 39068
intro 39069
dne 39070
mp 2108 39071 5750
spec 1593 1 5750
mp 1590 5750 5750
intro 39074
intro 39075
mp 1592 39073 39076
intro 39077
dne 39078
mp 1588 39079 5750
mp 1583 39072 39080
intro 39081
intro 39082
gen 39083
mp 2117 39064 39084
intro 39085
imp 30941 89
all 39087
imp 39088 89
spec 1807 5 5750
= 1 7690
= 7690 1
= 7690 30971
imp 31015 763
= 133 1579
imp 39095 89
all 39096
imp 39097 89
imp 39098 89
all 39094
imp 39099 39100
imp 39100 39099
imp 39102 89
imp 39101 39103
spec 2088 17 5750
mp 39101 5750 5750
intro 39106
intro 39107
mp 39104 39105 39108
intro 39109
dne 39110
mp 39099 39111 5750
spec 39094 1 39112
mp 30957 39113 5750
subst 776 1 51 39114 9621
subst 39093 51 1 39115 30975
subst 39092 30923 17 31078 39116
subst 39091 2091 17 39117 30975
mp 30968 39090 39118
intro 39119
mp 1809 5750 39120
intro 39121
gen 39122
mp 30959 30964 39123
intro 39124
dne 39125
mp 39089 5750 39126
intro 39127
gen 39128
mp 30936 30938 39129
intro 39130
dne 39131
intro 39132
mp 2109 5750 39133
= 17 1579
imp 39135 89
all 39136
imp 39137 89
imp 39138 89
subst 986 5 1805 5750 8857
spec 2103 1 5750
subst 2081 1805 5 39140 39141
mp 39139 5750 39142
intro 39143
gen 39144
mp 2107 5750 39145
intro 39146
dne 39147
intro 39148
mp 2110 39134 39149
intro 39150
gen 39151
mp 2114 39086 39152
intro 39153
spec 2097 1 5750
imp 2102 2096
imp 2096 2102
imp 39157 89
imp 39156 39158
spec 1593 1805 5750
mp 39156 5750 5750
intro 39161
intro 39162
mp 39159 39160 39163
intro 39164
dne 39165
mp 2102 39166 5750
mp 2096 39155 39167
intro 39168
gen 39169
mp 2104 39154 39170
intro 39171
= 1584 7690
imp 39173 89
spec 2094 5 5750
spec 39174 1 39175
mp 2092 39176 5750
mp 89 5750 39177
intro 39178
gen 39179
mp 2094 5750 39180
intro 39181
dne 39182
intro 39183
gen 39184
mp 2098 39172 39185
intro 39186
imp 225 89
+ 7691 1
= 39189 7690
imp 39190 89
all 39191
imp 39192 89
spec 202 2091 5750
+ 7690 1
= 39195 7690
imp 39196 89
all 39197
imp 39198 89
= 5319 5317
imp 39200 89
all 39201
imp 39202 89
= 8434 5
imp 39204 89
all 39205
imp 39206 89
= 5319 5
imp 39208 89
all 39209
imp 39210 89
imp 39207 39211
imp 39203 39212
= 7824 17
imp 39214 89
all 39215
imp 39216 89
imp 129 7958
imp 39217 39218
all 39219
s 2091
spec 146 39221 5750
spec 39220 2091 39222
spec 39213 2091 39223
+ 7975 1
= 39225 7690
imp 39226 89
all 39227
imp 39228 89
= 39189 7975
imp 39230 89
all 39231
imp 39232 89
= 5319 7976
imp 39234 89
all 39235
imp 39236 89
+ 7976 1
= 39238 5
imp 39239 89
all 39240
imp 39241 89
imp 39242 39211
imp 39237 39243
* 753 6
spec 39220 39245 39222
spec 39244 2091 39246
= 39221 39245
= 7691 1
imp 39249 39211
spec 131 39221 5750
spec 39250 39245 39251
+ 51 31091
+ 51 39253
= 1 7975
= 7975 1
* 6163 6186
= 8089 1
+ 6186 6186
= 8092 1
+ 5 6186
+ 51 39261
= 8095 252
spec 33894 5 33899
refl 39262
law 39265
subst 39263 39261 39253 39264 39266
+ 7991 1
= 39268 33893
spec 6229 5 6230
spec 39269 6186 39270
subst 39260 39262 39254 39267 39271
* 51 6186
+ 39273 39273
= 8107 1
+ 6186 39273
= 8111 39268
= 8106 1
+ 1601 2416
= 8115 1
+ 51 2416
= 8118 252
refl 39281
law 39283
subst 39282 2416 5 27253 39284
= 8115 31103
refl 39279
law 39287
subst 39286 1601 51 8125 39288
subst 39280 39281 6186 39285 39289
spec 8132 5 8138
subst 39278 39279 6186 39290 39291
refl 39276
law 39293
subst 39277 39273 6186 39292 39294
+ 1 8106
= 8107 39296
refl 39274
law 39298
subst 39297 39273 6186 39292 39299
subst 39275 39276 39259 39295 39300
spec 6185 6186 6192
subst 39258 39274 39259 39301 39302
subst 39258 39259 39254 39272 39303
* 6163 6
= 8153 6183
refl 39305
law 39307
subst 39306 6 6186 33965 39308
= 7975 4672
refl 39245
law 39311
subst 39310 753 6163 6212 39312
subst 39256 39305 39257 39309 39313
subst 39256 39257 39254 39304 39314
subst 39255 39245 39254 39315 39312
+ 39253 51
= 7983 1
+ 31091 51
+ 51 39319
= 7987 252
= 7986 1
+ 5 33948
= 8004 25
refl 39323
law 39325
subst 39324 33948 6186 33951 39326
+ 7978 1
+ 17 25
= 39328 39329
spec 19889 5 19890
spec 39330 51 39331
subst 39322 39323 39261 39327 39332
subst 39322 39261 39253 39264 39333
refl 39320
law 39335
subst 39321 39319 39253 39334 39336
+ 7979 1
+ 51 39328
= 39338 39339
spec 6229 31091 6230
spec 39340 51 39341
subst 39318 39320 39254 39337 39342
s 39253
= 1 7983
+ 39253 0
s 39346
= 8037 214
add0 39253
law 39349
refl 39347
law 39351
subst 39348 39346 39253 39350 39352
addS 39253 0
law 39354
subst 39318 39347 39344 39353 39355
refl 39317
law 39357
subst 39345 39317 39344 39356 39358
= 7691 214
= 7690 6160
subst 39361 2090 31091 31115 30975
subst 39092 39319 39253 39334 39362
refl 39221
law 39364
subst 39360 2091 39253 39363 39365
subst 39249 39344 39317 39359 39366
subst 39249 39317 39254 39343 39367
subst 39249 39254 39245 39316 39368
mp 39248 39252 39369
mp 39233 39247 39370
= 30923 7690
imp 39372 89
all 39373
imp 39374 89
= 39225 2090
imp 39376 89
all 39377
imp 39378 89
= 39238 5626
imp 39380 89
all 39381
imp 39382 89
= 30971 5
imp 39384 89
all 39385
imp 39386 89
imp 39387 39242
imp 39383 39388
* 753 597
+ 39390 1
= 39391 17
imp 39392 89
all 39393
imp 39394 89
= 39391 5
imp 39396 89
all 39397
imp 39398 89
imp 129 39399
imp 39395 39400
all 39401
spec 146 39245 5750
spec 39402 1584 39403
spec 39389 2091 39404
= 39238 2090
imp 39406 89
all 39407
imp 39408 89
imp 5797 39409
imp 1784 39410
= 30971 2090
imp 39412 89
all 39413
imp 39414 89
imp 129 39415
imp 1784 39416
all 39417
= 30971 169
imp 39419 89
all 39420
imp 39421 89
imp 129 39422
imp 1449 39423
all 39424
all 39425
spec 178 753 5750
spec 39426 753 39427
spec 39418 6 39428
spec 39411 1 39429
spec 107 753 5750
mp 1784 39430 39431
spec 594 5 32218
mp 39188 39433 5750
mp 207 39432 39434
mp 39379 39405 39435
imp 7676 39387
spec 131 1584 5750
spec 39437 2091 39438
mp 2092 39439 5750
mp 39375 39436 39440
mp 39229 39371 39441
mp 39193 39224 39442
spec 107 2091 5750
mp 39199 39443 39444
mp 39193 39194 39445
mp 89 5750 39446
intro 39447
+ 5627 1
= 39449 5626
imp 39450 89
all 39451
imp 39452 89
spec 202 2090 5750
imp 31088 89
all 39455
imp 39456 89
s 5316
+ 39458 1
= 39459 5316
imp 39460 89
all 39461
imp 39462 89
= 30992 5
imp 39464 89
all 39465
imp 39466 89
= 39459 5
imp 39468 89
all 39469
imp 39470 89
imp 39467 39471
imp 39463 39472
+ 11743 1
= 39474 17
imp 39475 89
all 39476
imp 39477 89
= 39474 5
imp 39479 89
all 39480
imp 39481 89
imp 129 39482
imp 39478 39483
all 39484
spec 146 5251 5750
spec 39485 2090 39486
spec 39473 2090 39487
= 30923 5626
imp 39489 89
all 39490
imp 39491 89
= 39449 2090
imp 39493 89
all 39494
imp 39495 89
= 39459 5626
imp 39497 89
all 39498
imp 39499 89
imp 39387 39471
imp 39500 39501
spec 39485 1584 39486
spec 39502 2090 39503
= 5251 1584
= 5627 1
imp 39506 39471
spec 131 5251 5750
spec 39507 1584 39508
= 1 2090
subst 39510 1584 2091 5750 7679
subst 39091 2091 39253 39363 30975
s 31091
= 1 7986
s 31117
+ 7978 0
s 39516
= 39517 214
refl 39515
law 39519
subst 39518 31117 31091 31119 39520
addS 31091 0
law 39522
subst 39322 39515 39513 39521 39523
refl 39319
law 39525
subst 39514 39319 39513 39524 39526
= 5627 214
refl 5251
law 39529
subst 39528 2090 31091 31115 39530
subst 39506 39513 39319 39527 39531
subst 39506 39319 39253 39334 39532
subst 39506 39253 2091 39512 39533
subst 39506 2091 1584 39511 39534
mp 39505 39509 39535
mp 39496 39504 39536
spec 39418 1 39428
spec 39417 5 39538
mp 1784 39539 39431
mp 225 39540 5750
mp 39492 39537 39541
mp 39453 39488 39542
spec 107 2090 5750
mp 39457 39543 39544
mp 39453 39454 39545
mp 89 5750 39546
intro 39547
mp 39188 39448 39548
intro 39549
dne 39550
intro 39551
gen 39552
gen 39553
mp 2095 39187 39554
intro 39555
imp 30957 1845
spec 1847 5 5750
spec 39557 1 39558
mp 1844 39559 5750
= 1584 17
imp 39561 89
all 39562
imp 39563 89
imp 39138 39564
imp 39564 39138
imp 39566 89
imp 39565 39567
spec 1593 5 5750
mp 39566 5750 5750
intro 39570
intro 39571
mp 39568 39569 39572
intro 39573
dne 39574
imp 212 39564
imp 39564 212
imp 39577 89
imp 39576 39578
= 1584 133
imp 39580 89
all 39581
imp 39582 89
imp 212 39583
imp 39583 212
imp 39585 89
imp 39584 39586
imp 39587 89
imp 30957 39588
imp 212 32443
imp 32443 212
imp 39591 89
imp 39590 39592
imp 39593 89
imp 2065 39594
all 39595
spec 2043 5 5750
spec 39596 753 39597
spec 39589 1 39598
mp 1844 39599 5750
mp 39576 5750 5750
intro 39601
intro 39602
mp 39579 39600 39603
intro 39604
dne 39605
mp 212 39606 5750
mp 39564 39575 39607
mp 39138 5750 39608
intro 39609
mp 213 39560 39610
intro 39611
gen 39612
intro 39613
mp 2084 5750 39614
imp 1844 89
all 39616
spec 1068 1 5750
spec 1067 753 39618
= 0 51
imp 24749 89
all 39621
imp 39622 89
spec 7665 51 7666
mp 39623 39624 31958
imp 30957 763
spec 39626 1 5750
mp 1844 39627 5750
imp 30957 212
all 39629
imp 39138 39630
imp 39630 39138
imp 39632 89
imp 39631 39633
spec 2079 5 5750
mp 39631 5750 5750
intro 39636
intro 39637
mp 39634 39635 39638
intro 39639
dne 39640
mp 39138 39641 5750
spec 39629 1 39642
mp 1844 39643 5750
subst 776 1 0 39644 9621
subst 7506 1 51 39628 39645
mp 39620 39625 39646
mp 89 5750 39647
intro 39648
gen 39649
mp 39617 39619 39650
intro 39651
dne 39652
intro 39653
intro 39654
mp 2085 39615 39655
intro 39656
gen 39657
mp 2089 39556 39658
intro 39659
+ 17 2090
+ 0 1584
= 39661 39662
imp 39663 89
all 39664
imp 39665 89
imp 39666 89
all 39667
imp 39668 89
+ 133 69
+ 0 70
= 39670 39671
imp 39672 89
all 39673
imp 39674 89
imp 39675 89
all 39676
imp 39677 89
imp 1064 212
all 39679
imp 265 39680
imp 39678 39681
spec 2071 1 5750
spec 2070 0 39683
spec 39682 753 39684
imp 1588 39669
spec 1186 753 5750
spec 39686 1 39687
mp 1589 5750 5750
intro 39689
intro 39690
mp 1592 39073 39691
intro 39692
dne 39693
mp 1583 39694 5750
mp 1588 39688 39695
mp 39669 39685 39696
= 6163 753
spec 1826 51 5750
subst 1789 753 6163 6212 8197
mp 39698 39699 39700
intro 39701
mp 1828 39697 39702
intro 39703
mp 2075 5750 39704
imp 39669 1588
spec 1116 753 5750
spec 39706 1 39707
+ 133 2090
= 39709 39662
imp 39710 89
all 39711
imp 39712 89
imp 39713 89
all 39714
imp 39715 89
+ 148 2090
+ 17 1584
= 39717 39718
imp 39719 89
all 39720
imp 39721 89
imp 39722 89
all 39723
imp 39724 89
spec 39629 1 5750
mp 1844 39726 5750
+ 133 1584
= 39661 39728
imp 39729 89
all 39730
imp 39731 89
imp 39732 89
all 39733
imp 39734 89
= 39709 39718
imp 39736 89
all 39737
imp 39738 89
imp 39739 89
all 39740
imp 39741 89
imp 39742 39735
all 39743
spec 1173 753 5750
spec 39744 1 39745
spec 39743 5 39746
+ 148 1584
= 39661 39748
imp 39749 89
all 39750
imp 39751 89
imp 39752 89
all 39753
imp 39754 89
imp 30957 39755
+ 400 274
= 1106 39757
imp 39758 89
all 39759
imp 39760 89
imp 39761 89
all 39762
imp 39763 89
imp 2065 39764
all 39765
spec 1294 5 5750
spec 39766 753 39767
spec 39756 1 39768
mp 1844 39769 5750
mp 39735 39747 39770
subst 39725 1 0 39727 39771
mp 39716 5750 39772
intro 39773
gen 39774
mp 39617 39619 39775
intro 39776
dne 39777
mp 39669 39708 39778
mp 1588 39079 39779
intro 39780
mp 2076 39705 39781
intro 39782
gen 39783
mp 2080 39660 39784
intro 39785
imp 1215 125
imp 1302 39787
imp 1137 39788
all 39789
spec 1915 5 5750
spec 39790 1 39791
spec 1913 17 39792
+ 400 169
= 39794 1284
imp 39795 89
all 39796
imp 39797 89
imp 39798 89
all 39799
imp 39800 89
+ 548 1153
= 1152 39802
imp 39803 89
all 39804
imp 39805 89
imp 39806 89
all 39807
imp 39808 89
+ 548 1151
= 39810 1154
imp 39811 89
all 39812
imp 39813 89
imp 39814 89
all 39815
imp 39816 89
imp 39817 1161
imp 39809 39818
+ 148 1976
+ 133 1978
= 39820 39821
imp 39822 89
all 39823
imp 39824 89
imp 39825 89
all 39826
imp 39827 89
+ 133 1976
+ 17 1978
= 39829 39830
imp 39831 89
all 39832
imp 39833 89
imp 39834 89
all 39835
imp 39836 89
= 39820 39830
imp 39838 89
all 39839
imp 39840 89
imp 39841 89
all 39842
imp 39843 89
imp 39837 39844
imp 39828 39845
all 39846
all 39847
spec 1149 5 5750
spec 39848 1 39849
spec 1147 133 39850
spec 39819 17 39851
imp 1031 7669
= 1034 400
imp 39854 89
all 39855
imp 39856 89
imp 39857 89
imp 459 39858
imp 39859 89
imp 529 39860
imp 39861 89
imp 39853 39862
imp 39863 89
= 1162 39802
imp 39865 89
all 39866
imp 39867 89
imp 39868 89
all 39869
imp 39870 89
imp 39864 39871
imp 1051 3020
= 1053 548
imp 39874 89
all 39875
imp 39876 89
imp 39877 89
imp 415 39878
imp 39879 89
imp 261 39880
imp 39881 89
imp 39873 39882
imp 39883 89
+ 555 274
= 1106 39885
imp 39886 89
all 39887
imp 39888 89
imp 39889 89
all 39890
imp 39891 89
imp 39884 39892
all 39893
spec 1294 133 5750
spec 39894 5 39895
spec 39872 1 39896
mp 2065 39897 5750
mp 39764 39852 39898
mp 39801 39899 5750
mp 1291 39793 39900
mp 2062 5750 5750
intro 39902
intro 39903
mp 2064 5750 39904
intro 39905
dne 39906
imp 7237 265
imp 7293 39908
spec 33354 189 33355
spec 39909 5 39910
imp 112 256
spec 196 0 5750
spec 39912 17 39913
mp 22416 39914 18197
mp 31992 39911 39915
mp 3393 39916 5750
mp 261 39907 39917
mp 415 5750 5750
intro 39919
intro 39920
mp 2060 39918 39921
intro 39922
dne 39923
mp 415 39901 39924
mp 3393 39925 5750
intro 39926
gen 39927
intro 39928
intro 39929
gen 39930
gen 39931
gen 39932
mp 2072 39786 39933
intro 39934
+ 148 169
= 39936 1107
imp 39937 89
all 39938
imp 39939 89
imp 39940 89
all 39941
imp 39942 89
+ 0 1153
= 1162 39944
imp 39945 89
all 39946
imp 39947 89
imp 39948 89
all 39949
imp 39950 89
imp 39951 856
spec 1116 5 5750
spec 39952 17 39953
+ 400 1151
= 39955 1154
imp 39956 89
all 39957
imp 39958 89
imp 39959 89
all 39960
imp 39961 89
+ 17 1118
= 39963 1121
imp 39964 89
all 39965
imp 39966 89
imp 39967 89
all 39968
imp 39969 89
imp 1137 39970
all 39971
spec 1173 5 5750
spec 39972 1 39973
spec 1171 17 39974
+ 400 1153
= 1162 39976
imp 39977 89
all 39978
imp 39979 89
imp 39980 89
all 39981
imp 39982 89
imp 1045 39983
imp 1051 7669
= 1053 400
imp 39986 89
all 39987
imp 39988 89
imp 39989 89
imp 415 39990
imp 39991 89
imp 261 39992
imp 39993 89
imp 39985 39994
imp 39995 89
+ 548 274
= 1106 39997
imp 39998 89
all 39999
imp 40000 89
imp 40001 89
all 40002
imp 40003 89
imp 39996 40004
all 40005
spec 1294 17 5750
spec 40006 5 40007
spec 39984 1 40008
mp 1064 40009 5750
mp 1291 39975 40010
subst 39962 1 0 5750 40011
mp 39943 39954 40012
intro 40013
mp 2036 5750 40014
imp 1031 212
= 1034 0
imp 40017 89
all 40018
imp 40019 89
imp 40020 89
imp 459 40021
imp 40022 89
imp 529 40023
imp 40024 89
imp 40016 40025
imp 40026 89
imp 40027 89
all 40028
imp 2028 89
all 40030
imp 40031 89
spec 1068 0 5750
spec 40032 5 40033
imp 1296 212
+ 1153 5
= 40036 0
imp 40037 89
all 40038
imp 40039 89
imp 40040 89
imp 1215 40041
imp 40042 89
imp 395 40043
imp 40044 89
imp 40035 40045
imp 40046 89
imp 40047 212
spec 2030 17 5750
spec 40048 1 40049
mp 40027 40050 5750
= 39955 39944
imp 40052 89
all 40053
imp 40054 89
imp 40055 89
all 40056
imp 40057 89
imp 40058 125
imp 125 40058
imp 40060 89
imp 40059 40061
= 17 148
imp 1296 40063
+ 1153 133
= 40065 400
imp 40066 89
all 40067
imp 40068 89
imp 40069 89
imp 4245 40070
imp 40071 89
imp 395 40072
imp 40073 89
imp 40064 40074
imp 40075 89
+ 548 1118
+ 0 1120
= 40077 40078
imp 40079 89
all 40080
imp 40081 89
imp 40082 89
all 40083
imp 40084 89
imp 40085 1259
imp 1259 40085
imp 40087 89
imp 40086 40088
imp 40089 89
imp 40047 40090
imp 40076 40091
= 5 400
imp 1944 40093
= 1951 548
imp 40095 89
all 40096
imp 40097 89
imp 40098 89
imp 547 40099
imp 40100 89
imp 1950 40101
imp 40102 89
imp 40094 40103
imp 40104 89
imp 1944 212
= 1964 0
imp 40107 89
all 40108
imp 40109 89
imp 40110 89
imp 1252 40111
imp 40112 89
imp 1950 40113
imp 40114 89
imp 40106 40115
imp 40116 89
+ 555 1976
+ 0 1978
= 40118 40119
imp 40120 89
all 40121
imp 40122 89
imp 40123 89
all 40124
imp 40125 89
imp 40126 125
imp 125 40126
imp 40128 89
imp 40127 40129
imp 40130 89
imp 40117 40131
imp 40105 40132
all 40133
= 5 548
imp 13680 40135
+ 1978 17
= 40137 555
imp 40138 89
all 40139
imp 40140 89
imp 40141 89
imp 719 40142
imp 40143 89
imp 31277 40144
imp 40145 89
imp 40136 40146
imp 40147 89
imp 13680 986
+ 1978 5
= 40150 133
imp 40151 89
all 40152
imp 40153 89
imp 40154 89
imp 7781 40155
imp 40156 89
imp 31277 40157
imp 40158 89
imp 40149 40159
imp 40160 89
+ 726 19223
+ 148 17773
= 40162 40163
imp 40164 89
all 40165
imp 40166 89
imp 40167 89
all 40168
imp 40169 89
imp 40170 125
imp 125 40170
imp 40172 89
imp 40171 40173
imp 40174 89
imp 40161 40175
imp 40148 40176
all 40177
all 40178
imp 13759 1945
+ 17773 17
= 40181 148
imp 40182 89
all 40183
imp 40184 89
imp 40185 89
imp 2620 40186
imp 40187 89
imp 31392 40188
imp 40189 89
imp 40180 40190
imp 40191 89
imp 13759 986
= 7 555
imp 40194 89
all 40195
imp 40196 89
+ 17773 5
= 40198 133
imp 40199 89
all 40200
imp 40201 89
imp 40202 89
imp 40197 40203
imp 40204 89
imp 31392 40205
imp 40206 89
imp 40193 40207
imp 40208 89
+ 400 17638
+ 148 20284
= 40210 40211
imp 40212 89
all 40213
imp 40214 89
imp 40215 89
all 40216
imp 40217 89
imp 40218 125
imp 125 40218
imp 40220 89
imp 40219 40221
imp 40222 89
imp 40209 40223
imp 40192 40224
all 40225
all 40226
all 40227
spec 1997 17 5750
spec 40228 133 40229
spec 40179 0 40230
spec 40134 5 40231
spec 40092 1 40232
mp 2011 40233 5750
mp 40027 40234 5750
mp 40059 5750 5750
intro 40236
intro 40237
mp 40062 40235 40238
intro 40239
dne 40240
= 39963 40078
imp 40242 89
all 40243
imp 40244 89
imp 40245 89
all 40246
imp 40247 89
imp 3252 40248
spec 1186 17 5750
spec 40249 133 40250
mp 1360 40251 5750
mp 40058 40241 40252
subst 1259 1 0 40051 40253
mp 1051 5750 40254
intro 40255
gen 40256
mp 40029 40034 40257
intro 40258
dne 40259
intro 40260
mp 2037 40015 40261
intro 40262
intro 40263
gen 40264
gen 40265
gen 40266
mp 2044 39935 40267
intro 40268
imp 1051 3728
+ 70 0
= 40271 0
imp 40272 89
all 40273
imp 40274 89
imp 40275 89
imp 261 40276
imp 40277 89
imp 261 40278
imp 40279 89
imp 40270 40280
imp 40281 89
= 2000 0
imp 40283 89
all 40284
imp 40285 89
imp 40286 89
imp 1910 40287
imp 40288 89
imp 529 40289
imp 40290 89
imp 1211 40291
imp 40292 89
imp 40027 125
imp 40293 40294
imp 1296 1051
= 1303 0
imp 40297 89
all 40298
imp 40299 89
imp 40300 89
imp 1302 40301
imp 40302 89
imp 395 40303
imp 40304 89
imp 40296 40305
imp 40306 89
imp 40047 125
imp 40307 40308
all 40309
all 40295
all 40311
spec 2016 0 5750
spec 40312 5 40313
spec 40310 1 40314
spec 40295 0 40315
mp 2028 40316 5750
mp 40270 5750 22367
mp 261 5750 5750
+ 35818 0
= 40320 0
spec 40273 0 5750
+ 12135 0
= 40323 1
+ 0 0
= 40323 22348
refl 40320
law 40327
subst 40326 35818 0 35820 40328
subst 40324 40325 0 24824 40329
mp 40321 40322 40330
intro 40331
mp 40275 40319 40332
intro 40333
intro 40334
mp 40279 40318 40335
intro 40336
mp 40282 40317 40337
intro 40338
gen 40339
gen 40340
mp 2031 40269 40341
intro 40342
imp 4245 2002
imp 40344 89
= 1303 400
imp 40346 89
all 40347
imp 40348 89
imp 40349 89
imp 1302 40350
imp 40351 89
imp 804 40347
imp 40353 89
imp 125 24376
+ 1151 133
= 40356 400
imp 40357 89
imp 3030 40358
imp 40359 89
+ 7203 148
= 40361 548
imp 40362 89
imp 15529 40363
imp 40364 89
+ 1118 1
= 40366 548
imp 40367 89
imp 7781 40368
imp 40369 89
imp 7675 89
imp 37 40371
imp 40372 89
imp 40370 40373
imp 40365 40374
+ 6333 400
= 40376 555
imp 40377 89
imp 15616 40378
imp 40379 89
+ 1976 1
= 40381 555
imp 40382 89
imp 40197 40383
imp 40384 89
imp 6017 89
imp 1258 40386
imp 40387 89
imp 40385 40388
imp 40380 40389
all 40390
+ 27155 17
= 40392 726
imp 40393 89
imp 2284 40394
imp 40395 89
+ 19223 1
= 40397 726
imp 40398 89
imp 7305 40399
imp 40400 89
= 148 5
imp 40402 1260
imp 40403 89
imp 40401 40404
imp 40396 40405
all 40406
all 40407
+ 20281 17
= 40409 908
imp 40410 89
imp 30257 40411
imp 40412 89
= 7 908
imp 40414 89
all 40415
imp 40416 89
+ 17638 1
= 40418 908
imp 40419 89
imp 40417 40420
imp 40421 89
imp 40422 1262
imp 40413 40423
all 40424
all 40425
all 40426
= 1244 2357
imp 40428 89
imp 804 40429
imp 40430 89
= 1253 2357
imp 40432 89
imp 1252 40433
imp 40434 89
imp 40435 1262
imp 40431 40436
all 40437
all 40438
all 40439
all 40440
spec 1269 400 5750
spec 40441 148 40442
spec 40427 5 40443
spec 40408 133 40444
spec 40391 1 40445
spec 40375 17 40446
mp 40360 40447 5750
mp 40354 40448 5750
mp 24375 5750 5750
intro 40450
intro 40451
mp 40355 40449 40452
intro 40453
dne 40454
intro 40455
mp 804 5750 5750
mp 40346 40457 5750
intro 40458
mp 40354 40456 40459
mp 24375 5750 40460
intro 40461
gen 40462
mp 40348 5750 40463
intro 40464
dne 40465
intro 40466
mp 40349 5750 5750
intro 40468
intro 40469
mp 40351 5750 40470
intro 40471
dne 40472
mp 40349 40467 40473
intro 40474
mp 1302 5750 5750
intro 40476
intro 40477
mp 40351 5750 40478
intro 40479
dne 40480
mp 1302 40475 40481
intro 40482
= 5 148
imp 1296 40484
imp 395 40352
imp 40486 89
imp 40485 40487
mp 40486 5750 5750
intro 40489
intro 40490
mp 40488 5750 40491
intro 40492
dne 40493
mp 1296 5750 7544
intro 40495
mp 7505 7513 40496
mp 395 40494 40497
mp 40352 40483 40498
intro 40499
mp 4245 5750 5750
mp 2001 40501 5750
intro 40502
mp 40345 40500 40503
mp 37 5750 40504
intro 40505
gen 40506
mp 2003 5750 40507
intro 40508
dne 40509
intro 40510
mp 2004 5750 5750
intro 40512
intro 40513
mp 2006 5750 40514
intro 40515
dne 40516
mp 2004 40511 40517
intro 40518
mp 1910 5750 5750
intro 40520
intro 40521
mp 2006 5750 40522
intro 40523
dne 40524
mp 1910 40519 40525
intro 40526
mp 2008 5750 5750
intro 40528
intro 40529
mp 2010 5750 40530
intro 40531
dne 40532
imp 31828 89
spec 7509 17 7510
mp 22416 40535 18197
subst 212 0 17 5750 7543
mp 1031 5750 40537
intro 40538
mp 40534 40536 40539
mp 529 40533 40540
mp 2007 40527 40541
mp 125 5750 40542
intro 40543
mp 1033 5750 5750
intro 40545
intro 40546
mp 1044 5750 40547
intro 40548
dne 40549
mp 1031 40550 5750
subst 776 1 133 40551 9621
mp 1999 5750 5750
intro 40553
intro 40554
mp 2010 5750 40555
intro 40556
dne 40557
mp 1031 40558 5750
subst 1259 133 1 40552 40559
mp 125 5750 40560
intro 40561
mp 1347 40544 40562
intro 40563
dne 40564
intro 40565
intro 40566
gen 40567
gen 40568
gen 40569
gen 40570
mp 2017 40343 40571
intro 40572
imp 1944 89
+ 148 19223
+ 17 17773
= 40575 40576
imp 40577 89
all 40578
imp 40579 89
imp 40580 89
all 40581
imp 40582 89
imp 7781 1259
imp 1529 40584
imp 40583 40585
+ 133 17638
+ 17 20284
= 40587 40588
imp 40589 89
all 40590
imp 40591 89
imp 40592 89
all 40593
imp 40594 89
imp 40197 125
imp 2620 40596
imp 40595 40597
all 40598
spec 1915 148 5750
spec 40599 5 40600
spec 40586 1 40601
= 1977 39830
imp 40603 89
all 40604
imp 40605 89
imp 40606 89
all 40607
imp 40608 89
+ 400 1978
= 39829 40610
imp 40611 89
all 40612
imp 40613 89
imp 40614 89
all 40615
imp 40616 89
+ 548 17773
= 40575 40618
imp 40619 89
all 40620
imp 40621 89
imp 40622 89
all 40623
imp 40624 89
+ 548 19223
= 40626 40576
imp 40627 89
all 40628
imp 40629 89
imp 40630 89
all 40631
imp 40632 89
imp 40633 40583
imp 40625 40634
+ 133 20284
= 40210 40636
imp 40637 89
all 40638
imp 40639 89
imp 40640 89
all 40641
imp 40642 89
= 40210 40588
imp 40644 89
all 40645
imp 40646 89
imp 40647 89
all 40648
imp 40649 89
imp 40595 40650
imp 40643 40651
all 40652
+ 148 17649
+ 133 21815
= 40654 40655
imp 40656 89
all 40657
imp 40658 89
imp 40659 89
all 40660
imp 40661 89
+ 133 17649
+ 17 21815
= 40663 40664
imp 40665 89
all 40666
imp 40667 89
imp 40668 89
all 40669
imp 40670 89
= 40654 40664
imp 40672 89
all 40673
imp 40674 89
imp 40675 89
all 40676
imp 40677 89
imp 40671 40678
imp 40662 40679
all 40680
all 40681
spec 1149 148 5750
spec 40682 5 40683
spec 40653 133 40684
spec 40635 1 40685
imp 13680 7669
= 40150 400
imp 40688 89
all 40689
imp 40690 89
imp 40691 89
imp 7781 40692
imp 40693 89
imp 31277 40694
imp 40695 89
imp 40687 40696
imp 40697 89
+ 17 19223
= 40699 40618
imp 40700 89
all 40701
imp 40702 89
imp 40703 89
all 40704
imp 40705 89
imp 40698 40706
spec 39894 148 39895
spec 40707 5 40708
mp 1962 40709 5750
mp 40617 40686 40710
+ 400 17773
= 40626 40712
imp 40713 89
all 40714
imp 40715 89
imp 40716 89
all 40717
imp 40718 89
+ 400 19223
= 40720 40576
imp 40721 89
all 40722
imp 40723 89
imp 40724 89
all 40725
imp 40726 89
imp 40727 40633
imp 40719 40728
+ 555 17638
= 40730 40636
imp 40731 89
all 40732
imp 40733 89
imp 40734 89
all 40735
imp 40736 89
= 40730 40588
imp 40738 89
all 40739
imp 40740 89
imp 40741 89
all 40742
imp 40743 89
imp 40595 40744
imp 40737 40745
all 40746
spec 40682 133 40683
spec 40747 17 40748
spec 40729 1 40749
mp 1986 40750 5750
+ 17 1976
= 40752 1979
imp 40753 89
all 40754
imp 40755 89
imp 40756 89
all 40757
imp 40758 89
+ 133 19223
= 40760 40576
imp 40761 89
all 40762
imp 40763 89
imp 40764 89
all 40765
imp 40766 89
+ 133 17773
= 40699 40768
imp 40769 89
all 40770
imp 40771 89
imp 40772 89
all 40773
imp 40774 89
imp 40767 40775
+ 17 17638
= 40777 40636
imp 40778 89
all 40779
imp 40780 89
imp 40781 89
all 40782
imp 40783 89
imp 40595 40784
all 40785
spec 1173 148 5750
spec 40786 1 40787
spec 40776 17 40788
imp 13680 1032
= 40150 148
imp 40791 89
all 40792
imp 40793 89
imp 40794 89
imp 7781 40795
imp 40796 89
imp 31277 40797
imp 40798 89
imp 40790 40799
imp 40800 89
= 40699 40712
imp 40802 89
all 40803
imp 40804 89
imp 40805 89
all 40806
imp 40807 89
imp 40801 40808
spec 40006 148 40007
spec 40809 1 40810
mp 1975 40811 5750
mp 40759 40789 40812
mp 39844 40751 40813
mp 40609 40711 40814
mp 39837 40602 40815
mp 1959 5750 5750
intro 40817
intro 40818
mp 1961 5750 40819
intro 40820
dne 40821
mp 1944 5750 31913
intro 40823
mp 31824 31827 40824
mp 1950 40822 40825
mp 547 5750 5750
intro 40827
intro 40828
mp 1957 40826 40829
intro 40830
dne 40831
mp 547 40816 40832
mp 1972 5750 5750
intro 40834
intro 40835
mp 1974 5750 40836
intro 40837
dne 40838
mp 1950 40839 40825
mp 1252 5750 5750
intro 40841
intro 40842
mp 1970 40840 40843
intro 40844
dne 40845
mp 1252 40833 40846
mp 125 5750 40847
intro 40848
mp 1963 5750 5750
intro 40850
intro 40851
mp 1974 5750 40852
intro 40853
dne 40854
mp 1944 40855 5750
subst 776 1 17 40856 9621
+ 400 1927
+ 148 48
= 40858 40859
imp 40860 89
all 40861
imp 40862 89
imp 40863 89
all 40864
imp 40865 89
imp 40866 24375
imp 24375 40866
imp 40868 89
imp 40867 40869
+ 548 1927
= 40871 1929
imp 40872 89
all 40873
imp 40874 89
imp 40875 89
all 40876
imp 40877 89
imp 40878 7675
imp 7675 40878
imp 40880 89
imp 40879 40881
imp 40882 89
spec 1942 133 5750
spec 40883 17 40884
mp 40867 5750 5750
intro 40886
intro 40887
mp 40870 40885 40888
intro 40889
dne 40890
+ 548 69
+ 400 70
= 40892 40893
imp 40894 89
all 40895
imp 40896 89
imp 40897 89
all 40898
imp 40899 89
subst 40900 148 0 5750 5750
mp 40866 40891 40901
subst 7675 17 1 40857 40902
mp 1946 5750 5750
intro 40904
intro 40905
mp 1961 5750 40906
intro 40907
dne 40908
mp 1944 40909 5750
subst 1259 133 1 40903 40910
mp 125 5750 40911
intro 40912
mp 40574 40849 40913
intro 40914
dne 40915
intro 40916
mp 1987 5750 40917
= 39829 1979
imp 40919 89
all 40920
imp 40921 89
imp 40922 89
all 40923
imp 40924 89
= 1977 39821
imp 40926 89
all 40927
imp 40928 89
imp 40929 89
all 40930
imp 40931 89
= 40626 40163
imp 40933 89
all 40934
imp 40935 89
imp 40936 89
all 40937
imp 40938 89
imp 40583 40633
imp 40939 40940
spec 40747 5 40748
spec 40941 17 40942
= 40699 40163
imp 40944 89
all 40945
imp 40946 89
imp 40947 89
all 40948
imp 40949 89
imp 40583 40950
spec 40786 5 40787
spec 40951 133 40952
mp 40617 40953 40710
mp 40932 40943 40954
subst 986 5 1 5750 8857
subst 40808 1 5 40956 40812
mp 40925 40955 40957
intro 40958
mp 1988 40918 40959
intro 40960
intro 40961
intro 40962
gen 40963
gen 40964
gen 40965
gen 40966
gen 40967
mp 1998 40573 40968
intro 40969
* 0 17
+ 148 40971
= 40972 1
= 1928 1
= 1928 134
refl 1929
law 40976
subst 40975 48 0 20045 40977
subst 40974 8159 17 8163 40978
subst 40973 1929 17 40979 5750
= 1 40972
= 40972 149
spec 49 5 5750
refl 1928
law 40984
subst 40982 1927 0 40983 40985
subst 40973 6237 133 6243 40986
subst 40981 1928 133 40987 40985
subst 7675 1928 17 40980 40988
mp 24375 5750 40989
intro 40990
gen 40991
mp 1932 5750 40992
intro 40993
dne 40994
mp 37 5750 40995
intro 40996
gen 40997
mp 1935 5750 40998
intro 40999
dne 41000
intro 41001
mp 1937 5750 41002
+ 148 1927
= 41004 1929
imp 41005 89
all 41006
imp 41007 89
imp 41008 89
all 41009
imp 41010 89
+ 17 1927
= 41012 1929
imp 41013 89
all 41014
imp 41015 89
imp 41016 89
all 41017
imp 41018 89
spec 1925 0 5750
spec 41019 5 41020
subst 41011 5 1 5750 41021
intro 41022
mp 1938 41003 41023
intro 41024
gen 41025
gen 41026
mp 1943 40970 41027
intro 41028
+ 5 12135
+ 5 70
= 41030 41031
imp 41032 89
all 41033
imp 41034 89
spec 1922 0 5750
+ 1 35818
= 41037 41037
spec 41033 0 5750
refl 41037
law 41040
mp 41038 41039 41041
intro 41042
mp 41035 41036 41043
intro 41044
gen 41045
gen 41046
mp 1926 41029 41047
intro 41048
imp 300 1259
imp 142 41050
spec 235 5 5750
spec 41051 1 41052
= 701 19668
imp 41054 89
all 41055
imp 41056 89
imp 41057 142
imp 1144 41058
+ 5 400
= 190 41060
imp 41061 89
all 41062
imp 41063 89
imp 41064 129
imp 39837 41065
all 41066
spec 1905 17 5750
spec 41067 5 41068
spec 41059 1 41069
mp 1161 41070 5750
= 134 1897
imp 41072 89
all 41073
imp 41074 89
imp 671 5797
imp 4245 41076
spec 8387 17 8388
spec 41077 42 41078
mp 1910 41079 5750
spec 41073 1 5750
spec 8007 1 8008
mp 33949 41081 41082
intro 41083
mp 41075 41080 41084
mp 1901 41071 41085
mp 129 41053 41086
= 7 1851
imp 41088 89
all 41089
imp 41090 89
= 190 19668
imp 41092 89
all 41093
imp 41094 89
imp 41095 129
imp 1137 41096
spec 41067 1 41068
spec 41097 5 41098
+ 148 1120
= 39963 41100
imp 41101 89
all 41102
imp 41103 89
imp 41104 89
all 41105
imp 41106 89
imp 1144 41107
= 40752 39821
imp 41109 89
all 41110
imp 41111 89
imp 41112 89
all 41113
imp 41114 89
imp 39837 41115
all 41116
spec 1173 17 5750
spec 41117 5 41118
spec 41108 1 41119
mp 1161 41120 5750
mp 1170 41099 41121
= 134 1851
imp 41123 89
all 41124
imp 41125 89
imp 671 207
imp 1302 41127
spec 5800 17 5801
spec 41128 18168 41129
mp 459 41130 5750
= 18 18168
spec 41124 5 5750
mp 41132 41133 19946
intro 41134
mp 41126 41131 41135
mp 41091 41122 41136
mp 225 41087 41137
intro 41138
intro 41139
intro 41140
gen 41141
gen 41142
gen 41143
mp 1916 41049 41144
intro 41145
+ 1897 1
= 41147 17
imp 41148 89
all 41149
imp 41150 89
= 701 1849
imp 41152 89
all 41153
imp 41154 89
= 33906 5
imp 41156 89
all 41157
imp 41158 89
imp 41159 5797
imp 41155 41160
spec 8387 42 8388
spec 41161 5 41162
mp 1901 41163 5750
imp 207 41159
imp 1137 41165
+ 17 400
+ 41167 1
= 41168 5
imp 41169 89
all 41170
imp 41171 89
imp 207 41172
imp 39837 41173
all 41174
spec 1895 17 5750
spec 41175 1 41176
spec 41166 5 41177
mp 1170 41178 41121
imp 308 459
spec 595 5 5750
spec 41180 1 41181
mp 221 41182 5750
mp 415 41179 41183
mp 41151 41164 41184
mp 24876 28537 41185
intro 41186
dne 41187
intro 41188
intro 41189
gen 41190
gen 41191
gen 41192
mp 1906 41146 41193
intro 41194
imp 5797 142
imp 24812 41196
spec 13214 6 13215
spec 41197 1 41198
mp 37361 41199 38910
mp 207 41200 5750
+ 27661 1
= 41202 17
imp 41203 89
all 41204
imp 41205 89
= 180 17
imp 41207 89
all 41208
imp 41209 89
= 41202 156
imp 41211 89
all 41212
imp 41213 89
+ 23203 1
= 41215 154
imp 41216 89
all 41217
imp 41218 89
= 155 5
imp 41220 89
all 41221
imp 41222 89
= 41215 5
imp 41224 89
all 41225
imp 41226 89
imp 41223 41227
imp 41219 41228
+ 23205 1
= 41230 17
imp 41231 89
all 41232
imp 41233 89
= 41230 5
imp 41235 89
all 41236
imp 41237 89
imp 129 41238
imp 41234 41239
all 41240
spec 146 1851 5750
spec 41241 25 41242
spec 41229 5 41243
= 41215 8016
imp 41245 89
all 41246
imp 41247 89
imp 10003 41248
imp 11306 41249
= 14559 511
imp 41251 89
all 41252
imp 41253 89
imp 129 41254
imp 11310 41255
all 41256
= 2704 133
imp 41258 89
all 41259
imp 41260 89
+ 548 17
+ 41262 1
= 41263 156
imp 41264 89
all 41265
imp 41266 89
imp 129 41267
imp 41261 41268
all 41269
all 41270
spec 165 17 5750
spec 41271 17 41272
spec 41257 133 41273
spec 41250 1 41274
mp 8587 41275 22680
spec 31165 1 31166
+ 154 1120
= 1119 41278
imp 41279 89
all 41280
imp 41281 89
imp 41282 89
all 41283
imp 41284 89
imp 41285 3252
imp 3252 41285
imp 41287 89
imp 41286 41288
+ 14558 1978
= 1977 41290
imp 41291 89
all 41292
imp 41293 89
imp 41294 89
all 41295
imp 41296 89
imp 41297 3134
imp 3134 41297
imp 41299 89
imp 41298 41300
imp 41301 89
+ 1870 17773
= 40760 41303
imp 41304 89
all 41305
imp 41306 89
imp 41307 89
all 41308
imp 41309 89
imp 41310 32694
imp 32694 41310
imp 41312 89
imp 41311 41313
imp 41314 89
all 41315
spec 1885 133 5750
spec 41316 17 41317
spec 41302 1 41318
mp 41286 5750 5750
intro 41320
intro 41321
mp 41289 41319 41322
intro 41323
dne 41324
= 1 156
refl 25
law 41327
subst 41326 25 5 5750 41328
subst 40609 5 25 41329 5750
mp 41285 41325 41330
mp 3252 41277 41331
mp 213 41332 5750
mp 671 41276 41333
mp 41214 41244 41334
= 156 1
imp 41336 41223
spec 131 25 5750
spec 41337 5 41338
mp 126 41339 5750
mp 41210 41335 41340
intro 41341
imp 7237 24379
spec 210 17 5750
spec 41343 5 41344
mp 3393 41345 5750
= 6237 1
= 6237 134
subst 41348 0 1 23902 28712
subst 41347 25 5 5750 41349
subst 15029 8159 5 41350 28713
mp 37 41346 41351
intro 41352
mp 213 41342 41353
mp 41206 5750 41354
intro 41355
gen 41356
mp 128 41201 41357
intro 41358
dne 41359
intro 41360
intro 41361
gen 41362
gen 41363
gen 41364
mp 1896 41195 41365
intro 41366
imp 40248 3252
spec 1116 17 5750
spec 41368 1 41369
+ 1870 1151
+ 6237 1153
= 41371 41372
imp 41373 89
all 41374
imp 41375 89
imp 41376 89
all 41377
imp 41378 89
+ 1851 1118
+ 8159 1120
= 41380 41381
imp 41382 89
all 41383
imp 41384 89
imp 41385 89
all 41386
imp 41387 89
= 1129 40078
imp 41389 89
all 41390
imp 41391 89
imp 41392 89
all 41393
imp 41394 89
imp 41388 41395
+ 1849 1976
+ 1851 1978
= 41397 41398
imp 41399 89
all 41400
imp 41401 89
imp 41402 89
all 41403
imp 41404 89
imp 41405 39828
all 41406
+ 1849 19223
+ 1851 17773
= 41408 41409
imp 41410 89
all 41411
imp 41412 89
imp 41413 89
all 41414
imp 41415 89
= 40575 40768
imp 41417 89
all 41418
imp 41419 89
imp 41420 89
all 41421
imp 41422 89
imp 41416 41423
all 41424
all 41425
spec 1863 17 5750
spec 41426 1 41427
spec 41407 0 41428
spec 41396 5 41429
+ 3730 1118
= 41431 1130
imp 41432 89
all 41433
imp 41434 89
imp 41435 89
all 41436
imp 41437 89
= 1 8159
refl 22356
law 41440
subst 41439 22356 5 25074 41441
spec 41108 8 41119
mp 1878 41443 5750
subst 41107 8 8 14510 41444
subst 41438 5 22356 41442 41445
mp 41379 41430 41446
mp 39951 41370 41447
intro 41448
mp 1879 5750 41449
= 41371 1163
imp 41451 89
all 41452
imp 41453 89
imp 41454 89
all 41455
imp 41456 89
+ 3730 1120
= 39963 41458
imp 41459 89
all 41460
imp 41461 89
imp 41462 89
all 41463
imp 41464 89
imp 41438 41465
spec 41117 8 41118
spec 41466 5 41467
+ 6239 1120
= 39963 41469
imp 41470 89
all 41471
imp 41472 89
imp 41473 89
all 41474
imp 41475 89
imp 41395 41388
imp 39828 41405
all 41478
imp 41423 41416
all 41480
all 41481
spec 1868 17 5750
spec 41482 1 41483
spec 41479 0 41484
spec 41477 5 41485
spec 40249 1 40250
mp 856 41487 5750
mp 39951 41486 41488
subst 41476 8 8 14510 41489
subst 41438 22356 5 25074 41490
mp 41457 41468 41491
intro 41492
mp 1880 41450 41493
intro 41494
gen 41495
gen 41496
gen 41497
mp 1886 41367 41498
intro 41499
+ 28942 1976
+ 27661 1978
= 41501 41502
imp 41503 89
all 41504
imp 41505 89
imp 41506 89
all 41507
imp 41508 89
+ 37094 19223
+ 23203 17773
= 41510 41511
imp 41512 89
all 41513
imp 41514 89
imp 41515 89
all 41516
imp 41517 89
+ 28942 7218
= 41519 41502
imp 41520 89
all 41521
imp 41522 89
spec 41516 5 5750
spec 41521 1 5750
= 41519 1
+ 17 1119
+ 400 7218
+ 133 41528
= 41529 1
+ 17 1121
+ 133 39820
= 41532 1
+ 10915 1851
+ 27661 1976
= 1 41535
= 41535 1
+ 1851 10915
+ 27661 3558
= 41539 1
+ 10915 133
+ 17 41541
+ 133 36999
+ 3558 134
= 41543 41544
spec 7999 10915 8000
spec 41545 133 41546
+ 133 10915
+ 17 41548
+ 148 3558
+ 133 41550
= 41551 134
spec 6143 10915 6144
refl 41549
law 41554
subst 41552 41548 41541 41553 41555
+ 133 149
= 41202 41557
spec 8019 133 8020
spec 41558 10915 41559
subst 41540 41549 41542 41556 41560
subst 41540 41542 41534 41547 41561
= 41535 41202
refl 1852
law 41564
subst 41563 1120 10915 27019 41565
subst 41537 41538 41534 41562 41566
subst 41536 1852 41534 41567 41565
= 41532 134
= 39820 1
= 39820 149
refl 1121
law 41572
subst 41571 1120 10915 27019 41573
subst 41570 41548 41541 41553 41574
refl 41531
law 41576
subst 41569 1121 41541 41575 41577
subst 41533 41542 41534 41547 41578
subst 41533 41534 1852 41568 41579
= 41529 134
refl 41527
law 41582
subst 41581 1119 1121 5750 41583
subst 41530 41531 1852 41580 41584
+ 3458 1849
= 1 41529
+ 3458 148
+ 17 41588
+ 17771 1
+ 133 41590
+ 17771 134
= 41591 41592
spec 7999 3458 8000
spec 41593 148 41594
= 41528 1
+ 148 3458
spec 10838 3458 10839
= 41528 3031
refl 1119
law 41600
subst 41599 1118 3458 20260 41601
subst 41596 41597 41588 41598 41602
subst 41581 1119 41588 41603 41583
subst 41530 41589 41586 41595 41604
subst 41587 41527 41586 41605 41583
+ 1849 3458
+ 28942 17771
= 41608 1
+ 17 41597
+ 400 17771
+ 133 41611
= 41612 134
refl 41610
law 41614
subst 41613 41597 41588 41598 41615
spec 28955 3458 28956
subst 41609 41610 41589 41616 41617
subst 41609 41589 41586 41595 41618
= 41519 28953
refl 1850
law 41621
subst 41620 1118 3458 20260 41622
subst 41526 41607 41586 41619 41623
subst 41526 41586 41527 41606 41624
subst 41526 41527 1852 41585 41625
mp 1853 41525 41626
intro 41627
mp 41523 41524 41628
intro 41629
mp 41518 5750 41630
intro 41631
gen 41632
mp 1124 5750 41633
intro 41634
dne 41635
mp 41509 5750 41636
intro 41637
gen 41638
mp 1127 5750 41639
intro 41640
dne 41641
intro 41642
gen 41643
gen 41644
gen 41645
gen 41646
mp 1869 41500 41647
intro 41648
= 41528 1979
imp 41650 89
all 41651
imp 41652 89
spec 40717 5 5750
spec 41651 1 5750
= 41527 41531
+ 1 41528
+ 1 39820
= 41657 41658
= 41528 39820
imp 41659 41660
+ 548 17601
+ 1 41662
= 41663 13
= 41662 5
imp 41664 41665
all 41666
spec 46 1119 5750
spec 41667 1121 41668
spec 41661 17 41669
= 1 41532
subst 41671 41531 41534 41579 41577
subst 41537 41534 41531 41672 41567
subst 41526 1852 41531 41673 5750
= 1 41519
subst 41675 1850 41586 41624 41622
subst 41530 41586 1850 41676 41605
subst 41530 1850 41531 41674 41677
mp 41656 41670 41678
mp 1122 41655 41679
intro 41680
mp 41653 41654 41681
intro 41682
mp 40719 5750 41683
intro 41684
gen 41685
mp 1855 5750 41686
intro 41687
dne 41688
mp 1986 5750 41689
intro 41690
gen 41691
mp 1858 5750 41692
intro 41693
dne 41694
intro 41695
gen 41696
gen 41697
gen 41698
gen 41699
mp 1864 41649 41700
intro 41701
spec 234 51 22358
spec 287 51 39004
mp 1841 5750 5750
intro 41705
intro 41706
mp 1843 5750 41707
intro 41708
dne 41709
mp 1828 41710 15270
mp 1832 5750 5750
intro 41712
intro 41713
mp 1839 41711 41714
intro 41715
dne 41716
mp 1832 41704 41717
mp 37844 41703 41718
mp 265 41719 23873
intro 41720
intro 41721
gen 41722
gen 41723
mp 1848 41702 41724
intro 41725
imp 415 1821
all 41727
all 41728
imp 5770 1821
spec 41728 214 5750
spec 41730 1 41731
mp 5766 41732 5781
gen 41733
intro 41734
all 41730
imp 41728 41736
all 41737
imp 3814 1821
all 41739
ind 41728
mp 41740 41741 5811
spec 1734 1 5750
imp 37627 972
imp 265 41744
spec 231 51 5750
spec 41745 1 41746
mp 265 41747 23873
refl 51
law 41749
subst 763 51 1 5750 41750
mp 763 5750 41751
intro 41752
mp 37627 41748 41753
mp 972 41743 41754
mp 1665 41755 5750
imp 978 1772
imp 41757 89
imp 41758 89
all 41759
imp 41760 89
imp 459 1821
spec 41762 1 5750
mp 415 41763 5750
mp 972 37630 5750
mp 13359 41765 30973
intro 41766
mp 764 41764 41767
imp 533 89
imp 978 41769
imp 41770 89
imp 41771 89
all 41772
imp 41773 89
spec 41772 1 5750
spec 35870 17 35871
mp 304 41776 5750
mp 2035 41777 5750
mp 452 36046 41778
intro 41779
mp 41758 41775 41780
intro 41781
intro 41782
mp 304 41783 36043
intro 41784
mp 978 41785 36051
intro 41786
mp 1817 41787 5750
mp 41774 5750 41788
intro 41789
gen 41790
mp 1819 41768 41791
intro 41792
dne 41793
intro 41794
mp 1725 5750 39921
intro 41796
dne 41797
mp 415 41795 41798
intro 41799
mp 1725 5750 37633
intro 41801
dne 41802
mp 972 41800 41803
intro 41804
mp 1726 5750 5750
intro 41806
intro 41807
mp 1728 5750 41808
intro 41809
dne 41810
mp 1726 41805 41811
intro 41812
mp 1728 5750 36040
intro 41814
dne 41815
mp 304 41813 41816
intro 41817
mp 1729 41818 5750
mp 41761 5750 41819
intro 41820
gen 41821
mp 1731 41756 41822
intro 41823
dne 41824
mp 1820 5750 41825
intro 41826
imp 92 89
imp 978 41828
imp 41829 89
spec 1818 1 5750
spec 92 1 5750
mp 92 36046 41832
intro 41833
mp 41830 41831 41834
intro 41835
mp 1820 5750 41836
intro 41837
mp 1665 41827 41838
intro 41839
dne 41840
mp 1820 5750 41841
intro 41842
imp 1795 2115
imp 41844 89
spec 1818 753 5750
mp 1795 5750 5750
spec 102 753 5750
subst 1588 0 1 23902 41848
mp 1588 41847 41849
intro 41850
mp 41845 41846 41851
intro 41852
mp 1820 5750 41853
intro 41854
mp 213 41843 41855
intro 41856
dne 41857
intro 41858
intro 41859
imp 1215 1821
spec 41861 1 5750
mp 459 41862 9810
intro 41863
gen 41864
mp 41728 41860 41865
intro 41866
gen 41867
intro 41868
gen 41869
mp 41738 41742 41870
mp 41729 41735 41871
mp 1822 41726 41872
intro 41873
mp 777 5750 5750
intro 41875
intro 41876
mp 779 5750 41877
intro 41878
dne 41879
imp 399 15029
imp 671 41881
spec 235 17 5750
spec 41882 51 41883
= 701 753
imp 41885 89
all 41886
imp 41887 89
= 598 6
imp 41889 89
all 41890
imp 41891 89
imp 41892 671
spec 288 17 5750
spec 41893 51 41894
= 189 753
imp 8156 7237
spec 131 189 5750
spec 41897 753 41898
= 319 1579
imp 41900 89
all 41901
imp 41902 89
imp 41903 41896
imp 41896 41903
imp 41905 89
imp 41904 41906
spec 1801 189 5750
mp 771 41908 5750
mp 41904 5750 5750
intro 41910
intro 41911
mp 41907 41909 41912
intro 41913
dne 41914
= 597 1579
imp 41916 89
all 41917
imp 41918 89
+ 214 214
= 319 41920
spec 41917 214 5750
s 1805
= 39221 1
+ 51 1579
+ 51 41925
+ 6 6
= 1 41927
= 41927 1
+ 252 252
= 39259 1
+ 1 252
+ 51 41932
= 39262 252
spec 19728 1 19730
refl 41933
law 41936
subst 41934 41932 41925 41935 41937
spec 6229 1 6230
spec 6228 252 41939
subst 41931 41933 41926 41938 41940
+ 252 214
+ 6186 6
= 41943 6226
= 6 1
spec 14 51 18182
= 1 33948
= 33948 1
s 22348
= 33954 214
refl 41949
law 41951
subst 41950 22348 1 22363 41952
addS 1 0
law 41954
subst 41948 41949 214 41953 41955
refl 6160
law 41957
subst 41947 6160 214 41956 41958
subst 41945 6160 252 41946 41959
refl 41942
law 41961
subst 41944 214 252 41960 41962
+ 1 6
= 41927 41964
refl 41920
law 41966
subst 41965 214 252 41960 41967
subst 41929 41942 41930 41963 41968
subst 41929 41930 41926 41941 41969
subst 41928 41920 41926 41970 41967
+ 41925 51
= 39317 1
+ 1579 51
+ 51 41974
= 39320 252
= 39319 1
+ 1 6160
= 39323 8
refl 41978
law 41980
subst 41979 6160 252 41946 41981
+ 31091 1
+ 5 8
= 41983 41984
spec 22 1 19740
spec 41985 51 41986
subst 41977 41978 41932 41982 41987
subst 41977 41932 41925 41935 41988
refl 41975
law 41990
subst 41976 41974 41925 41989 41991
+ 39253 1
+ 51 41983
= 41993 41994
spec 6229 1579 6230
spec 41995 51 41996
subst 41973 41975 41926 41992 41997
s 41925
= 1 39317
+ 41925 0
s 42001
= 39347 214
add0 41925
law 42004
refl 42002
law 42006
subst 42003 42001 41925 42005 42007
addS 41925 0
law 42009
subst 41973 42002 41999 42008 42010
refl 41972
law 42012
subst 42000 41972 41999 42011 42013
= 39221 214
= 2091 1
= 2091 6160
= 31094 1
= 31096 1
+ 1 55
= 31098 8
refl 42020
law 42022
subst 42021 55 1 11950 42023
+ 1 2416
= 31096 42025
refl 6184
law 42027
subst 42026 55 1 11950 42028
subst 42019 42020 1579 42024 42029
spec 6185 1 6192
subst 42018 6184 1579 42030 42031
= 2090 64
subst 42033 753 6163 6212 7679
subst 7676 6183 1579 42032 42034
refl 1805
law 42036
subst 42017 1584 1579 42035 42037
subst 42016 41974 41925 41989 42038
refl 41923
law 42040
subst 42015 1805 41925 42039 42041
subst 41924 41999 41972 42014 42042
subst 41924 41972 41926 41998 42043
subst 41924 41926 41920 41971 42044
= 597 214
subst 42046 133 1805 5750 13016
subst 6234 41923 41920 42045 42047
mp 41921 41922 42048
intro 42049
mp 41919 5750 42050
intro 42051
gen 42052
mp 1808 5750 42053
intro 42054
dne 42055
mp 41903 41915 42056
mp 41896 41899 42057
mp 41888 41895 42058
mp 13136 41884 42059
= 754 6
imp 42061 89
all 42062
imp 42063 89
imp 42064 265
spec 288 51 5750
spec 42065 17 42066
= 753 189
= 753 1
imp 42069 972
spec 131 753 5750
spec 42070 189 42071
subst 765 189 753 42057 24795
mp 42068 42072 42073
mp 758 42067 42074
mp 529 42060 42075
mp 1803 5750 42076
intro 42077
mp 775 41880 42078
intro 42079
intro 42080
intro 42081
gen 42082
gen 42083
gen 42084
mp 1815 41874 42085
intro 42086
= 753 51
imp 42088 89
mp 975 5750 5750
intro 42090
intro 42091
mp 977 5750 42092
intro 42093
dne 42094
spec 974 753 42095
mp 1588 42096 39695
= 51 753
spec 37628 753 37629
mp 1784 5750 5750
intro 42100
intro 42101
mp 1794 5750 42102
intro 42103
dne 42104
mp 1784 42099 42105
subst 1789 753 51 5750 8197
mp 42098 42106 42107
intro 42108
mp 42089 42097 42109
subst 1789 753 1 42110 8197
intro 42111
mp 1796 5750 42112
subst 776 1 753 5750 9621
= 753 6163
= 753 1579
imp 42116 89
spec 42117 51 5750
mp 42115 42118 6212
intro 42119
subst 1583 753 1 42114 42120
intro 42121
mp 1797 42113 42122
intro 42123
intro 42124
gen 42125
mp 1802 42087 42126
intro 42127
imp 1788 89
imp 37844 42129
imp 972 42130
all 42131
= 2134 11851
imp 42133 89
all 42134
imp 42135 89
= 2134 1615
imp 42137 89
all 42138
imp 42139 89
imp 225 42129
imp 972 42141
all 42142
imp 42143 1795
imp 42140 42144
imp 1784 42145
spec 1779 753 5750
spec 42146 51 42147
= 30850 753
spec 1782 0 5750
subst 30853 6163 753 39700 30866
mp 42149 42150 42151
intro 42152
mp 1784 42148 42153
+ 2118 51
= 42155 11851
spec 42134 51 5750
= 42155 1
= 1 11851
subst 42159 11851 8605 11881 11878
= 42155 6160
refl 42155
law 42162
subst 42161 2118 8604 8667 42163
subst 42158 8608 8605 8626 42164
subst 42158 8605 11851 42160 42165
mp 42156 42157 42166
intro 42167
mp 42136 42154 42168
mp 972 37850 5750
mp 37844 42170 5750
mp 37839 37840 42171
intro 42172
intro 42173
intro 42174
gen 42175
mp 42132 42169 42176
mp 1795 42128 42177
intro 42178
= 1621 148
imp 42180 89
all 42181
imp 42182 89
= 598 1615
imp 42184 89
all 42185
imp 42186 89
imp 42187 89
imp 42183 42188
imp 42189 89
imp 42190 129
all 42191
imp 42192 1772
imp 972 42193
all 42194
imp 42195 89
imp 985 42196
imp 42197 89
imp 992 42198
imp 42198 992
imp 42200 89
imp 42199 42201
spec 1770 5 5750
mp 42200 5750 5750
intro 42204
intro 42205
mp 42202 42203 42206
intro 42207
dne 42208
imp 300 41769
imp 972 42210
spec 42211 1 5750
mp 972 42212 5750
imp 5797 89
imp 42214 300
spec 1611 5 5750
spec 42215 1 42216
imp 42190 89
all 42218
spec 1661 17 5750
spec 202 133 5750
* 319 319
+ 42222 1
= 42223 148
imp 42224 89
all 42225
imp 42226 89
= 598 42222
imp 42228 89
all 42229
imp 42230 89
* 597 597
= 2719 42232
imp 42233 89
all 42234
imp 42235 89
+ 42232 1
= 42237 5
imp 42238 89
all 42239
imp 42240 89
imp 42241 7579
imp 42236 42242
* 189 189
spec 7592 42244 7593
spec 42243 133 42245
mp 42231 42246 5750
= 42223 375
imp 42248 89
all 42249
imp 42250 89
= 42237 1736
imp 42252 89
all 42253
imp 42254 89
= 1737 5
imp 42256 89
all 42257
imp 42258 89
imp 42259 42241
imp 42255 42260
* 599 599
+ 42262 1
= 42263 17
imp 42264 89
all 42265
imp 42266 89
= 42263 5
imp 42268 89
all 42269
imp 42270 89
imp 129 42271
imp 42267 42272
all 42273
spec 146 42244 5750
spec 42274 32088 42275
spec 42261 133 42276
= 42237 69
imp 42278 89
all 42279
imp 42280 89
imp 7237 42281
imp 4381 42282
+ 25940 1
= 42284 169
imp 42285 89
all 42286
imp 42287 89
imp 129 42288
imp 23124 42289
all 42290
+ 18328 1
= 42292 169
imp 42293 89
all 42294
imp 42295 89
imp 129 42296
imp 7217 42297
all 42298
all 42299
spec 178 189 5750
spec 42300 1 42301
spec 42291 189 42302
spec 42283 1 42303
imp 142 7237
imp 1679 42305
all 38825
spec 146 189 5750
spec 42307 5 42308
spec 42306 1 42309
mp 3393 42310 5750
= 1621 400
imp 42312 89
all 42313
imp 42314 89
= 2719 1615
imp 42316 89
all 42317
imp 42318 89
imp 42319 89
imp 42315 42320
imp 42321 89
imp 42322 142
spec 42323 1 5750
mp 42190 42324 5750
mp 129 42311 42325
mp 5797 42304 42326
mp 5797 42327 42326
mp 42251 42277 42328
mp 42183 5750 5750
intro 42330
intro 42331
mp 42189 5750 42332
intro 42333
dne 42334
mp 42183 42329 42335
mp 42227 42247 42336
mp 24587 42221 42337
mp 89 5750 42338
intro 42339
gen 42340
mp 42219 42220 42341
intro 42342
dne 42343
intro 42344
mp 1609 42217 42345
mp 225 42213 42346
mp 452 42347 5750
intro 42348
intro 42349
intro 42350
gen 42351
mp 42195 35807 42352
intro 42353
mp 42198 42209 42354
intro 42355
intro 42356
intro 42357
gen 42358
gen 42359
mp 1780 42179 42360
intro 42361
mp 972 5750 37636
imp 1752 89
all 42364
spec 1661 5 5750
imp 5797 1665
imp 1449 42367
imp 856 42368
spec 1674 5 5750
spec 42369 17 42370
mp 2035 42371 5750
mp 985 42372 5750
= 701 189
imp 42374 89
all 42375
imp 42376 89
imp 207 5797
imp 42377 42378
spec 8387 214 8388
spec 42379 17 42380
imp 142 9805
spec 196 5 5750
spec 42382 1 42383
imp 42190 142
spec 42385 1 5750
mp 1752 42386 5750
mp 129 42384 42387
mp 194 42381 42388
imp 42190 1215
spec 1704 17 5750
mp 1449 42391 38540
spec 42390 1 42392
mp 1752 42393 5750
mp 459 42389 42394
mp 1910 42373 42395
mp 1455 42396 5750
mp 89 5750 42397
intro 42398
gen 42399
mp 42365 42366 42400
intro 42401
dne 42402
intro 42403
intro 42404
intro 42405
gen 42406
mp 1762 42363 42407
intro 42408
intro 42409
mp 1766 5750 42410
mp 972 41743 5750
mp 1665 42412 5750
imp 42322 129
all 42414
imp 42415 41769
imp 972 42416
spec 42417 1 5750
spec 1722 1 5750
spec 1721 17 42419
= 64 17
spec 450 5 5750
= 16587 1
subst 20130 59 64 23693 20132
subst 42423 59 17 5750 42424
mp 42421 42422 42425
intro 42426
mp 452 42420 42427
mp 1449 38534 5750
mp 529 31829 42429
mp 31828 42430 31833
intro 42431
mp 1347 42428 42432
mp 212 42433 7685
intro 42434
mp 7507 7664 42435
mp 265 41747 42436
imp 5797 1260
spec 210 5 5750
spec 42438 17 42439
mp 1910 42440 5750
subst 28664 51 1 30973 19911
subst 20130 59 5 42442 20132
subst 1259 59 17 5750 42443
mp 1297 42441 42444
intro 42445
mp 763 42446 41751
intro 42447
mp 37627 42437 42448
mp 972 42418 42449
= 1737 148
imp 42451 89
all 42452
imp 42453 89
+ 5285 1
= 42455 400
imp 42456 89
all 42457
imp 42458 89
imp 42459 42323
= 1737 548
imp 42461 89
all 42462
imp 42463 89
= 1621 548
imp 42465 89
all 42466
imp 42467 89
= 4494 1615
imp 42469 89
all 42470
imp 42471 89
imp 42472 89
imp 42468 42473
imp 42474 89
imp 42475 129
imp 42464 42476
all 42477
spec 1756 133 5750
spec 42478 5 42479
spec 42460 1 42480
all 1218
imp 42482 89
= 1737 384
imp 42484 89
all 42485
imp 42486 89
= 42455 1243
imp 42488 89
all 42489
imp 42490 89
+ 1243 1
= 42492 5
imp 42493 89
all 42494
imp 42495 89
= 42455 5
imp 42497 89
all 42498
imp 42499 89
imp 42496 42500
imp 42491 42501
+ 35891 1
= 42503 17
imp 42504 89
all 42505
imp 42506 89
= 42503 5
imp 42508 89
all 42509
imp 42510 89
imp 129 42511
imp 42507 42512
all 42513
spec 146 375 5750
spec 42514 69 42515
spec 42502 133 42516
= 42455 1151
imp 42518 89
all 42519
imp 42520 89
imp 142 42521
imp 4132 42522
= 168 1118
imp 42524 89
all 42525
imp 42526 89
imp 129 42527
imp 3908 42528
all 42529
= 9993 169
imp 42531 89
all 42532
imp 42533 89
imp 129 42534
imp 14557 42535
all 42536
all 42537
spec 178 5 5750
spec 42538 17 42539
spec 42530 5 42540
spec 42523 5 42541
mp 411 42542 18180
mp 8577 42543 38366
mp 42487 42517 42544
imp 32047 42496
spec 131 69 5750
spec 42546 133 42547
mp 3273 42548 5750
mp 42483 42545 42549
mp 42454 42481 42550
mp 42190 42551 5750
intro 42552
gen 42553
mp 42192 42450 42554
mp 452 42555 42427
mp 89 5750 42556
intro 42557
all 42385
spec 42417 5 5750
mp 985 42560 5750
= 42455 148
imp 42562 89
all 42563
imp 42564 89
= 42503 400
imp 42566 89
all 42567
imp 42568 89
imp 42322 671
imp 42569 42570
spec 42478 17 42479
spec 42571 1 42572
= 42455 384
imp 42574 89
all 42575
imp 42576 89
= 42503 1243
imp 42578 89
all 42579
imp 42580 89
imp 42496 42511
imp 42581 42582
* 400 400
+ 42584 1
= 42585 17
imp 42586 89
all 42587
imp 42588 89
= 42585 5
imp 42590 89
all 42591
imp 42592 89
imp 129 42593
imp 42589 42594
all 42595
spec 146 1736 5750
spec 42596 69 42597
spec 42583 133 42598
= 42503 1151
imp 42600 89
all 42601
imp 42602 89
imp 671 42603
imp 11306 42604
all 11316
= 11321 169
imp 42607 89
all 42608
imp 42609 89
imp 129 42610
imp 41261 42611
all 42612
all 42613
spec 178 17 5750
spec 42614 17 42615
spec 42606 17 42616
spec 42605 5 42617
mp 8587 42618 22680
mp 138 42619 5750
mp 42577 42599 42620
mp 42483 42621 42549
mp 42565 42573 42622
mp 42190 42623 5750
intro 42624
gen 42625
mp 42559 42561 42626
mp 2035 42627 5750
mp 89 5750 42628
intro 42629
mp 221 42558 42630
intro 42631
dne 42632
mp 89 5750 42633
intro 42634
gen 42635
mp 303 5750 42636
intro 42637
dne 42638
intro 42639
mp 415 42640 41798
intro 42641
mp 972 42642 41803
intro 42643
mp 1726 42644 41811
intro 42645
mp 304 42646 41816
intro 42647
mp 1729 42648 5750
mp 89 5750 42649
intro 42650
gen 42651
mp 1731 42413 42652
intro 42653
dne 42654
intro 42655
dne 42656
intro 42657
mp 1762 5750 5750
intro 42659
intro 42660
mp 1764 5750 42661
intro 42662
dne 42663
mp 1762 42658 42664
intro 42665
mp 1764 5750 37633
intro 42667
dne 42668
mp 972 42666 42669
intro 42670
mp 1765 42671 5750
intro 42672
mp 1767 42411 42673
intro 42674
gen 42675
mp 1771 42362 42676
intro 42677
spec 1611 1 5750
spec 1610 5 42679
+ 1615 1
= 42681 133
imp 42682 89
all 42683
imp 42684 89
= 598 42244
imp 42686 89
all 42687
imp 42688 89
+ 42244 1
= 42690 5
imp 42691 89
all 42692
imp 42693 89
imp 42694 7237
imp 42689 42695
* 214 214
spec 42307 42697 42308
spec 42696 17 42698
mp 1749 5750 5750
intro 42700
intro 42701
mp 1751 5750 42702
intro 42703
dne 42704
mp 1749 42699 42705
= 42681 1736
imp 42707 89
all 42708
imp 42709 89
= 42690 5285
imp 42711 89
all 42712
imp 42713 89
imp 42500 42694
imp 42714 42715
= 42223 17
imp 42717 89
all 42718
imp 42719 89
= 42223 5
imp 42721 89
all 42722
imp 42723 89
imp 129 42724
imp 42720 42725
all 42726
spec 146 42697 5750
spec 42727 375 42728
spec 42716 17 42729
= 42690 169
imp 42731 89
all 42732
imp 42733 89
imp 207 42734
imp 1910 42735
+ 35257 1
= 42737 1151
imp 42738 89
all 42739
imp 42740 89
imp 129 42741
imp 4245 42742
all 42743
+ 19602 1
= 42745 169
imp 42746 89
all 42747
imp 42748 89
imp 129 42749
imp 1679 42750
all 42751
all 42752
spec 178 214 5750
spec 42753 5 42754
spec 42744 214 42755
spec 42736 5 42756
mp 415 42757 5750
mp 415 42758 5750
mp 42710 42730 42759
mp 1741 42760 5750
mp 42685 42706 42761
mp 24535 38064 42762
intro 42763
mp 1724 42680 42764
intro 42765
intro 42766
gen 42767
gen 42768
gen 42769
mp 1757 42678 42770
intro 42771
spec 1717 1 5750
mp 972 42773 5750
mp 1665 42774 5750
imp 459 89
imp 972 42776
imp 42777 89
imp 42778 89
imp 452 42779
imp 42780 89
imp 42781 89
all 42782
imp 42783 89
spec 42782 1 5750
spec 1721 5 42419
mp 304 42786 5750
mp 985 38674 5750
mp 261 38672 42788
mp 32043 42789 38677
intro 42790
mp 1719 42787 42791
mp 212 42792 7685
intro 42793
mp 7507 7664 42794
mp 265 41747 42795
mp 37627 42796 41753
mp 972 5750 42797
spec 230 5 39010
mp 1719 38870 42791
mp 225 42799 42800
mp 1706 42801 5750
mp 415 42798 42802
intro 42803
mp 1726 36038 42804
intro 42805
mp 1729 42785 42806
intro 42807
intro 42808
mp 1706 5750 5750
intro 42810
intro 42811
mp 1708 5750 42812
intro 42813
dne 42814
mp 1706 42809 42815
intro 42816
mp 764 5750 5750
intro 42818
intro 42819
mp 1708 5750 42820
intro 42821
dne 42822
mp 764 42817 42823
intro 42824
mp 1709 5750 5750
intro 42826
intro 42827
mp 1711 5750 42828
intro 42829
dne 42830
mp 1709 42825 42831
intro 42832
mp 1711 5750 36040
intro 42834
dne 42835
mp 304 42833 42836
intro 42837
mp 1712 42838 5750
mp 42784 5750 42839
intro 42840
gen 42841
mp 1714 42775 42842
intro 42843
dne 42844
intro 42845
intro 42846
gen 42847
mp 1735 42772 42848
intro 42849
spec 957 1 5750
subst 304 5 0 5750 5750
mp 956 42851 42852
mp 212 5750 42853
intro 42854
intro 42855
intro 42856
gen 42857
gen 42858
mp 1723 42850 42859
intro 42860
imp 986 89
imp 42862 89
imp 764 42863
imp 42864 89
imp 42865 89
imp 452 42866
imp 42867 89
imp 42868 89
all 42869
imp 42870 89
spec 42869 1 5750
mp 1706 42818 5750
intro 42873
mp 1709 36038 42874
intro 42875
mp 1712 42872 42876
intro 42877
mp 42871 5750 42878
intro 42879
dne 42880
intro 42881
intro 42882
gen 42883
mp 975 37631 42884
intro 42885
mp 978 5750 42886
intro 42887
dne 42888
intro 42889
intro 42890
gen 42891
mp 1718 42861 42892
intro 42893
imp 1752 459
imp 1449 42895
spec 1701 5 5750
spec 42896 1 42897
mp 985 42898 5750
mp 1640 42899 5750
intro 42900
gen 42901
intro 42902
gen 42903
mp 1705 42894 42904
intro 42905
= 1737 17
imp 42907 89
all 42908
imp 42909 89
= 190 1736
imp 42911 89
all 42912
imp 42913 89
= 701 5285
imp 42915 89
all 42916
imp 42917 89
imp 42500 5797
imp 42918 42919
spec 8387 375 8388
spec 42920 5 42921
spec 1697 5 5750
mp 985 42923 5750
mp 42914 42922 42924
= 1737 375
imp 42926 89
all 42927
imp 42928 89
= 42455 1736
imp 42930 89
all 42931
imp 42932 89
imp 42259 42500
imp 42933 42934
spec 42514 32088 42515
spec 42935 5 42936
= 42455 69
imp 42938 89
all 42939
imp 42940 89
imp 142 42941
imp 138 42942
spec 42538 1 42539
spec 176 5 42944
spec 42943 1 42945
mp 129 42946 5750
mp 129 42947 5750
mp 42929 42937 42948
mp 1633 5750 5750
intro 42950
intro 42951
mp 1639 5750 42952
intro 42953
dne 42954
mp 1633 42949 42955
mp 42910 42925 42956
mp 24876 28537 42957
intro 42958
mp 221 41182 42959
intro 42960
intro 42961
gen 42962
gen 42963
mp 1702 42906 42964
intro 42965
+ 2417 1
= 42967 375
imp 42968 89
all 42969
imp 42970 89
= 7 2417
imp 42972 89
all 42973
imp 42974 89
= 190 5612
imp 42976 89
all 42977
imp 42978 89
= 35785 5
imp 42980 89
all 42981
imp 42982 89
imp 42983 207
imp 42979 42984
s 55
spec 5800 42986 5801
spec 42985 32088 42987
= 214 42986
imp 41945 207
spec 131 214 5750
spec 42990 42986 42991
= 1 2417
= 2417 1
= 2417 214
refl 42986
law 42996
subst 42995 55 1 11950 42997
subst 42994 214 6160 41959 42998
subst 42994 6160 252 41946 42999
subst 42993 42986 252 43000 42997
subst 41945 252 42986 43001 41960
mp 42989 42992 43002
mp 42975 42988 43003
= 35785 1736
imp 43005 89
all 43006
imp 43007 89
imp 42259 42983
imp 43008 43009
+ 787 1
= 43011 17
imp 43012 89
all 43013
imp 43014 89
= 43011 5
imp 43016 89
all 43017
imp 43018 89
imp 129 43019
imp 43015 43020
all 43021
spec 146 42986 5750
spec 43022 32088 43023
spec 43010 32088 43024
= 35785 69
imp 43026 89
all 43027
imp 43028 89
imp 129 43029
imp 261 43030
imp 985 43031
spec 35802 1 35803
spec 35801 1 43033
spec 43032 1 43034
mp 972 43035 5750
spec 33351 1 33356
mp 1828 43037 33358
mp 972 43038 5750
mp 265 43036 43039
mp 107 43040 7635
mp 42971 43025 43041
= 375 1
imp 43043 42259
spec 131 32088 5750
spec 43044 32088 43045
mp 37730 43046 37733
mp 1625 43042 43047
mp 42971 43004 43048
intro 43049
gen 43050
mp 1698 42966 43051
intro 43052
= 1681 19602
imp 43054 89
all 43055
imp 43056 89
= 3696 19777
imp 43058 89
all 43059
imp 43060 89
+ 19777 1
= 43062 5
imp 43063 89
all 43064
imp 43065 89
= 3696 5
imp 43067 89
all 43068
imp 43069 89
imp 43066 43070
imp 43061 43071
= 28790 17
imp 43073 89
all 43074
imp 43075 89
= 28790 5
imp 43077 89
all 43078
imp 43079 89
imp 129 43080
imp 43076 43081
all 43082
spec 146 6509 5750
spec 43083 4671 43084
spec 43072 70 43085
+ 167 51
+ 43087 1
= 43088 19602
imp 43089 89
all 43090
imp 43091 89
= 1681 43087
imp 43093 89
all 43094
imp 43095 89
+ 3694 51
= 3696 43097
imp 43098 89
all 43099
imp 43100 89
+ 43097 1
= 43102 5
imp 43103 89
all 43104
imp 43105 89
imp 43106 43070
imp 43101 43107
+ 169 51
spec 43083 43109 43084
spec 43108 4671 43110
= 6509 43109
= 1680 1
imp 43113 43070
spec 131 6509 5750
spec 43114 43109 43115
+ 51 4941
= 1 43087
= 43087 1
+ 4941 51
= 19884 19909
spec 15 4941 5750
spec 43121 51 43122
= 43087 6160
refl 43109
law 43125
subst 43124 169 4941 33045 43126
subst 43119 43120 43117 43123 43127
subst 43118 43109 43117 43128 43126
+ 1379 51
= 1 43130
= 43130 1
+ 4941 0
s 43133
+ 1379 0
s 43135
= 43136 214
add0 4941
law 43138
refl 43134
law 43140
subst 43137 43133 4941 43139 43141
addS 4941 0
law 43143
subst 43132 43134 30822 43142 43144
refl 43120
law 43146
subst 43131 43120 30822 43145 43147
= 1680 214
refl 6509
law 43150
subst 43149 169 4941 33045 43151
subst 43113 30822 43120 43148 43152
subst 43113 43120 43117 43123 43153
subst 43113 43117 43109 43129 43154
mp 43112 43116 43155
mp 43096 43111 43156
+ 167 17
+ 43158 1
= 43159 19602
imp 43160 89
all 43161
imp 43162 89
= 43088 43158
imp 43164 89
all 43165
imp 43166 89
+ 3694 133
= 43102 43168
imp 43169 89
all 43170
imp 43171 89
+ 43168 1
= 43173 5
imp 43174 89
all 43175
imp 43176 89
imp 43177 43106
imp 43172 43178
+ 5208 51
+ 43180 1
= 43181 17
imp 43182 89
all 43183
imp 43184 89
= 43181 5
imp 43186 89
all 43187
imp 43188 89
imp 129 43189
imp 43185 43190
all 43191
+ 169 5
spec 146 43109 5750
spec 43192 43193 43194
spec 43179 4671 43195
= 168 167
imp 43197 89
all 43198
imp 43199 89
+ 3694 1
= 43201 3694
imp 43202 89
all 43203
imp 43204 89
+ 3694 5
= 43102 43206
imp 43207 89
all 43208
imp 43209 89
imp 265 43210
imp 43205 43211
+ 5208 1
= 43213 5208
imp 43214 89
all 43215
imp 43216 89
+ 5208 17
+ 43218 1
+ 5208 5
= 43219 43220
imp 43221 89
all 43222
imp 43223 89
imp 129 43224
imp 43217 43225
all 43226
+ 12563 1
= 43228 133
imp 43229 89
all 43230
imp 43231 89
+ 12563 17
+ 43233 1
= 43234 156
imp 43235 89
all 43236
imp 43237 89
imp 129 43238
imp 43232 43239
all 43240
all 43241
spec 165 169 5750
spec 43242 169 43243
spec 43227 51 43244
spec 43212 5 43245
spec 107 169 5750
mp 43200 43246 43247
mp 261 43248 5750
mp 43167 43196 43249
= 43193 4671
= 43158 1
imp 43252 43177
spec 131 43193 5750
spec 43253 4671 43254
= 1 19602
= 19602 1
* 6126 5
* 6223 17
= 43259 1
+ 2416 169
+ 5611 167
= 43262 1
+ 5 169
+ 17 167
= 43265 25
refl 43264
law 43267
subst 43266 169 4941 33045 43268
+ 1 167
= 43262 43270
refl 43261
law 43272
subst 43271 2416 5 27253 43273
subst 43263 43264 19880 43269 43274
* 6223 1
+ 55 1153
= 43276 43277
spec 6190 133 6191
spec 43278 5 43279
subst 43260 43261 19880 43275 43280
= 19602 2388
refl 4671
law 43283
subst 43282 319 6126 6253 43284
subst 43257 43258 19880 43281 43285
subst 43256 4671 19880 43286 43284
+ 4941 5
spec 43121 5 43122
= 43158 42
refl 43193
law 43291
subst 43290 169 4941 33045 43292
subst 43252 43288 19880 43289 43293
subst 43252 19880 4671 43287 43294
mp 43251 43255 43295
mp 43163 43250 43296
mp 43092 43157 43297
mp 43057 43086 43298
= 43062 1151
imp 43300 89
all 43301
imp 43302 89
imp 142 43303
imp 3903 43304
= 42292 1118
imp 43306 89
all 43307
imp 43308 89
imp 129 43309
imp 4498 43310
all 43311
+ 20173 1
= 43313 169
imp 43314 89
all 43315
imp 43316 89
imp 129 43317
imp 7487 43318
all 43319
all 43320
spec 178 319 5750
spec 43321 17 43322
spec 43312 5 43323
spec 43305 1 43324
mp 1679 43325 5750
mp 129 43326 5750
mp 42749 43299 43327
intro 43328
intro 43329
intro 43330
gen 43331
gen 43332
gen 43333
gen 43334
mp 1692 43053 43335
intro 43336
imp 1260 1665
imp 1804 43338
imp 856 43339
spec 1669 5 5750
spec 43340 1 43341
mp 852 43342 5750
= 51 5
spec 37628 5 37629
mp 985 43345 5750
subst 986 5 51 5750 8857
mp 43344 43346 43347
intro 43348
mp 1664 43343 43349
spec 42438 1 42439
mp 207 43351 5750
mp 208 43350 43352
intro 43353
intro 43354
intro 43355
gen 43356
gen 43357
mp 1675 43337 43358
intro 43359
spec 974 5 42095
mp 852 43361 5750
mp 1664 43362 5750
mp 125 5750 43363
intro 43364
intro 43365
intro 43366
intro 43367
gen 43368
gen 43369
mp 1670 43360 43370
intro 43371
= 1621 189
imp 43373 89
all 43374
imp 43375 89
= 24269 1615
imp 43377 89
all 43378
imp 43379 89
imp 43380 89
imp 43376 43381
imp 43382 89
imp 43383 89
all 43384
imp 43385 89
imp 1661 43386
all 43387
= 1621 0
imp 43389 89
all 43390
imp 43391 89
= 252 1615
imp 43393 89
all 43394
imp 43395 89
imp 43396 89
imp 43392 43397
imp 43398 89
imp 43399 89
all 43400
imp 43401 89
ind 1661
spec 43400 0 5750
mp 1608 43404 5750
intro 43405
mp 43402 43403 43406
= 1621 597
imp 43408 89
all 43409
imp 43410 89
= 4307 1615
imp 43412 89
all 43413
imp 43414 89
imp 43415 89
imp 43411 43416
imp 43417 89
imp 43418 89
all 43419
imp 43420 89
imp 1752 43421
spec 1657 5 5750
spec 43422 1 43423
mp 1640 43424 5750
mp 1655 5750 43425
intro 43426
gen 43427
mp 1660 5750 43428
intro 43429
dne 43430
intro 43431
gen 43432
mp 43388 43407 43433
mp 1662 43372 43434
intro 43435
= 42681 189
imp 43437 89
all 43438
imp 43439 89
* 30451 30451
= 24269 43441
imp 43442 89
all 43443
imp 43444 89
imp 43445 89
imp 43440 43446
imp 43447 89
spec 1653 214 5750
* 2438 2438
= 7 43450
imp 43451 89
all 43452
imp 43453 89
imp 43454 89
imp 42694 43455
imp 43456 89
= 8 42244
imp 43458 89
all 43459
imp 43460 89
= 1615 1
imp 43461 43462
imp 42694 43463
spec 235 42697 5750
spec 43464 6 43465
imp 24332 89
imp 43467 24337
spec 1611 6 5750
spec 43468 42697 43469
mp 43381 43470 5750
mp 43440 43466 43471
mp 1637 5750 5750
intro 43473
intro 43474
mp 1639 5750 43475
intro 43476
dne 43477
mp 1637 43472 43478
spec 1628 214 5750
subst 43457 42697 6 43479 43480
mp 43448 43449 43481
intro 43482
mp 1655 5750 43483
intro 43484
spec 1653 1 5750
imp 142 42259
imp 1741 43487
= 42455 17
imp 43489 89
all 43490
imp 43491 89
imp 129 42500
imp 43492 43493
all 43494
spec 146 32088 5750
spec 43495 5 43496
spec 43488 6 43497
mp 1633 43498 42955
mp 37361 43499 38910
mp 43376 5750 43500
mp 43380 43501 5750
intro 43502
mp 43383 43486 43503
intro 43504
mp 1655 5750 43505
intro 43506
mp 43381 43485 43507
intro 43508
dne 43509
intro 43510
gen 43511
gen 43512
mp 1658 43436 43513
intro 43514
spec 107 32088 5750
mp 1625 5750 43516
spec 1619 1 5750
mp 1619 43517 43518
intro 43519
gen 43520
mp 1629 43515 43521
intro 43522
s 32088
+ 43524 1579
= 43525 42697
spec 1617 1579 5750
+ 1613 31091
= 43528 1
+ 1 32088
+ 1 43530
+ 51 43531
= 1 1615
* 252 252
* 6186 6186
= 43535 1
+ 252 43530
spec 6228 43530 41939
* 1 252
+ 8130 43539
* 5 6186
+ 39273 43541
= 43542 1
+ 252 43539
+ 6186 43541
= 43545 6226
= 43541 1
+ 52 32088
+ 4973 375
+ 1 375
= 43549 43550
refl 43548
law 43552
subst 43551 52 1 8535 43553
spec 19195 1 19197
subst 43547 43548 43530 43554 43555
refl 43544
law 43557
subst 43546 43539 43530 43556 43558
+ 1 43541
= 43542 43560
= 39273 1
= 39279 1
+ 51 55
= 39281 252
refl 43564
law 43566
subst 43565 55 1 11950 43567
= 39279 42025
refl 8131
law 43570
subst 43569 1601 51 8125 43571
subst 43563 43564 252 43568 43572
spec 8132 1 8138
subst 43562 8131 252 43573 43574
refl 43540
law 43576
subst 43561 8130 252 43575 43577
subst 43543 43544 43537 43559 43578
spec 6190 1 6191
spec 6189 252 43580
subst 43536 43540 43537 43579 43581
subst 43536 43537 43532 43538 43582
* 252 214
* 6186 6
= 43585 6187
refl 43584
law 43587
subst 43586 214 252 41960 43588
* 1 6
= 1615 43590
refl 42697
law 43592
subst 43591 214 252 41960 43593
subst 43462 43584 43534 43589 43594
subst 43462 43534 43532 43583 43595
subst 43533 42697 43532 43596 43593
+ 51 32088
+ 43598 1579
+ 51 375
+ 43600 31091
= 43601 1
+ 32088 1579
+ 51 43603
+ 375 31091
+ 51 43605
= 43606 252
= 43605 1
+ 32088 1
+ 1 43609
+ 375 5
+ 5 43611
= 43612 8
= 1621 43550
spec 15 32088 5750
spec 43614 1 43615
refl 43610
law 43617
subst 43613 43609 43530 43616 43618
+ 375 8
+ 5 1621
= 43620 43621
+ 1736 8
+ 5 1737
= 43623 43624
all 43625
spec 34 32088 5750
spec 43626 1 43627
spec 43622 1 43628
subst 43608 43610 43531 43619 43629
refl 43604
law 43631
subst 43607 43603 43531 43630 43632
+ 43600 1
+ 51 1621
= 43634 43635
spec 6229 32088 6230
spec 43636 1579 43637
subst 43602 43604 43532 43633 43638
+ 1 31091
= 43528 43640
= 1613 1
+ 32088 51
spec 43614 51 43615
+ 375 51
= 1 43645
= 43645 1
+ 32088 0
s 43648
+ 375 0
s 43650
= 43651 214
add0 32088
law 43653
refl 43649
law 43655
subst 43652 43648 32088 43654 43656
addS 32088 0
law 43658
subst 43647 43649 43524 43657 43659
refl 43643
law 43661
subst 43646 43643 43524 43660 43662
subst 43642 43643 43598 43644 43663
refl 43525
law 43665
subst 43641 43524 43598 43664 43666
subst 43529 43599 43532 43639 43667
subst 43529 43532 42697 43597 43668
mp 43526 43527 43669
intro 43670
gen 43671
mp 1620 43523 43672
intro 43673
mp 207 5750 39434
intro 43675
dne 43676
intro 43677
gen 43678
gen 43679
mp 1612 43674 43680
intro 43681
+ 1595 0
= 43683 0
spec 1598 0 5750
= 43683 1
= 43683 22348
mul0 0
law 43688
refl 43683
law 43690
subst 43687 1595 0 43689 43691
subst 43686 40325 0 24824 43692
mp 43684 43685 43693
intro 43694
mp 1600 5750 43695
= 6199 1601
spec 1603 0 5750
= 6199 1
= 1 1601
refl 1601
law 43701
subst 43700 1601 51 8125 43702
subst 43699 51 1601 43703 6203
mp 43697 43698 43704
intro 43705
mp 1605 43696 43706
intro 43707
mp 1608 43682 43708
intro 43709
spec 39562 1 5750
subst 986 5 1579 5750 8857
subst 7676 1579 5 43712 42035
mp 1585 43711 43713
intro 43714
mp 39564 5750 43715
intro 43716
gen 43717
mp 1582 5750 43718
intro 43719
dne 43720
intro 43721
mp 1589 5750 43722
spec 39136 1 5750
subst 39510 1584 5 5750 7679
subst 1259 1584 1579 42035 43725
mp 1580 43724 43726
intro 43727
mp 39138 5750 43728
intro 43729
gen 43730
mp 1587 5750 43731
intro 43732
dne 43733
intro 43734
mp 1590 43723 43735
intro 43736
gen 43737
mp 1594 43710 43738
intro 43739
= 7 880
imp 43741 89
all 43742
imp 43743 89
+ 885 5
= 548 43745
imp 43746 89
all 43747
imp 43748 89
imp 43749 89
imp 43744 43750
imp 43751 89
imp 852 897
imp 897 852
imp 43754 89
imp 43753 43755
imp 43756 89
imp 43752 43757
imp 11306 43758
imp 138 856
imp 43760 89
imp 2662 43761
imp 43762 89
imp 564 43763
imp 23007 43764
all 43765
= 7 29535
imp 43767 89
all 43768
imp 43769 89
+ 29540 5
= 555 43771
imp 43772 89
all 43773
imp 43774 89
imp 43775 89
imp 43770 43776
imp 43777 89
imp 34737 856
imp 43779 89
imp 34738 43780
imp 43781 89
imp 43778 43782
imp 547 43783
all 43784
imp 43766 43785
all 43786
= 7 37737
imp 43788 89
all 43789
imp 43790 89
+ 37742 5
= 548 43792
imp 43793 89
all 43794
imp 43795 89
imp 43796 89
imp 43791 43797
imp 43798 89
imp 23792 852
imp 43800 89
imp 34743 43801
imp 43802 89
imp 43799 43803
imp 4599 43804
all 43805
ind 43766
= 190 2237
imp 43808 89
all 43809
imp 43810 89
+ 2242 17
= 555 43812
imp 43813 89
all 43814
imp 43815 89
imp 43816 89
imp 43811 43817
imp 43818 89
imp 37786 125
imp 43819 43820
spec 37817 1 37818
spec 43821 51 43822
mp 43799 43823 5750
mp 37750 43824 5750
subst 856 1 51 43825 5750
mp 34750 34752 43826
intro 43827
dne 43828
intro 43829
mp 34743 5750 43830
imp 142 972
imp 1449 43832
spec 37847 5 37848
spec 43833 51 43834
mp 985 43835 35812
imp 19830 89
all 43837
imp 43838 89
imp 112 142
imp 43839 43840
spec 13214 0 13215
spec 43841 51 43842
mp 23792 43843 5750
mp 37855 43844 37861
mp 13209 43836 43845
mp 37839 37840 43846
intro 43847
dne 43848
intro 43849
mp 43800 43831 43850
intro 43851
intro 43852
intro 43853
gen 43854
mp 43806 43807 43855
imp 33409 34764
imp 34764 33409
imp 43858 89
imp 43857 43859
imp 43860 89
imp 37911 89
imp 3252 153
imp 153 3252
imp 43864 89
imp 43863 43865
imp 43866 89
imp 38099 37901
imp 37659 43868
imp 978 43869
= 5 19581
imp 37985 43871
imp 37989 1297
imp 43873 89
imp 43872 43874
imp 43875 89
imp 304 24832
imp 24832 304
imp 43878 89
imp 43877 43879
imp 43880 89
imp 43876 43881
imp 38104 43882
imp 978 43883
all 43884
imp 452 13642
imp 13642 452
imp 43887 89
imp 43886 43888
imp 43889 89
* 17 599
= 5 43891
imp 38138 43892
imp 38141 1297
imp 43894 89
imp 43893 43895
imp 43896 89
imp 43897 38150
imp 43890 43898
imp 978 43899
all 43900
all 43901
spec 1509 17 5750
spec 43902 1 43903
spec 43885 5 43904
spec 43870 133 43905
mp 32574 43906 5750
imp 4740 3134
imp 43908 89
imp 34778 43909
imp 43910 89
imp 35559 43911
imp 37384 43912
spec 43913 1 5750
spec 38031 400 38032
mp 24812 43915 24818
mp 1529 43916 5750
mp 24691 43914 43917
mp 35525 43918 5750
mp 43867 43907 43919
= 190 1546
imp 43921 89
all 43922
imp 43923 89
+ 1551 17
= 726 43925
imp 43926 89
all 43927
imp 43928 89
imp 43929 89
imp 43924 43930
imp 43931 89
= 190 35546
imp 43933 89
all 43934
imp 43935 89
+ 35551 17
= 908 43937
imp 43938 89
all 43939
imp 43940 89
imp 43941 89
imp 43936 43942
imp 43943 89
* 2532 726
s 43945
= 7 43946
imp 43947 89
all 43948
imp 43949 89
* 1 43946
+ 43951 5
= 908 43952
imp 43953 89
all 43954
imp 43955 89
imp 43956 89
imp 43950 43957
imp 43958 89
imp 43959 37956
imp 43944 43960
imp 7566 43961
* 599 908
s 43963
= 190 43964
imp 43965 89
all 43966
imp 43967 89
* 1 43964
+ 43969 17
= 2357 43970
imp 43971 89
all 43972
imp 43973 89
imp 43974 89
imp 43968 43975
imp 43976 89
* 4041 908
s 43978
= 7 43979
imp 43980 89
all 43981
imp 43982 89
* 1 43979
+ 43984 5
= 2357 43985
imp 43986 89
all 43987
imp 43988 89
imp 43989 89
imp 43983 43990
imp 43991 89
imp 43992 37993
imp 43977 43993
imp 7570 43994
all 43995
spec 38340 17 5750
spec 43996 1 43997
spec 43962 5 43998
mp 1529 43999 5750
mp 35525 44000 5750
mp 43932 44001 5750
mp 43862 43920 44002
mp 43861 5750 44003
intro 44004
gen 44005
mp 35527 35544 44006
intro 44007
dne 44008
intro 44009
intro 44010
gen 44011
intro 44012
gen 44013
mp 43787 43856 44014
spec 43766 17 44015
spec 43759 5 44016
mp 8587 44017 22680
mp 505 44018 5750
intro 44019
intro 44020
intro 44021
intro 44022
gen 44023
gen 44024
gen 44025
gen 44026
gen 44027
mp 1578 43740 44028
intro 44029
imp 10003 129
imp 23007 44031
spec 145 133 8528
spec 44032 319 44033
mp 1467 5750 5750
intro 44035
intro 44036
mp 1470 5750 44037
intro 44038
dne 44039
mp 1491 5750 5750
intro 44041
intro 44042
mp 1493 5750 44043
intro 44044
dne 44045
mp 1490 44046 5750
subst 852 5 17 44047 5750
mp 452 44040 44048
mp 399 44034 44049
mp 20027 44050 20037
intro 44051
mp 1499 5750 44052
imp 765 89
subst 986 5 17 44047 8857
mp 1470 5750 38857
intro 44056
dne 44057
spec 287 133 39004
spec 230 319 39010
mp 1498 44060 5750
mp 44054 44061 5750
mp 24757 44059 44062
mp 399 44058 44063
subst 852 17 5 44055 44064
mp 304 5750 44065
intro 44066
subst 978 1 319 5750 5750
mp 1486 5750 44068
intro 44069
dne 44070
mp 304 5750 44071
intro 44072
mp 44054 44067 44073
intro 44074
dne 44075
intro 44076
mp 1500 44053 44077
intro 44078
mp 1503 5750 44079
intro 44080
spec 130 319 8532
imp 762 765
imp 765 762
imp 44084 89
imp 44083 44085
spec 999 319 38385
mp 978 44087 5750
mp 1486 44088 5750
mp 44083 5750 5750
intro 44090
intro 44091
mp 44086 44089 44092
intro 44093
dne 44094
= 59 19596
imp 44096 89
all 44097
imp 44098 89
imp 1772 762
imp 44099 44100
imp 44100 44099
imp 44102 89
imp 44101 44103
spec 38414 319 38416
mp 978 44105 5750
mp 44101 5750 5750
intro 44107
intro 44108
mp 44104 44106 44109
intro 44110
dne 44111
mp 1489 5750 5750
intro 44113
intro 44114
mp 1493 5750 44115
intro 44116
dne 44117
mp 1486 44118 5750
subst 852 5 1487 44119 5750
mp 44099 44112 44120
mp 1772 44121 5750
mp 762 44095 44122
mp 765 44082 44123
mp 1498 5750 44124
intro 44125
mp 452 44040 5750
mp 399 44034 44127
mp 20027 44128 20037
mp 1498 5750 44129
intro 44130
mp 1772 44126 44131
intro 44132
dne 44133
intro 44134
mp 1499 5750 44135
subst 986 5 1487 44119 8857
imp 32443 38406
spec 285 1 5750
spec 284 17 44139
spec 44138 319 44140
mp 452 44141 44064
subst 852 1487 5 44137 44142
mp 304 5750 44143
intro 44144
* 148 599
= 59 44146
imp 44147 89
all 44148
imp 44149 89
subst 776 1 319 5750 9621
= 25391 5
imp 44152 89
all 44153
imp 44154 89
= 2529 1
= 1 19596
subst 44157 1487 19626 19655 19653
* 6126 17
* 6223 133
= 44160 1
+ 5611 384
+ 786 1243
= 44163 1
+ 17 384
+ 133 1243
= 44166 134
refl 44165
law 44168
subst 44167 384 1384 19693 44169
+ 1 1243
= 44163 44171
refl 44162
law 44173
subst 44172 5611 17 8062 44174
subst 44164 44165 19626 44170 44175
spec 43278 17 43279
subst 44161 44162 19626 44176 44177
= 2529 3632
refl 35257
law 44180
subst 44179 319 6126 6253 44181
subst 44156 44159 19626 44178 44182
subst 44156 19626 1487 44158 44183
= 35257 35257
= 607 2529
imp 44186 89
spec 44187 17 5750
mp 44185 44188 44181
intro 44189
subst 44155 35257 1487 44184 44190
subst 44150 319 1 44151 44191
subst 852 1487 5 44137 44192
mp 304 5750 44193
intro 44194
mp 44054 44145 44195
intro 44196
dne 44197
intro 44198
mp 1500 44136 44199
intro 44200
mp 1503 5750 44201
intro 44202
mp 1490 44081 44203
intro 44204
dne 44205
intro 44206
intro 44207
intro 44208
gen 44209
gen 44210
gen 44211
gen 44212
mp 1510 44030 44213
intro 44214
imp 282 856
imp 856 282
imp 44217 89
imp 44216 44218
imp 533 1418
all 44220
imp 404 763
imp 304 44222
all 44223
= 59 167
imp 44225 89
all 44226
imp 44227 89
imp 44228 304
imp 304 44228
imp 44230 89
imp 44229 44231
imp 44232 89
imp 44224 44233
all 44234
spec 1444 5 5750
spec 44235 1 44236
spec 1442 17 44237
mp 32571 5750 5750
intro 44239
intro 44240
mp 32573 5750 44241
intro 44242
dne 44243
spec 32570 1 44244
mp 533 44245 5750
mp 764 44246 5750
subst 533 1 133 44247 5750
mp 1178 5750 44248
intro 44249
dne 44250
intro 44251
intro 44252
gen 44253
mp 44221 44238 44254
mp 44216 5750 5750
intro 44256
intro 44257
mp 44219 44255 44258
intro 44259
dne 44260
mp 282 44261 5750
intro 44262
intro 44263
mp 1458 5750 44264
imp 33409 35957
all 34075
spec 285 17 5750
spec 44267 1 44268
spec 44266 5 44269
mp 1456 5750 5750
mp 856 44270 44271
subst 3252 64 59 42424 44272
mp 282 5750 44273
intro 44274
imp 1178 3373
spec 44267 5 44268
spec 44276 1 44277
mp 278 44278 5750
mp 282 5750 44279
intro 44280
mp 1456 44275 44281
intro 44282
dne 44283
intro 44284
mp 1459 44265 44285
intro 44286
intro 44287
gen 44288
gen 44289
gen 44290
mp 1466 44215 44291
intro 44292
imp 1388 304
imp 304 1388
imp 44295 89
imp 44294 44296
= 59 11914
imp 44298 89
all 44299
imp 44300 89
imp 44301 452
imp 452 44301
imp 44303 89
imp 44302 44304
imp 44305 89
imp 44224 44306
imp 44228 533
imp 533 44228
imp 44309 89
imp 44308 44310
imp 44311 89
imp 1420 44312
all 44313
spec 1432 5 5750
spec 44314 17 44315
spec 44307 1 44316
mp 1436 44317 5750
mp 44294 5750 5750
intro 44319
intro 44320
mp 44297 44318 44321
intro 44322
dne 44323
subst 852 69 16587 18638 5750
mp 1388 44324 44325
intro 44326
mp 1437 5750 44327
= 70 169
imp 44329 89
all 44330
imp 44331 89
imp 2035 44332
spec 284 5 44139
spec 44333 17 44334
mp 304 44335 5750
subst 852 16587 69 35855 44336
intro 44337
mp 1438 44328 44338
intro 44339
intro 44340
gen 44341
gen 44342
gen 44343
mp 1445 44293 44344
intro 44345
= 59 169
imp 44347 89
all 44348
imp 44349 89
imp 452 966
imp 304 44351
all 44352
imp 44353 89
imp 1405 44354
imp 44355 89
imp 44356 89
imp 97 44357
imp 44358 89
= 55 133
imp 44360 89
all 44361
imp 44362 89
imp 533 966
imp 452 44364
all 44365
imp 44366 89
imp 44363 44367
imp 44368 89
imp 44369 89
imp 1405 44370
imp 44371 89
= 59 1243
imp 44373 89
all 44374
imp 44375 89
= 59 12361
imp 44377 89
all 44378
imp 44379 89
imp 44376 44380
imp 44228 44381
imp 44372 44382
= 55 148
imp 44384 89
all 44385
imp 44386 89
imp 404 966
imp 533 44388
all 44389
imp 44390 89
imp 44387 44391
imp 44392 89
imp 44393 89
imp 44363 44394
imp 44395 89
= 59 8516
imp 44397 89
all 44398
imp 44399 89
imp 1383 44400
imp 1388 44401
imp 44396 44402
all 44403
imp 1364 533
imp 404 44405
all 44406
imp 44407 89
imp 1356 44408
imp 44409 89
imp 44410 89
imp 1360 44411
imp 44412 89
imp 1378 1388
imp 1383 44414
imp 44413 44415
all 44416
all 44417
spec 1395 1 5750
spec 1394 5 44419
spec 44418 51 44420
spec 44404 17 44421
spec 44383 1 44422
spec 1416 1 5750
spec 1415 5 44424
mp 1420 44425 5750
mp 44359 44423 44426
= 2388 70
spec 44348 17 5750
subst 31800 70 2388 19151 31802
mp 44428 44429 44430
intro 44431
mp 44350 44427 44432
mp 1424 44433 5750
subst 852 8516 17 19641 44434
intro 44435
mp 1425 5750 44436
spec 44138 5 44140
mp 452 44438 5750
intro 44439
mp 1426 44437 44440
intro 44441
intro 44442
gen 44443
gen 44444
gen 44445
mp 1433 44346 44446
intro 44447
spec 97 5 5750
mp 1405 5750 44449
spec 97 1 5750
mp 97 5750 44451
spec 1397 1 5750
spec 994 51 44453
spec 44220 1 5750
mp 452 44455 5750
mp 304 44456 5750
mp 763 44454 44457
intro 44458
intro 44459
gen 44460
mp 1408 44452 44461
intro 44462
mp 1411 44450 44463
intro 44464
intro 44465
gen 44466
gen 44467
mp 1417 44448 44468
intro 44469
spec 92 5 5750
subst 856 5 1 5750 44471
intro 44472
gen 44473
gen 44474
mp 1398 44470 44475
intro 44476
= 59 20201
imp 44478 89
all 44479
imp 44480 89
= 59 3522
imp 44482 89
all 44483
imp 44484 89
= 59 12321
imp 44486 89
all 44487
imp 44488 89
= 59 17977
imp 44490 89
all 44491
imp 44492 89
imp 44493 304
imp 44489 44494
all 44495
imp 44496 89
imp 44485 44497
imp 44498 89
imp 44499 89
imp 44481 44500
imp 44501 89
imp 44502 89
all 44503
= 59 26899
imp 44505 89
all 44506
imp 44507 89
imp 44508 1070
all 44509
imp 44510 89
imp 304 44511
imp 44512 89
imp 44513 89
imp 44489 44514
imp 44515 89
imp 44516 89
all 44517
imp 44518 89
spec 1336 18338 5750
spec 44519 4941 44520
= 70 11914
imp 44522 89
all 44523
imp 44524 89
= 274 3522
imp 44526 89
all 44527
imp 44528 89
= 274 20201
imp 44530 89
all 44531
imp 44532 89
mp 44499 5750 5750
intro 44534
intro 44535
mp 44501 5750 44536
intro 44537
dne 44538
mp 44496 5750 5750
intro 44540
intro 44541
mp 44498 44539 44542
intro 44543
dne 44544
spec 44495 17 44545
= 1374 1374
spec 44531 400 5750
refl 1374
law 44549
mp 44547 44548 44550
intro 44551
mp 44533 44546 44552
= 1379 1379
spec 44527 148 5750
refl 1379
law 44556
mp 44554 44555 44557
intro 44558
mp 44529 44553 44559
= 274 26493
imp 44561 89
all 44562
imp 44563 89
= 70 26493
imp 44565 89
all 44566
imp 44567 89
imp 856 3252
imp 1178 44569
all 33415
spec 860 17 5750
spec 44571 5 44572
spec 44570 11914 44573
= 274 17977
imp 44575 89
all 44576
imp 44577 89
= 274 12321
imp 44579 89
all 44580
imp 44581 89
= 59 20180
imp 44583 89
all 44584
imp 44585 89
imp 44586 452
imp 44508 44587
= 70 17977
imp 44589 89
all 44590
imp 44591 89
all 44588
imp 44593 89
imp 44592 44594
= 70 12321
imp 44596 89
all 44597
imp 44598 89
imp 44595 89
imp 44600 89
imp 44599 44601
mp 44600 5750 5750
intro 44603
intro 44604
mp 44602 5750 44605
intro 44606
dne 44607
mp 44593 5750 5750
intro 44609
intro 44610
mp 44595 44608 44611
intro 44612
dne 44613
spec 44588 17 44614
mp 44582 44615 5750
mp 44578 44616 5750
mp 278 44574 44617
= 59 26486
imp 44619 89
all 44620
imp 44621 89
= 18681 1118
imp 44623 89
all 44624
imp 44625 89
imp 852 44626
= 20265 1976
imp 44628 89
all 44629
imp 44630 89
imp 852 44631
all 44632
spec 1345 133 5750
spec 44633 1 44634
spec 44627 148 44635
imp 31289 1364
imp 31404 44637
= 1120 548
imp 44639 89
all 44640
imp 44641 89
all 44638
imp 44643 89
imp 44642 44644
imp 44645 89
imp 44646 89
imp 36006 44647
mp 44646 5750 5750
intro 44649
intro 44650
mp 44648 5750 44651
intro 44652
dne 44653
mp 44643 5750 5750
intro 44655
intro 44656
mp 44645 44654 44657
intro 44658
dne 44659
spec 44638 1 44660
= 18645 12321
imp 44662 89
all 44663
imp 44664 89
imp 44626 852
imp 40574 44666
imp 13680 89
imp 44631 852
imp 44668 44669
all 44670
spec 1351 133 5750
spec 44671 1 44672
spec 44667 548 44673
mp 13441 44674 5750
= 1 1151
subst 44676 274 5 5750 34172
mp 44599 5750 5750
intro 44678
intro 44679
mp 44602 5750 44680
intro 44681
dne 44682
subst 44508 5 274 44677 44683
mp 44665 44675 44684
mp 31289 44661 44685
= 18645 17977
imp 44687 89
all 44688
imp 44689 89
spec 44667 400 44673
mp 13441 44691 5750
mp 44592 5750 5750
intro 44693
intro 44694
mp 44595 44608 44695
intro 44696
dne 44697
subst 44586 5 274 44677 44698
mp 44690 44692 44699
mp 1364 44686 44700
mp 404 44636 44701
subst 44622 274 5 5750 44702
mp 44568 44618 44703
mp 44564 5750 44704
intro 44705
gen 44706
mp 855 44560 44707
intro 44708
dne 44709
mp 44525 5750 44710
intro 44711
gen 44712
mp 44504 44521 44713
intro 44714
dne 44715
mp 1388 5750 44716
intro 44717
= 1 1384
= 3632 0
spec 49 17 5750
subst 44720 0 5 38677 44721
refl 16587
law 44723
subst 44719 16587 0 44722 44724
spec 102 1 5750
subst 852 0 16587 44725 44726
mp 1388 5750 44727
intro 44728
mp 1719 44718 44729
intro 44730
dne 44731
intro 44732
intro 44733
intro 44734
gen 44735
gen 44736
gen 44737
gen 44738
gen 44739
mp 1396 44477 44740
intro 44741
spec 276 1 5750
= 169 17
= 38547 241
* 133 214
= 38550 44746
= 167 133
imp 44747 44748
spec 38559 17 38560
spec 44749 1 44750
= 38563 274
* 167 400
= 44753 1
* 6084 17
= 44755 1
subst 44756 167 1379 12371 5750
* 5 11914
= 1 44755
* 26493 17
= 44760 1
* 148 1374
= 44762 1
* 4941 148
spec 38616 148 38617
= 44753 10915
refl 32507
law 44767
subst 44766 169 4941 33045 44768
= 1 44753
spec 38625 148 38626
subst 44770 32507 32502 44771 44768
subst 44763 32507 44764 44769 44772
subst 44763 44764 44758 44765 44773
* 148 7203
= 44775 1153
refl 32517
law 44777
subst 44776 1151 18338 18676 44778
* 26493 1
* 148 1120
= 44780 44781
spec 26968 148 26969
spec 44782 5 44783
subst 44761 32517 32502 44779 44784
subst 44761 32502 44758 44774 44785
= 44755 2388
refl 32465
law 44788
subst 44787 1243 11914 38583 44789
subst 44756 32499 44758 44786 44790
subst 44759 32465 44758 44791 44789
subst 44754 44764 44758 44765 44769
subst 44754 44758 32465 44792 44793
subst 44754 32465 1379 44757 44794
subst 44752 148 214 5750 44795
mp 44745 44751 44796
mp 44744 5750 44797
intro 44798
gen 44799
mp 13444 13446 44800
intro 44801
dne 44802
mp 849 44743 44803
intro 44804
mp 278 5750 44805
intro 44806
gen 44807
mp 1341 5750 44808
intro 44809
dne 44810
intro 44811
intro 44812
gen 44813
gen 44814
gen 44815
mp 1352 44742 44816
intro 44817
* 1243 1
= 44819 167
imp 44820 89
all 44821
imp 44822 89
spec 44821 1 5750
mp 1339 44824 32534
intro 44825
mp 44823 5750 44826
intro 44827
gen 44828
mp 851 5750 44829
intro 44830
dne 44831
intro 44832
gen 44833
gen 44834
gen 44835
mp 1346 44818 44836
intro 44837
imp 404 1070
all 44839
imp 44840 89
imp 304 44841
imp 44842 89
imp 44843 89
imp 533 44844
imp 44845 89
imp 44846 89
all 44847
imp 44848 89
imp 8587 44849
imp 897 1331
all 44851
spec 1334 5 5750
spec 44852 5 44853
spec 44850 1 44854
mp 8577 44855 38366
gen 44856
gen 44857
mp 1337 44838 44858
intro 44859
imp 23736 1331
all 44861
all 44862
imp 1334 44863
all 44864
imp 23792 1331
all 44866
all 44867
ind 1334
imp 452 1007
all 44870
imp 44871 89
imp 92 44872
imp 44873 89
imp 44874 89
imp 304 44875
imp 44876 89
spec 1329 1 5750
imp 28664 89
all 44879
imp 44880 89
imp 452 452
imp 304 44882
all 44883
imp 44884 89
imp 44881 44885
imp 44886 89
imp 44887 89
imp 852 44888
imp 44889 89
spec 1005 5 5750
mp 23792 44891 5750
subst 986 5 0 44892 8857
spec 1015 1 5750
subst 44890 0 5 44893 44894
mp 44877 44878 44895
intro 44896
intro 44897
gen 44898
gen 44899
mp 44868 44869 44900
imp 1031 776
= 1034 17
imp 44903 89
all 44904
imp 44905 89
imp 44906 89
imp 459 44907
imp 44908 89
imp 529 44909
imp 44910 89
imp 44902 44911
imp 44912 89
imp 44913 89
all 44914
spec 1067 5 39618
imp 1322 89
all 44917
imp 44918 89
imp 1204 89
all 44920
imp 23007 1331
imp 22178 1331
all 44923
spec 44924 1 5750
spec 44922 17 44925
spec 41128 319 41129
mp 44910 5750 5750
intro 44928
intro 44929
mp 44912 5750 44930
intro 44931
dne 44932
mp 529 44933 40540
mp 459 5750 5750
intro 44935
intro 44936
mp 44908 44934 44937
intro 44938
dne 44939
mp 459 44927 44940
mp 5066 44941 5750
mp 24757 44059 44942
mp 399 44926 44943
imp 1364 1188
all 44945
imp 44946 89
imp 533 44947
imp 44948 89
imp 44949 89
imp 404 44950
imp 44951 89
imp 44952 89
all 44953
imp 44954 89
spec 44953 1 5750
imp 1944 24377
+ 1120 133
= 44958 148
imp 44959 89
all 44960
imp 44961 89
imp 44962 89
imp 804 44963
imp 44964 89
imp 1950 44965
imp 44966 89
imp 44957 44967
imp 44968 89
imp 1364 304
imp 533 44970
all 44971
imp 44972 89
imp 404 44973
imp 44974 89
imp 44975 89
imp 452 44976
imp 44977 89
imp 44978 44952
imp 44969 44979
imp 13680 40484
= 40137 400
imp 44982 89
all 44983
imp 44984 89
imp 44985 89
imp 719 44986
imp 44987 89
imp 31277 44988
imp 44989 89
imp 44981 44990
imp 44991 89
imp 31289 304
imp 452 44993
all 44994
imp 44995 89
imp 1364 44996
imp 44997 89
imp 44998 89
imp 304 44999
imp 45000 89
imp 31289 44970
all 45002
imp 45003 89
imp 404 45004
imp 45005 89
imp 45006 89
imp 1364 45007
imp 45008 89
imp 45001 45009
imp 44992 45010
all 45011
imp 13759 1297
= 40181 133
imp 45014 89
all 45015
imp 45016 89
imp 45017 89
imp 2620 45018
imp 45019 89
imp 31392 45020
imp 45021 89
imp 45013 45022
imp 45023 89
imp 31404 304
imp 452 45025
all 45026
imp 45027 89
imp 31289 45028
imp 45029 89
imp 45030 89
imp 304 45031
imp 45032 89
imp 31404 1079
all 45034
imp 45035 89
imp 452 45036
imp 45037 89
imp 45038 89
imp 31289 45039
imp 45040 89
imp 45033 45041
imp 45024 45042
all 45043
all 45044
spec 1327 133 5750
spec 45045 17 45046
spec 45012 5 45047
spec 44980 1 45048
mp 1314 45049 5750
mp 1204 45050 5750
mp 1322 44956 45051
intro 45052
mp 44955 5750 45053
intro 45054
gen 45055
mp 44921 44944 45056
intro 45057
dne 45058
mp 44919 5750 45059
intro 45060
gen 45061
mp 44915 44916 45062
intro 45063
dne 45064
mp 1331 5750 45065
intro 45066
subst 44890 0 5 38677 44894
mp 44877 44878 45068
intro 45069
mp 1331 5750 45070
intro 45071
mp 1719 45067 45072
intro 45073
dne 45074
intro 45075
gen 45076
gen 45077
intro 45078
gen 45079
mp 44865 44901 45080
mp 1335 44860 45081
intro 45082
imp 404 44970
all 45084
imp 45085 89
imp 404 45086
imp 45087 89
imp 45088 89
imp 533 45089
imp 45090 89
imp 45091 44952
imp 1364 1070
all 45093
imp 45094 89
imp 304 45095
imp 45096 89
imp 45097 89
imp 404 45098
imp 45099 89
imp 452 44970
all 45101
imp 45102 89
imp 404 45103
imp 45104 89
imp 45105 89
imp 304 45106
imp 45107 89
imp 45100 45108
all 45109
spec 1090 17 5750
spec 45110 133 45111
spec 45092 1 45112
= 1129 41100
imp 45114 89
all 45115
imp 45116 89
imp 45117 89
all 45118
imp 45119 89
= 39820 40610
imp 45121 89
all 45122
imp 45123 89
imp 45124 89
all 45125
imp 45126 89
imp 44978 45091
imp 45127 45128
= 40720 40768
imp 45130 89
all 45131
imp 45132 89
imp 45133 89
all 45134
imp 45135 89
imp 404 44993
all 45137
imp 45138 89
imp 1364 45139
imp 45140 89
imp 45141 89
imp 533 45142
imp 45143 89
imp 45144 45001
imp 45136 45145
all 45146
+ 148 17638
= 45148 40636
imp 45149 89
all 45150
imp 45151 89
imp 45152 89
all 45153
imp 45154 89
imp 533 45025
all 45156
imp 45157 89
imp 31289 45158
imp 45159 89
imp 45160 89
imp 452 45161
imp 45162 89
imp 45163 45033
imp 45155 45164
all 45165
all 45166
spec 1209 133 5750
spec 45167 5 45168
spec 45147 17 45169
spec 45129 1 45170
imp 1944 1032
= 1964 148
imp 45173 89
all 45174
imp 45175 89
imp 45176 89
imp 1252 45177
imp 45178 89
imp 1950 45179
imp 45180 89
imp 45172 45181
imp 45182 89
= 40752 40610
imp 45184 89
all 45185
imp 45186 89
imp 45187 89
all 45188
imp 45189 89
imp 45183 45190
spec 40006 133 40007
spec 45191 5 45192
mp 1314 45193 5750
mp 45120 45171 45194
mp 1204 45195 5750
mp 1196 45113 45196
intro 45197
intro 45198
gen 45199
gen 45200
gen 45201
gen 45202
mp 1328 45083 45203
intro 45204
= 19583 148
imp 45206 89
imp 1215 45207
imp 45208 89
imp 45209 89
all 45210
imp 45211 89
imp 529 45212
imp 45213 89
imp 40016 45214
imp 45215 89
imp 45216 89
all 45217
imp 31068 89
imp 459 45219
imp 45220 89
imp 45221 89
all 45222
imp 45223 89
imp 261 45224
imp 45225 89
imp 1233 45226
imp 45227 89
imp 45228 89
all 45229
imp 45230 89
spec 1241 17 5750
spec 45231 5 45232
= 1152 39976
imp 45234 89
all 45235
imp 45236 89
imp 45237 89
all 45238
imp 45239 89
spec 45238 1 5750
+ 133 12135
= 41031 45242
spec 1286 0 5750
= 1106 1
+ 169 17
= 45246 1
+ 148 12136
= 1 45248
= 45248 1
= 45248 149
refl 45242
law 45252
subst 45251 12135 0 12139 45253
subst 45250 6237 133 6243 45254
subst 45249 45242 133 45255 45253
= 168 400
imp 45257 89
imp 1252 45258
imp 45259 89
imp 45260 89
all 45261
imp 45262 89
imp 395 45263
imp 45264 89
imp 40296 45265
imp 45266 89
imp 1296 7669
= 40036 400
imp 45269 89
all 45270
imp 45271 89
imp 45272 89
imp 1215 45273
imp 45274 89
imp 395 45275
imp 45276 89
imp 45268 45277
imp 45278 89
imp 45279 45206
imp 45267 45280
imp 1944 1051
= 9993 548
imp 45283 89
imp 7781 45284
imp 45285 89
imp 45286 89
all 45287
imp 45288 89
imp 1950 45289
imp 45290 89
imp 45282 45291
imp 45292 89
imp 1944 3020
= 1964 548
imp 45295 89
all 45296
imp 45297 89
imp 45298 89
imp 1252 45299
imp 45300 89
imp 1950 45301
imp 45302 89
imp 45294 45303
imp 45304 89
imp 45305 1254
imp 45293 45306
all 45307
= 1216 555
imp 45309 89
imp 1215 45310
imp 45311 89
imp 45312 89
all 45313
imp 45314 89
imp 529 45315
imp 45316 89
imp 1211 45317
imp 45318 89
imp 1031 7782
= 1034 555
imp 45321 89
all 45322
imp 45323 89
imp 45324 89
imp 459 45325
imp 45326 89
imp 529 45327
imp 45328 89
imp 45320 45329
imp 45330 89
= 1017 548
imp 45331 45332
imp 45319 45333
all 45334
all 45335
spec 1282 133 5750
spec 45336 17 45337
spec 45308 1 45338
spec 45281 5 45339
mp 45216 45340 5750
mp 2011 45341 5750
subst 45247 133 45242 45256 45342
+ 2388 5
= 1 45246
= 45246 42
refl 1053
law 45347
subst 45346 70 2388 19151 45348
subst 45345 1053 45344 45349 45348
+ 5 2388
spec 33949 2388 33950
= 1106 25
refl 41031
law 45354
subst 45353 70 2388 19151 45355
subst 45245 45351 45344 45352 45356
subst 45245 45344 1053 45350 45357
subst 45245 1053 45242 45343 45358
mp 45243 45244 45359
intro 45360
mp 1288 45241 45361
intro 45362
mp 45240 5750 45363
intro 45364
gen 45365
mp 45218 45233 45366
intro 45367
dne 45368
intro 45369
gen 45370
gen 45371
gen 45372
mp 1295 45205 45373
intro 45374
imp 1296 1031
= 42492 400
imp 45377 89
imp 1252 45378
imp 45379 89
imp 45380 89
all 45381
imp 45382 89
imp 395 45383
imp 45384 89
imp 45376 45385
imp 45386 89
imp 45279 1220
imp 45387 45388
imp 395 45389
imp 45305 1257
imp 45293 45391
imp 1950 45392
all 45393
imp 45332 89
imp 459 45395
imp 45396 89
imp 45331 45397
imp 45319 45398
imp 529 45399
all 45400
all 45401
spec 1276 133 5750
spec 45402 17 45403
spec 45394 5 45404
spec 45390 1 45405
mp 529 45406 40540
mp 1227 45407 5750
mp 1045 45408 5750
mp 1018 5750 5750
intro 45410
intro 45411
mp 1020 45409 45412
intro 45413
dne 45414
mp 1018 5750 45415
intro 45416
= 481 1
spec 3 1 5750
= 481 13
= 384 2388
subst 45421 17 0 5750 32050
subst 32047 1927 0 40983 45422
refl 1017
law 45424
subst 45420 69 0 45423 45425
subst 45418 2 1 45419 45426
subst 45418 1 133 40551 45427
mp 1018 5750 45428
intro 45429
mp 1347 45417 45430
intro 45431
dne 45432
intro 45433
intro 45434
gen 45435
gen 45436
gen 45437
gen 45438
mp 1283 45375 45439
intro 45440
mp 1224 5750 5750
intro 45442
intro 45443
mp 1226 5750 45444
intro 45445
dne 45446
mp 529 45447 5750
= 481 148
imp 45449 89
imp 1302 45450
imp 45451 89
+ 6084 1
= 45453 548
imp 45454 89
imp 7781 45455
imp 45456 89
imp 1297 89
imp 15029 45458
+ 1243 5
= 45460 400
imp 45461 89
imp 547 45462
imp 45463 89
+ 6084 17
= 45465 548
imp 45466 89
imp 1529 45467
imp 45468 89
imp 40370 40404
imp 45469 45470
+ 27334 133
= 45472 555
imp 45473 89
imp 7566 45474
imp 45475 89
imp 34447 24379
imp 45477 89
imp 40385 45478
imp 45476 45479
all 45480
+ 27336 17
= 45482 726
imp 45483 89
imp 2284 45484
imp 45485 89
= 548 5
imp 45487 1260
imp 45488 89
imp 40401 45489
imp 45486 45490
all 45491
all 45492
spec 40427 133 40443
spec 45493 5 45494
spec 45481 1 45495
spec 45471 17 45496
mp 45464 45497 5750
mp 40354 45498 5750
mp 1297 5750 5750
intro 45500
intro 45501
mp 45459 45499 45502
intro 45503
dne 45504
subst 45457 5 17 45505 5750
intro 45506
mp 40354 45507 40459
mp 1248 5750 45508
intro 45509
gen 45510
mp 40348 5750 45511
intro 45512
dne 45513
intro 45514
mp 40349 45515 40473
intro 45516
mp 1302 45517 40481
intro 45518
mp 395 40494 5750
mp 40352 45519 45520
intro 45521
mp 1217 5750 5750
intro 45523
intro 45524
mp 1219 5750 45525
intro 45526
dne 45527
mp 1217 45522 45528
intro 45529
mp 1215 5750 5750
intro 45531
intro 45532
mp 1219 5750 45533
intro 45534
dne 45535
mp 1215 45530 45536
intro 45537
mp 1220 45538 5750
mp 45452 5750 45539
intro 45540
gen 45541
mp 1222 45448 45542
intro 45543
dne 45544
intro 45545
intro 45546
intro 45547
gen 45548
gen 45549
gen 45550
gen 45551
mp 1277 45441 45552
intro 45553
= 400 214
imp 45555 89
all 45556
spec 373 148 5750
spec 39909 148 39910
mp 31992 45559 39915
intro 40457
intro 45561
mp 1247 5750 45562
intro 45563
dne 45564
mp 804 45560 45565
mp 1950 45558 45566
= 148 17
imp 1258 89
imp 45568 45569
imp 45570 89
* 214 148
+ 45572 133
= 45573 548
imp 45574 89
imp 41892 45575
imp 45576 89
* 214 17
+ 45578 5
= 45579 548
imp 45580 89
imp 194 45581
imp 45582 89
imp 13642 6017
imp 11411 45584
spec 235 148 5750
spec 45585 17 45586
* 6 133
+ 45588 17
= 45589 555
+ 58 148
= 45591 555
imp 45592 399
imp 45590 45593
imp 42377 45594
+ 2435 133
= 45596 726
+ 2651 400
= 45598 726
imp 45599 225
imp 45597 45600
imp 4240 45601
all 45602
+ 4671 148
= 45604 908
= 623 908
imp 45606 225
imp 45605 45607
imp 3978 45608
all 45609
all 45610
= 605 2357
= 608 2357
imp 45613 225
imp 45612 45614
imp 603 45615
all 45616
all 45617
all 45618
= 605 2285
= 608 2285
imp 45621 225
imp 45620 45622
imp 603 45623
all 45624
all 45625
all 45626
all 45627
spec 617 548 5750
spec 45628 1 45629
spec 45619 5 45630
spec 45611 133 45631
spec 45603 17 45632
spec 45595 148 45633
mp 194 45634 5750
mp 45580 45635 5750
mp 45574 45636 5750
mp 14557 45587 45637
= 2719 189
imp 45639 89
all 45640
imp 45641 89
* 6 400
+ 45643 148
= 45644 555
+ 58 17
= 45646 555
imp 45647 13642
imp 45645 45648
imp 45642 45649
= 4494 319
imp 45651 89
all 45652
imp 45653 89
+ 2435 400
= 45655 726
+ 2651 133
= 45657 726
imp 45658 225
imp 45656 45659
imp 45654 45660
all 45661
= 2698 597
imp 45663 89
all 45664
imp 45665 89
+ 4671 548
= 45667 908
imp 45668 45607
imp 45666 45669
all 45670
all 45671
spec 45619 133 45630
spec 45672 5 45673
spec 45662 148 45674
spec 45650 17 45675
mp 41892 45676 5750
mp 45574 45677 5750
mp 45580 45678 5750
mp 14536 45638 45679
mp 45568 5750 45680
+ 45572 5
= 45573 45682
= 6142 42
imp 45684 45568
spec 34449 5 34450
spec 45685 45572 45686
= 45644 1
= 45589 45646
subst 3020 148 17 45680 6507
refl 45579
law 45691
subst 45689 17 148 45690 45692
= 1 45589
subst 45694 45579 548 5750 45692
subst 7515 45579 45682 45693 45695
subst 45688 548 45682 45696 5750
mp 45683 45687 45697
mp 1258 45681 45698
intro 45699
intro 45700
mp 45580 5750 5750
intro 45702
intro 45703
mp 45582 5750 45704
intro 45705
dne 45706
mp 45580 45701 45707
intro 45708
mp 194 5750 5750
intro 45710
intro 45711
mp 45582 5750 45712
intro 45713
dne 45714
mp 194 45709 45715
intro 45716
+ 3632 17
= 45718 555
imp 45719 89
imp 5797 45720
imp 45721 89
subst 45722 400 214 5750 5750
mp 45583 45717 45723
intro 45724
mp 45574 5750 5750
intro 45726
intro 45727
mp 45576 5750 45728
intro 45729
dne 45730
mp 45574 45725 45731
intro 45732
mp 41892 5750 5750
intro 45734
intro 45735
mp 45576 5750 45736
intro 45737
dne 45738
mp 41892 45733 45739
intro 45740
+ 10915 148
= 45742 555
imp 45743 89
imp 7579 45744
imp 45745 89
subst 45746 400 214 5750 5750
mp 45577 45741 45747
mp 45571 5750 45748
intro 45749
gen 45750
mp 45557 45567 45751
intro 45752
dne 45753
intro 45754
intro 45755
gen 45756
gen 45757
gen 45758
gen 45759
gen 45760
gen 45761
mp 1270 45554 45762
intro 45763
= 1017 148
imp 45765 89
imp 459 45766
imp 45767 89
imp 45768 89
all 45769
imp 45770 89
imp 45771 89
all 45772
imp 45773 89
imp 265 45774
spec 1029 5 5750
spec 45775 1 45776
mp 265 45777 23873
imp 45218 89
imp 1257 89
all 45780
imp 45781 89
imp 395 45782
imp 45783 89
imp 40035 45784
imp 45785 89
imp 45786 89
all 45787
imp 45788 89
spec 45787 5 5750
imp 1220 45387
imp 1257 45293
all 45792
imp 45397 45319
all 45794
all 45795
spec 1231 133 5750
spec 45796 17 45797
spec 45793 5 45798
spec 45791 1 45799
mp 1021 45800 5750
mp 1227 45790 45801
intro 45802
mp 45789 5750 45803
intro 45804
gen 45805
mp 1023 5750 45806
intro 45807
dne 45808
mp 45779 5750 45809
intro 45810
gen 45811
mp 1026 45778 45812
intro 45813
dne 45814
mp 1240 5750 45815
intro 45816
imp 212 3728
+ 35818 1
= 45819 17
imp 45820 89
imp 415 45821
imp 45822 89
imp 45823 89
all 45824
imp 45825 89
imp 265 45826
imp 45827 89
imp 45818 45828
imp 45829 89
spec 1238 0 5750
mp 45818 5750 22367
spec 7665 1 7666
mp 265 45833 5750
mp 7506 45834 23902
intro 45835
dne 45836
intro 45837
mp 45827 45832 45838
intro 45839
mp 45830 45831 45840
intro 45841
mp 1240 5750 45842
intro 45843
mp 213 45817 45844
intro 45845
dne 45846
gen 45847
gen 45848
mp 1242 45764 45849
intro 45850
= 252 189
imp 45852 89
all 45853
imp 45854 89
imp 207 265
imp 45855 45856
spec 33354 214 33355
spec 45857 17 45858
spec 39912 1 39913
mp 112 45860 5805
mp 256 45859 45861
mp 1020 5750 44937
intro 45863
dne 45864
mp 459 45862 45865
mp 529 31829 45866
mp 31828 45867 31833
intro 45868
dne 45869
intro 45870
mp 1211 5750 45871
spec 1221 1 5750
mp 1021 45873 5750
intro 45874
intro 45875
mp 1224 45872 45876
intro 45877
intro 45878
gen 45879
gen 45880
gen 45881
gen 45882
mp 1232 45851 45883
intro 45884
spec 1116 1 5750
spec 1115 5 45886
= 2045 39671
imp 45888 89
all 45889
imp 45890 89
imp 45891 89
all 45892
imp 45893 89
+ 148 70
= 39670 45895
imp 45896 89
all 45897
imp 45898 89
imp 45899 89
all 45900
imp 45901 89
= 39936 39757
imp 45903 89
all 45904
imp 45905 89
imp 45906 89
all 45907
imp 45908 89
= 39794 1917
imp 45910 89
all 45911
imp 45912 89
imp 45913 89
all 45914
imp 45915 89
= 39936 1917
imp 45917 89
all 45918
imp 45919 89
imp 45920 89
all 45921
imp 45922 89
imp 45916 45923
imp 45909 45924
= 39955 1163
imp 45926 89
all 45927
imp 45928 89
imp 45929 89
all 45930
imp 45931 89
imp 1161 39962
imp 45932 45933
all 45934
spec 1149 1 5750
spec 1148 5 45936
spec 45935 17 45937
spec 45925 0 45938
imp 45916 39764
spec 1173 1 5750
spec 1172 17 45941
spec 45940 5 45942
= 70 400
imp 45944 89
all 45945
imp 45946 89
imp 40609 45916
imp 45947 45948
= 274 548
imp 45950 89
all 45951
imp 45952 89
imp 40767 1161
imp 45953 45954
all 45955
spec 1183 1 5750
spec 1182 133 45957
spec 45956 17 45958
spec 45949 5 45959
mp 1193 5750 5750
intro 45961
intro 45962
mp 1195 5750 45963
intro 45964
dne 45965
mp 533 5750 5750
intro 45967
intro 45968
mp 1192 45966 45969
intro 45970
dne 45971
mp 533 45960 45972
mp 1128 45973 5750
mp 2053 45943 45974
mp 45902 45939 45975
spec 1186 1 5750
spec 1185 17 45977
intro 38436
mp 1195 5750 45979
intro 45980
dne 45981
mp 452 45978 45982
mp 45894 45976 45983
mp 39678 45887 45984
mp 304 5750 45985
mp 533 5750 45972
imp 1364 452
imp 404 45988
all 45989
imp 45990 89
imp 45947 45991
imp 45992 89
imp 45993 89
imp 32443 45994
mp 45993 5750 5750
intro 45996
intro 45997
mp 45995 5750 45998
intro 45999
dne 46000
mp 45990 5750 5750
intro 46002
intro 46003
mp 45992 46001 46004
intro 46005
dne 46006
spec 45989 1 46007
+ 400 69
= 46009 39671
imp 46010 89
all 46011
imp 46012 89
imp 46013 89
all 46014
imp 46015 89
spec 1115 133 45886
= 46009 45895
imp 46018 89
all 46019
imp 46020 89
imp 46021 89
all 46022
imp 46023 89
+ 548 169
= 46025 39757
imp 46026 89
all 46027
imp 46028 89
imp 46029 89
all 46030
imp 46031 89
= 46025 1917
imp 46033 89
all 46034
imp 46035 89
imp 46036 89
all 46037
imp 46038 89
imp 45916 46039
imp 46032 46040
+ 555 1151
= 46042 1163
imp 46043 89
all 46044
imp 46045 89
imp 46046 89
all 46047
imp 46048 89
= 46042 1154
imp 46050 89
all 46051
imp 46052 89
imp 46053 89
all 46054
imp 46055 89
imp 1161 46056
imp 46049 46057
all 46058
spec 1148 133 45936
spec 46059 17 46060
spec 46041 0 46061
= 2045 40893
imp 46063 89
all 46064
imp 46065 89
imp 46066 89
all 46067
imp 46068 89
spec 45940 133 45942
= 70 548
imp 46071 89
all 46072
imp 46073 89
imp 40727 45916
imp 46074 46075
= 274 555
imp 46077 89
all 46078
imp 46079 89
imp 40595 1161
imp 46080 46081
all 46082
spec 1182 148 45957
spec 46083 17 46084
spec 46076 133 46085
mp 404 46086 5750
imp 40633 40706
spec 40786 133 40787
spec 46088 17 46089
mp 1986 46090 5750
mp 45127 46087 46091
mp 46069 46070 46092
mp 46024 46062 46093
mp 452 45978 5750
mp 45894 46094 46095
mp 46016 46017 46096
mp 533 46008 46097
mp 404 46098 5750
intro 46099
intro 46100
gen 46101
mp 1198 45987 46102
intro 46103
mp 1201 45986 46104
intro 46105
intro 46106
intro 46107
gen 46108
gen 46109
gen 46110
gen 46111
mp 1210 45885 46112
intro 46113
= 1152 39944
imp 46115 89
all 46116
imp 46117 89
imp 46118 89
all 46119
imp 46120 89
+ 17 12136
= 46122 1107
imp 46123 89
all 46124
imp 46125 89
spec 46119 0 5750
= 41030 39671
spec 46124 1 5750
= 46122 1
= 169 1
+ 0 169
= 1 46132
= 46132 1
+ 0 2388
spec 3 2388 5750
= 46132 2
refl 39671
law 46138
subst 46137 70 2388 19151 46139
subst 46134 46135 2388 46136 46140
subst 46133 39671 2388 46141 46139
subst 46131 2388 39671 46142 19151
subst 31800 70 5 5750 31802
subst 1259 70 39671 46143 46144
= 46122 25
refl 41030
law 46147
subst 46146 12135 0 12139 46148
subst 46130 22356 5 25074 46149
subst 46130 5 39671 46145 46150
mp 46128 46129 46151
intro 46152
mp 46126 46127 46153
intro 46154
mp 46121 5750 46155
intro 46156
gen 46157
mp 851 5750 46158
intro 46159
dne 46160
intro 46161
gen 46162
gen 46163
mp 1187 46114 46164
intro 46165
= 40720 40163
imp 46167 89
all 46168
imp 46169 89
imp 46170 89
all 46171
imp 46172 89
+ 548 17638
+ 400 20284
= 46174 46175
imp 46176 89
all 46177
imp 46178 89
imp 46179 89
all 46180
imp 46181 89
+ 400 25115
= 46183 40163
imp 46184 89
all 46185
imp 46186 89
spec 46180 69 5750
+ 148 25230
+ 133 20266
= 46189 46190
spec 46185 70 5750
= 46183 1
* 7218 5
+ 148 46194
* 17601 17
+ 400 46196
= 46197 1
+ 133 20265
* 17601 5
+ 148 46200
= 46201 1
+ 19122 133
* 555 169
+ 148 46204
= 1 46205
= 46205 1
+ 133 19122
spec 6143 19122 6144
= 46205 149
= 46204 1
* 548 2388
* 555 4941
= 46213 1
* 1 7218
* 5 17601
= 46216 59
refl 46215
law 46218
subst 46217 7218 17771 17777 46219
* 19125 17
spec 27390 17 27391
* 1978 17
* 19223 133
= 46224 3632
refl 46223
law 46226
subst 46225 1978 19125 19226 46227
= 1 46224
spec 20241 17 27401
subst 46229 46223 46212 46230 46227
subst 46214 46223 46221 46228 46231
subst 46214 46221 46215 46222 46232
subst 46214 46215 19122 46220 46233
= 46204 17773
refl 20266
law 46236
subst 46235 70 2388 19151 46237
subst 46211 46212 19122 46234 46238
refl 46190
law 46240
subst 46210 20266 19122 46239 46241
subst 46207 46208 46203 46209 46242
subst 46206 46190 46203 46243 46241
= 46201 149
= 46200 1
= 46200 64
refl 20265
law 46248
subst 46247 7218 17771 17777 46249
subst 46246 19213 19122 19236 46250
refl 46199
law 46252
subst 46245 20265 19122 46251 46253
subst 46202 46208 46203 46209 46254
subst 46202 46203 46190 46244 46255
+ 148 64
= 39820 46257
subst 17772 7218 400 5750 17779
subst 46258 400 7218 46259 41573
subst 41570 46199 46190 46256 46260
subst 41596 1121 46190 46261 5750
+ 400 2388
= 46197 46263
refl 46195
law 46265
subst 46264 7218 400 5750 46266
subst 46198 1119 46190 46262 46267
+ 21784 148
= 1 46197
+ 148 21784
spec 10838 21784 10839
= 46197 3031
= 46196 1
* 17771 5
* 17859 17
= 46276 1
* 133 20207
= 46278 1
spec 18644 548 18650
subst 25227 20164 27580 46280 21907
subst 46279 20164 21903 21908 46281
subst 46279 21903 21784 21904 46282
* 17 1976
* 133 11333
= 46285 274
refl 46284
law 46287
subst 46286 1976 3558 22003 46288
spec 19232 5 19233
subst 46277 46284 27580 46289 46290
subst 46277 27580 21784 46283 46291
= 46196 2388
refl 46194
law 46294
subst 46293 7218 17771 17777 46295
subst 46274 46275 21784 46292 46296
subst 46273 46194 21784 46297 46266
subst 46198 46271 46269 46272 46298
subst 46270 46195 46269 46299 46266
= 46183 3031
refl 46189
law 46302
subst 46301 25230 21784 25234 46303
subst 46193 46271 46269 46272 46304
subst 46193 46269 46195 46300 46305
subst 46193 46195 46190 46268 46306
mp 46191 46192 46307
intro 46308
mp 46187 46188 46309
intro 46310
mp 46182 5750 46311
intro 46312
gen 46313
mp 1124 5750 46314
intro 46315
dne 46316
mp 46173 5750 46317
intro 46318
gen 46319
mp 1127 5750 46320
intro 46321
dne 46322
mp 39828 5750 46323
intro 46324
gen 46325
mp 1177 5750 46326
intro 46327
dne 46328
intro 46329
intro 46330
gen 46331
gen 46332
gen 46333
gen 46334
mp 1184 46166 46335
intro 46336
spec 45125 1 5750
= 1154 1152
spec 45115 5 5750
+ 148 7203
= 1 46341
refl 1152
law 46343
subst 46342 1152 1154 5750 46344
mp 46339 46340 46345
intro 46346
mp 45117 46338 46347
intro 46348
mp 45127 5750 46349
intro 46350
gen 46351
mp 1157 5750 46352
intro 46353
dne 46354
mp 45120 5750 46355
intro 46356
gen 46357
mp 1160 5750 46358
intro 46359
dne 46360
intro 46361
gen 46362
gen 46363
gen 46364
mp 1174 46337 46365
intro 46366
= 40730 46175
imp 46368 89
all 46369
imp 46370 89
imp 46371 89
all 46372
imp 46373 89
+ 726 17649
+ 548 21815
= 46375 46376
imp 46377 89
all 46378
imp 46379 89
imp 46380 89
all 46381
imp 46382 89
* 726 154
+ 555 46384
= 46385 46175
imp 46386 89
all 46387
imp 46388 89
spec 46381 156 5750
* 555 156
+ 548 46391
* 555 25
+ 148 46393
= 46392 46394
spec 46387 25 5750
= 46385 1
+ 41662 19223
+ 555 17611
+ 46399 20299
= 46400 1
+ 400 11333
+ 46402 19223
+ 548 20281
+ 46404 20299
= 46405 1
+ 40720 11333
+ 548 20299
+ 46408 20281
= 46409 1
+ 40163 11333
+ 40210 20281
= 46412 1
+ 20207 148
+ 17774 46414
* 726 156
+ 400 46416
= 1 46417
= 46417 1
+ 17774 20207
+ 148 46420
+ 3602 18123
+ 400 46422
= 46423 1
+ 148 20207
+ 17774 46425
+ 400 18123
+ 3602 46427
+ 3602 1
= 46428 46429
spec 10838 20207 10839
refl 46426
law 46432
subst 46430 46425 46414 46431 46433
+ 400 46429
+ 3602 3031
= 46435 46436
spec 10873 17774 10874
spec 46437 20207 46438
subst 46424 46426 46415 46434 46439
= 46417 3031
= 46416 1
* 555 42
* 726 1897
= 46444 1
+ 17773 11333
+ 17638 20281
= 46447 1
+ 17774 11333
+ 3602 20281
= 46450 46429
refl 46449
law 46452
subst 46451 11333 20207 20287 46453
= 46447 20575
spec 20285 1 20286
refl 46446
law 46457
subst 46455 17773 17774 46456 46458
subst 46448 46449 46420 46454 46459
* 908 8
+ 17649 21815
= 46461 46462
all 46463
spec 74 555 5750
spec 46464 1 46465
spec 27465 17 46466
subst 46445 46446 46420 46460 46467
= 46416 20284
refl 46393
law 46470
subst 46469 25 42 41082 46471
subst 46442 46443 46420 46468 46472
refl 46394
law 46474
subst 46441 46393 46420 46473 46475
subst 46419 46421 46415 46440 46476
subst 46418 46394 46415 46477 46475
+ 17774 148
+ 46479 20207
+ 3602 400
+ 46481 18123
= 46482 1
+ 46481 1
= 46484 46436
+ 21858 5
+ 46486 1
+ 21858 8
= 46487 46488
all 46489
spec 23 17774 5750
spec 46490 148 46491
spec 46485 20207 46492
subst 46483 46426 46415 46434 46493
+ 46479 11333
+ 46481 20281
= 46496 46484
refl 46495
law 46498
subst 46497 11333 20207 20287 46499
= 46412 20575
= 40210 1
+ 148 17774
spec 10838 17774 10839
= 40210 3031
refl 40163
law 46506
subst 46505 17773 17774 46456 46507
subst 46502 46503 46479 46504 46508
refl 46411
law 46510
subst 46501 40163 46479 46509 46511
subst 46413 46495 46480 46500 46512
subst 46413 46480 46415 46494 46513
subst 46413 46415 46394 46478 46514
= 46409 20575
refl 46407
law 46517
subst 46516 40720 40163 5750 46518
subst 46410 46411 46394 46515 46519
+ 20207 400
+ 3489 46521
= 1 46409
+ 3489 400
+ 46524 20207
+ 20292 548
+ 46526 18123
= 46527 1
+ 400 20207
+ 3489 46529
+ 548 18123
+ 20292 46531
+ 20292 1
= 46532 46533
spec 17574 20207 17575
refl 46530
law 46536
subst 46534 46529 46521 46535 46537
+ 46526 1
+ 20292 2704
= 46539 46540
+ 21824 5
+ 46542 1
+ 21824 8
= 46543 46544
all 46545
spec 23 3489 5750
spec 46546 400 46547
spec 46541 20207 46548
subst 46528 46530 46522 46538 46549
+ 46524 11333
+ 46526 20281
= 46552 46539
refl 46551
law 46554
subst 46553 11333 20207 20287 46555
= 46408 1
+ 400 3489
spec 17574 3489 17575
= 46408 2704
refl 40720
law 46561
subst 46560 19223 3489 20302 46562
subst 46557 46558 46524 46559 46563
subst 46516 40720 46524 46564 46518
subst 46410 46551 46525 46556 46565
subst 46410 46525 46522 46550 46566
subst 46523 46407 46522 46567 46518
+ 46521 3489
+ 18123 548
+ 46570 20292
= 46571 1
+ 20207 46524
+ 18123 46533
+ 18123 1
+ 20292 46575
= 46574 46576
* 148 908
+ 46578 8
+ 46578 1
+ 5 46580
= 46579 46581
all 46582
spec 34 20207 5750
spec 46583 3489 46584
spec 46577 400 46585
+ 20207 46558
+ 548 20292
+ 18123 46588
= 46589 46575
refl 46587
law 46591
subst 46590 46558 46524 46559 46592
+ 46570 1
+ 18123 2704
= 46594 46595
+ 46578 5
+ 46597 1
= 46598 46579
all 46599
spec 23 20207 5750
spec 46600 400 46601
spec 46596 3489 46602
subst 46572 46587 46573 46593 46603
subst 46572 46573 46522 46586 46604
+ 46521 19223
+ 46570 20299
= 46607 46594
refl 46606
law 46609
subst 46608 19223 3489 20302 46610
+ 1 20299
= 46405 46612
= 46404 1
= 46404 2704
refl 46402
law 46616
subst 46615 11333 20207 20287 46617
subst 46614 46529 46521 46535 46618
refl 46403
law 46620
subst 46613 46402 46521 46619 46621
subst 46406 46606 46569 46611 46622
subst 46406 46569 46522 46605 46623
subst 46406 46522 46407 46568 46624
subst 46406 46407 46394 46520 46625
= 46400 46612
refl 46398
law 46628
subst 46627 41662 46402 5750 46629
subst 46401 46403 46394 46626 46630
+ 17859 548
+ 3489 46632
= 1 46400
+ 46632 3489
+ 26065 555
+ 46636 20292
= 46637 1
+ 3489 548
+ 17859 46639
+ 26065 46533
+ 20292 26067
= 46641 46642
* 400 908
+ 46644 8
+ 46644 1
+ 5 46646
= 46645 46647
all 46648
spec 34 17859 5750
spec 46649 3489 46650
spec 46643 548 46651
+ 548 3489
+ 17859 46653
+ 555 20292
+ 26065 46655
= 46656 26067
spec 19092 3489 19093
refl 46654
law 46659
subst 46657 46653 46639 46658 46660
+ 46636 1
+ 26065 6547
= 46662 46663
+ 46644 5
+ 46665 1
= 46666 46645
all 46667
spec 23 17859 5750
spec 46668 548 46669
spec 46664 3489 46670
subst 46638 46654 46640 46661 46671
subst 46638 46640 46633 46652 46672
+ 46632 19223
+ 46636 20299
= 46675 46662
refl 46674
law 46677
subst 46676 19223 3489 20302 46678
= 46399 1
+ 548 17859
spec 19092 17859 19093
= 46399 6547
spec 20285 133 20286
refl 41662
law 46685
subst 46683 17601 17859 46684 46686
subst 46680 46681 46632 46682 46687
subst 46627 41662 46632 46688 46629
subst 46401 46674 46635 46679 46689
subst 46401 46635 46633 46673 46690
subst 46634 46398 46633 46691 46629
+ 3489 17859
+ 548 46693
+ 20292 26065
+ 555 46695
= 46696 1
+ 3489 46681
+ 555 26065
+ 20292 46699
= 46700 46533
refl 46698
law 46702
subst 46701 46681 46632 46682 46703
+ 555 46533
+ 20292 6547
= 46705 46706
spec 25861 3489 25862
spec 46707 17859 46708
subst 46697 46698 46633 46704 46709
= 46385 6547
= 46384 1
* 555 1897
* 726 1849
= 46714 1
+ 19223 17601
+ 20299 17611
= 46717 1
+ 3489 17601
+ 20292 17611
= 46720 46533
refl 46719
law 46722
subst 46721 17601 17859 46684 46723
+ 1 17611
= 46717 46725
refl 46716
law 46727
subst 46726 19223 3489 20302 46728
subst 46718 46719 46693 46724 46729
* 726 25
+ 20299 20284
= 46731 46732
spec 46464 5 46465
spec 46733 133 46734
subst 46715 46716 46693 46730 46735
= 46384 20284
refl 46391
law 46738
subst 46737 156 1897 33930 46739
subst 46712 46713 46693 46736 46740
refl 46392
law 46742
subst 46711 46391 46693 46741 46743
subst 46397 46694 46633 46710 46744
subst 46397 46633 46398 46692 46745
subst 46397 46398 46394 46631 46746
mp 46395 46396 46747
intro 46748
mp 46389 46390 46749
intro 46750
mp 46383 5750 46751
intro 46752
gen 46753
mp 46169 5750 46754
intro 46755
dne 46756
mp 46374 5750 46757
intro 46758
gen 46759
mp 46172 5750 46760
intro 46761
dne 46762
mp 40939 5750 46763
intro 46764
gen 46765
mp 1124 5750 46766
intro 46767
dne 46768
mp 40932 5750 46769
intro 46770
gen 46771
mp 1127 5750 46772
intro 46773
dne 46774
intro 46775
intro 46776
gen 46777
gen 46778
gen 46779
gen 46780
mp 1150 46367 46781
intro 46782
+ 133 167
= 1153 46784
imp 46785 89
all 46786
imp 46787 89
= 1153 167
imp 46789 89
all 46790
imp 46791 89
= 1120 8016
imp 46793 89
all 46794
imp 46795 89
= 1120 148
imp 46797 89
all 46798
imp 46799 89
imp 46796 46800
imp 3134 46801
= 1978 18
imp 46803 89
all 46804
imp 46805 89
imp 46806 32809
imp 32694 46807
all 46808
spec 1104 133 5750
spec 46809 17 46810
spec 46802 169 46811
= 169 169
spec 46790 5 5750
refl 169
law 46815
mp 46813 46814 46816
intro 46817
mp 46792 46812 46818
= 274 1106
spec 46786 1 5750
= 1 46784
refl 1106
law 46823
subst 46822 1106 1107 5750 46824
+ 0 1151
= 1 46826
= 46826 1
+ 0 3632
spec 3 3632 5750
= 46826 2
refl 1107
law 46832
subst 46831 274 3632 28876 46833
subst 46828 46829 3632 46830 46834
subst 46827 1107 3632 46835 46833
subst 34168 3632 1107 46836 28876
subst 34168 1107 1106 46825 46837
mp 46820 46821 46838
intro 46839
mp 46788 46819 46840
mp 1178 5750 46841
intro 46842
gen 46843
mp 1110 5750 46844
intro 46845
dne 46846
mp 278 5750 46847
intro 46848
gen 46849
mp 1113 5750 46850
intro 46851
dne 46852
intro 46853
gen 46854
gen 46855
mp 1117 46783 46856
intro 46857
= 274 18168
imp 46859 89
all 46860
imp 46861 89
= 1153 18
imp 46863 89
all 46864
imp 46865 89
imp 46866 3252
imp 33409 46867
= 1120 18
imp 46869 89
all 46870
imp 46871 89
imp 46872 3134
imp 33413 46873
all 46874
spec 1099 17 5750
spec 46875 1 46876
spec 46868 5 46877
mp 856 46878 5750
spec 33949 1 33950
subst 3252 8 13 46880 5750
mp 46862 46879 46881
intro 46882
intro 46883
gen 46884
gen 46885
gen 46886
mp 1105 46858 46887
intro 46888
= 1153 1870
imp 46890 89
all 46891
= 1120 133
imp 46893 89
all 46894
imp 46895 89
= 14489 148
imp 46897 89
all 46898
imp 46899 89
spec 102 148 5750
subst 32694 0 17 31833 46901
intro 46902
spec 1005 17 5750
= 41202 28298
imp 46905 89
all 46906
imp 46907 89
= 8017 28237
imp 46909 89
all 46910
imp 46911 89
= 149 0
imp 46913 89
all 46914
imp 46915 89
imp 46912 46916
= 6152 18
imp 46918 89
all 46919
imp 46920 89
imp 46921 3035
all 46922
spec 187 17 5750
spec 46923 0 46924
spec 46917 133 46925
= 14489 28298
imp 46927 89
all 46928
imp 46929 89
= 41202 3730
imp 46931 89
all 46932
imp 46933 89
= 41215 4084
imp 46935 89
all 46936
imp 46937 89
= 5428 5
imp 46939 89
all 46940
imp 46941 89
imp 46942 41227
imp 46938 46943
spec 41241 1870 41242
spec 46944 3817 46945
= 1851 1870
= 27661 1
imp 46948 41227
spec 131 1851 5750
spec 46949 1870 46950
= 1 3730
spec 6143 17 6144
refl 1870
law 46954
subst 46952 1870 1851 46953 46955
mp 46947 46951 46956
mp 46934 46946 46957
= 149 28298
imp 46959 89
all 46960
imp 46961 89
= 5428 400
imp 46963 89
all 46964
imp 46965 89
imp 10003 46942
imp 46966 46967
+ 3162 1
= 46969 17
imp 46970 89
all 46971
imp 46972 89
= 46969 5
imp 46974 89
all 46975
imp 46976 89
imp 129 46977
imp 46973 46978
all 46979
spec 146 1870 5750
spec 46980 133 46981
spec 46968 3817 46982
mp 46900 46983 5750
= 133 3817
imp 7675 10003
spec 131 133 5750
spec 46986 3817 46987
= 1 28298
spec 3 133 5750
refl 3817
law 46991
subst 46989 3817 133 46990 46992
mp 46985 46988 46993
mp 46962 46984 46994
mp 46930 46958 46995
mp 46908 46926 46996
mp 43839 46904 46997
mp 1031 46903 46998
intro 46999
= 40366 148
imp 47001 89
all 47002
imp 47003 89
= 14489 1118
imp 47005 89
all 47006
imp 47007 89
= 5428 7218
imp 47009 89
all 47010
imp 47011 89
= 11321 5
imp 47013 89
all 47014
imp 47015 89
imp 47016 46942
imp 47012 47017
spec 46980 1153 46981
spec 47018 133 47019
= 1870 1153
= 3730 1
imp 47022 46942
spec 131 1870 5750
spec 47023 1153 47024
= 1 1118
subst 47026 1153 1870 5750 32538
mp 47021 47025 47027
mp 47008 47020 47028
= 9993 148
imp 47030 89
all 47031
imp 47032 89
= 40366 7203
imp 47034 89
all 47035
imp 47036 89
= 11321 6333
imp 47038 89
all 47039
imp 47040 89
+ 6333 1
= 47042 5
imp 47043 89
all 47044
imp 47045 89
imp 47046 47016
imp 47041 47047
= 17602 17
imp 47049 89
all 47050
imp 47051 89
= 17602 5
imp 47053 89
all 47054
imp 47055 89
imp 129 47056
imp 47052 47057
all 47058
spec 146 1153 5750
spec 47059 1151 47060
spec 47048 133 47061
= 11334 19223
imp 47063 89
all 47064
imp 47065 89
imp 129 47066
imp 25024 47067
all 47068
= 7571 133
imp 47070 89
all 47071
imp 47072 89
+ 20299 1
= 47074 169
imp 47075 89
all 47076
imp 47077 89
imp 129 47078
imp 47073 47079
all 47080
all 47081
spec 178 148 5750
spec 47082 148 47083
spec 47069 1 47084
spec 11327 5 47085
mp 11310 47086 37291
mp 225 47087 22320
mp 47037 47062 47088
= 1151 133
= 7203 1
imp 47091 47046
spec 131 1151 5750
spec 47092 133 47093
mp 47090 47094 5750
mp 47033 47089 47095
mp 47004 47029 47096
mp 46900 47000 47097
mp 46896 5750 47098
intro 47099
= 1978 148
imp 47101 89
all 47102
imp 47103 89
spec 47102 1 5750
= 41100 3730
= 27621 6142
= 1976 148
imp 47107 47108
= 27251 13
= 11333 5
imp 47110 47111
all 47112
spec 46 1120 5750
spec 47113 133 47114
spec 47109 148 47115
= 1977 1
+ 7203 1120
+ 6333 1976
= 47119 1
* 400 25
* 548 156
= 47122 1
= 47122 1978
refl 47121
law 47125
subst 47124 25 5 5750 47126
subst 47123 1118 3730 5750 47127
= 1 47122
* 548 134
+ 6333 1978
= 47130 47131
spec 20400 17 20401
spec 47132 1 47133
subst 47129 47121 47118 47134 47126
subst 47120 47121 3730 47128 47135
= 1977 27621
= 1 6333
refl 7203
law 47139
subst 47138 7203 148 5750 47140
refl 41100
law 47142
subst 47137 148 7203 47141 47143
subst 47117 47118 3730 47136 47144
mp 47106 47116 47145
mp 46893 47105 47146
intro 47147
mp 47104 5750 47148
intro 47149
gen 47150
mp 128 5750 47151
intro 47152
dne 47153
mp 46896 5750 47154
intro 47155
mp 221 47100 47156
intro 47157
dne 47158
mp 46896 5750 47159
intro 47160
gen 47161
mp 46892 5750 47162
intro 47163
dne 47164
mp 33409 5750 47165
intro 47166
gen 47167
mp 277 5750 47168
intro 47169
dne 47170
intro 47171
intro 47172
gen 47173
gen 47174
gen 47175
mp 1100 46889 47176
intro 47177
mp 1075 5750 5750
intro 47179
intro 47180
mp 1077 5750 47181
intro 47182
dne 47183
mp 1074 47184 36040
intro 47185
dne 47186
mp 304 5750 47187
mp 1077 5750 45979
intro 47189
dne 47190
mp 452 5750 47191
imp 533 452
imp 404 47193
all 47194
imp 47195 89
imp 2035 47196
imp 47197 89
imp 47198 89
imp 32443 47199
mp 47198 5750 5750
intro 47201
intro 47202
mp 47200 5750 47203
intro 47204
dne 47205
mp 47195 5750 5750
intro 47207
intro 47208
mp 47197 47206 47209
intro 47210
dne 47211
spec 47194 1 47212
mp 533 47213 5750
mp 452 47214 5750
intro 47215
intro 47216
gen 47217
mp 1081 47192 47218
intro 47219
mp 1084 47188 47220
intro 47221
intro 47222
gen 47223
gen 47224
gen 47225
mp 1091 47178 47226
intro 47227
imp 1045 89
all 47229
imp 47230 89
imp 45279 89
all 47232
imp 47233 89
spec 47232 1 5750
imp 1220 45279
imp 1257 45305
all 47237
imp 45397 45331
all 47239
all 47240
spec 1049 133 5750
spec 47241 17 47242
spec 47238 5 47243
spec 47236 1 47244
mp 1021 47245 5750
mp 1045 47235 47246
intro 47247
mp 47234 5750 47248
intro 47249
gen 47250
mp 1023 5750 47251
intro 47252
dne 47253
mp 47231 5750 47254
intro 47255
gen 47256
mp 1026 45778 47257
intro 47258
dne 47259
mp 1067 5750 47260
intro 47261
= 5 5
imp 212 47263
+ 59 17
= 47265 17
imp 47266 89
all 47267
imp 47268 89
imp 47269 89
imp 207 47270
imp 47271 89
imp 265 47272
imp 47273 89
imp 47264 47274
imp 47275 89
spec 1065 5 5750
intro 8857
mp 47264 5750 47278
mp 47273 47279 45838
intro 47280
mp 47276 47277 47281
intro 47282
mp 1067 5750 47283
intro 47284
mp 213 47262 47285
intro 47286
dne 47287
gen 47288
gen 47289
mp 1069 47228 47290
intro 47291
mp 1033 5750 45871
mp 459 5750 45865
spec 1036 5 5750
mp 1020 5750 45412
intro 47296
dne 47297
mp 1018 47295 47298
intro 47299
mp 1038 47294 47300
intro 47301
intro 47302
mp 1042 47293 47303
intro 47304
intro 47305
gen 47306
gen 47307
gen 47308
gen 47309
mp 1050 47292 47310
intro 47311
imp 45212 89
all 47313
imp 47314 89
imp 45224 89
all 47316
imp 47317 89
subst 986 5 214 5750 8857
+ 2651 5
= 47320 148
imp 47321 89
all 47322
imp 47323 89
imp 47324 89
imp 5770 47325
imp 47326 89
imp 47327 89
all 47328
spec 336 1 5750
spec 335 17 47330
+ 4671 1
= 47332 400
imp 47333 89
imp 24757 47334
imp 47335 89
imp 47336 89
all 47337
imp 47338 89
imp 47339 89
all 47340
imp 47341 89
= 7 599
imp 47343 89
all 47344
imp 47345 89
+ 604 1
= 47347 548
imp 47348 89
imp 47346 47349
imp 47350 89
imp 47351 89
all 47352
imp 47353 89
imp 47354 89
all 47355
imp 47356 89
spec 47355 1 5750
imp 622 47322
imp 47359 89
spec 47337 5 5750
mp 622 5750 5750
mp 47321 47362 5750
intro 47363
mp 47360 47361 47364
intro 47365
mp 47339 47358 47366
intro 47367
mp 47357 5750 47368
intro 47369
gen 47370
mp 47323 5750 47371
intro 47372
dne 47373
intro 47374
mp 47324 5750 5750
intro 47376
intro 47377
mp 47326 5750 47378
intro 47379
dne 47380
mp 47324 47375 47381
intro 47382
mp 5770 5750 5750
intro 47384
intro 47385
mp 47326 5750 47386
intro 47387
dne 47388
mp 5770 47383 47389
intro 47390
mp 47327 47391 5750
mp 47342 5750 47392
intro 47393
gen 47394
mp 47329 47331 47395
intro 47396
dne 47397
subst 47318 214 5 47319 47398
mp 47315 5750 47399
intro 47400
gen 47401
mp 217 38770 47402
intro 47403
dne 47404
intro 47405
gen 47406
gen 47407
mp 1030 47312 47408
intro 47409
mp 102 5750 44726
mp 92 5750 41832
intro 22330
gen 47413
mp 1009 47412 47414
intro 47415
mp 1012 47411 47416
intro 47417
gen 47418
mp 1016 47410 47419
intro 47420
spec 234 0 22358
mp 1004 47422 5750
mp 112 47423 5805
intro 47424
gen 47425
mp 1006 47421 47426
intro 47427
mp 985 43345 35812
mp 43344 47429 43347
intro 47430
mp 1664 43362 47431
intro 47432
mp 993 5750 47433
mp 994 47434 44473
intro 47435
intro 47436
intro 47437
gen 47438
gen 47439
mp 1001 47428 47440
intro 47441
spec 967 1 5750
mp 966 47443 5750
mp 763 37639 47444
intro 47445
intro 47446
gen 47447
mp 981 47442 47448
intro 47449
spec 961 1 5750
spec 960 51 47451
mp 966 47452 5750
mp 97 47453 44451
intro 47454
gen 47455
mp 968 47450 47456
intro 47457
imp 213 142
imp 856 47459
spec 951 5 5750
spec 47460 1 47461
mp 852 47462 5750
mp 213 47463 5750
mp 129 41053 47464
mp 1719 38870 5750
mp 225 47465 47466
mp 125 5750 47467
intro 47468
subst 125 0 5 38677 5750
intro 47470
= 48 17
imp 47472 89
all 47473
imp 47474 89
spec 957 5 5750
subst 452 1 0 5750 5750
mp 47475 47476 47477
mp 1051 47471 47478
subst 776 1 5 47479 9621
mp 125 5750 47480
intro 47481
mp 213 47469 47482
intro 47483
dne 47484
mp 125 5750 47485
intro 47486
subst 1259 0 1 23902 5750
intro 47488
mp 212 47489 42853
mp 125 5750 47490
intro 47491
mp 1719 47487 47492
intro 47493
dne 47494
intro 47495
intro 47496
gen 47497
gen 47498
mp 962 47458 47499
intro 47500
subst 20044 48 5 5750 20047
subst 1259 48 0 20045 47502
mp 1051 5750 47503
intro 47504
gen 47505
mp 955 5750 47506
intro 47507
dne 47508
intro 47509
gen 47510
mp 958 47501 47511
intro 47512
= 19583 17
imp 47514 89
all 47515
imp 47516 89
= 134 169
imp 47518 89
all 47519
imp 47520 89
= 149 167
imp 47522 89
all 47523
imp 47524 89
= 168 5
imp 47526 89
all 47527
imp 47528 89
imp 47529 671
imp 47525 47530
spec 10006 70 10007
spec 47531 5 47532
= 149 1151
imp 47534 89
all 47535
imp 47536 89
imp 265 47537
spec 295 17 5750
spec 47538 1 47539
mp 265 47540 23873
mp 47521 47533 47541
imp 46131 47529
spec 131 70 5750
spec 47543 5 47544
mp 849 47545 5750
mp 47517 47542 47546
intro 47547
= 169 274
subst 47549 1 0 5750 31802
subst 46131 12135 0 12139 47550
subst 1259 70 0 47551 46144
mp 1051 5750 47552
intro 47553
mp 213 47548 47554
mp 138 5750 47555
intro 47556
gen 47557
mp 851 5750 47558
intro 47559
dne 47560
intro 47561
intro 47562
gen 47563
gen 47564
mp 952 47513 47565
intro 47566
= 7 2267
imp 47568 89
all 47569
imp 47570 89
+ 2272 5
= 555 47572
imp 47573 89
all 47574
imp 47575 89
imp 47576 89
imp 47571 47577
imp 47578 89
imp 14536 852
imp 47579 47580
imp 11310 47581
imp 3041 856
imp 735 47583
imp 22178 47584
all 47585
= 7 30285
imp 47587 89
all 47588
imp 47589 89
+ 30290 5
= 726 47591
imp 47592 89
all 47593
imp 47594 89
imp 47595 89
imp 47590 47596
imp 47597 89
= 149 189
imp 47599 89
all 47600
imp 47601 89
imp 47602 856
imp 47598 47603
imp 719 47604
all 47605
imp 47586 47606
all 47607
imp 43839 852
imp 37786 47609
imp 16374 47610
all 47611
ind 47586
= 190 2222
imp 47614 89
all 47615
imp 47616 89
+ 2227 17
= 908 47618
imp 47619 89
all 47620
imp 47621 89
imp 47622 89
imp 47617 47623
imp 47624 89
imp 2235 125
imp 47625 47626
all 47627
spec 8810 0 8831
spec 47628 1 47629
spec 37816 5 47630
mp 37786 47631 5750
mp 43819 47632 5750
subst 776 1 5 47633 9621
subst 856 5 1 47634 44471
intro 47635
= 701 8837
imp 47637 89
all 47638
imp 47639 89
+ 8842 133
= 726 47641
imp 47642 89
all 47643
imp 47644 89
imp 47645 89
imp 47640 47646
imp 47647 89
subst 47648 17 0 5750 5750
mp 43819 47636 47649
intro 47650
spec 41882 0 41883
mp 43839 47652 5750
mp 22416 47653 18197
mp 1031 47651 47654
intro 47655
intro 47656
intro 47657
gen 47658
mp 47612 47613 47659
= 133 6
imp 47661 89
imp 35627 89
all 47663
spec 5855 5 5868
* 597 908
s 47666
= 7 47667
imp 47668 89
all 47669
imp 47670 89
* 1 47667
+ 47672 5
= 2357 47673
imp 47674 89
all 47675
imp 47676 89
imp 47677 89
imp 47671 47678
imp 47679 89
= 2704 148
imp 47681 89
all 47682
imp 47683 89
imp 47684 3134
imp 47680 47685
imp 15931 47686
spec 47687 1 5750
spec 38031 548 38032
mp 24812 47689 24818
mp 901 47690 5750
mp 37376 47688 47691
mp 35627 47692 5750
= 4494 6
imp 47694 89
all 47695
imp 47696 89
imp 47697 11411
spec 288 148 5750
spec 47698 17 47699
= 148 189
imp 47701 89
= 3031 319
imp 47703 89
all 47704
imp 47705 89
imp 40386 7589
imp 11411 47707
spec 231 148 5750
spec 47708 189 47709
mp 47706 47710 5750
mp 47702 47711 5750
mp 23972 47700 47712
mp 14557 47693 47713
mp 3252 33421 47714
imp 37956 852
imp 37993 852
all 47717
spec 864 17 5750
spec 47718 1 47719
spec 47716 5 47720
= 190 919
imp 47722 89
all 47723
imp 47724 89
+ 924 17
= 908 47726
imp 47727 89
all 47728
imp 47729 89
imp 47730 89
imp 47725 47731
imp 47732 89
= 190 47667
imp 47734 89
all 47735
imp 47736 89
+ 47672 17
= 2357 47738
imp 47739 89
all 47740
imp 47741 89
imp 47742 89
imp 47737 47743
imp 47744 89
* 2532 908
s 47746
= 7 47747
imp 47748 89
all 47749
imp 47750 89
* 1 47747
+ 47752 5
= 2357 47753
imp 47754 89
all 47755
imp 47756 89
imp 47757 89
imp 47751 47758
imp 47759 89
imp 47760 37956
imp 47745 47761
imp 32765 47762
= 2719 908
imp 47764 89
all 47765
imp 47766 89
* 599 2357
s 47768
= 190 47769
imp 47770 89
all 47771
imp 47772 89
* 1 47769
+ 47774 17
= 2285 47775
imp 47776 89
all 47777
imp 47778 89
imp 47779 89
imp 47773 47780
imp 47781 89
* 4041 2357
s 47783
= 7 47784
imp 47785 89
all 47786
imp 47787 89
* 1 47784
+ 47789 5
= 2285 47790
imp 47791 89
all 47792
imp 47793 89
imp 47794 89
imp 47788 47795
imp 47796 89
imp 47797 37993
imp 47782 47798
imp 47767 47799
all 47800
= 701 2357
imp 47802 89
all 47803
imp 47804 89
imp 2316 780
imp 2301 47806
imp 47805 47807
all 47808
all 47809
spec 47810 17 5750
spec 47801 1 47811
spec 47763 5 47812
mp 901 47813 5750
mp 35627 47814 5750
mp 47733 47815 5750
mp 43862 47721 47816
mp 304 47715 47817
mp 33409 5750 47818
intro 47819
gen 47820
mp 47664 47665 47821
intro 47822
dne 47823
mp 856 5750 47824
intro 47825
= 701 30285
imp 47827 89
all 47828
imp 47829 89
+ 30290 133
= 726 47831
imp 47832 89
all 47833
imp 47834 89
imp 47835 89
imp 47830 47836
imp 47837 89
imp 932 125
imp 47733 47839
= 190 47747
imp 47841 89
all 47842
imp 47843 89
+ 47752 17
= 2357 47845
imp 47846 89
all 47847
imp 47848 89
imp 47849 89
imp 47844 47850
imp 47851 89
imp 47760 125
imp 47852 47853
all 47854
= 7 38307
imp 47856 89
all 47857
imp 47858 89
+ 38312 5
= 2285 47860
imp 47861 89
all 47862
imp 47863 89
imp 47864 89
imp 47859 47865
imp 47866 89
imp 47867 125
imp 38320 47868
all 47869
all 47870
= 2292 498
imp 47872 89
all 47873
imp 47874 89
imp 47875 89
imp 496 47876
imp 47877 89
= 2292 653
imp 47879 89
all 47880
imp 47881 89
imp 47882 89
imp 652 47883
imp 47884 89
imp 47885 125
imp 47878 47886
all 47887
all 47888
all 47889
spec 666 555 5750
spec 47890 548 47891
spec 47871 6 47892
spec 47855 1 47893
spec 47840 17 47894
mp 47598 47895 5750
mp 47838 47896 5750
subst 776 1 17 47897 9621
spec 92 17 5750
subst 3252 17 1 47898 47899
intro 47900
subst 10945 133 6 5750 5750
mp 47838 47901 47902
mp 856 5750 47903
intro 47904
mp 47662 47826 47905
intro 47906
dne 47907
intro 47908
intro 47909
intro 47910
gen 47911
intro 47912
gen 47913
mp 47608 47660 47914
spec 47586 133 47915
spec 47582 17 47916
mp 11306 47917 11347
mp 893 47918 5750
mp 897 47919 5750
intro 47920
intro 47921
intro 47922
intro 47923
gen 47924
gen 47925
gen 47926
gen 47927
gen 47928
gen 47929
mp 948 47567 47930
intro 47931
mp 775 41880 5750
subst 776 1 5 47933 9621
subst 856 5 1 47934 44471
mp 852 5750 47935
intro 47936
mp 774 5750 5750
intro 47938
intro 47939
mp 779 5750 47940
intro 47941
dne 47942
mp 771 47943 5750
subst 776 1 772 47944 9621
= 772 772
= 70 1487
imp 47947 89
spec 47948 189 5750
refl 772
law 47950
mp 47946 47949 47951
intro 47952
subst 856 772 1 47945 47953
mp 852 5750 47954
intro 47955
mp 775 47937 47956
intro 47957
dne 47958
intro 47959
gen 47960
gen 47961
gen 47962
mp 865 47932 47963
intro 47964
= 18646 17
spec 46894 59 5750
= 25117 1
* 7203 5
= 47969 1
= 47969 64
refl 18645
law 47972
subst 47971 1151 133 5750 47973
subst 47970 274 17 5750 47974
= 1 47969
spec 18683 1 18689
subst 47976 18645 18646 47977 47973
subst 47968 18645 17 47975 47978
mp 47966 47967 47979
intro 47980
mp 46896 5750 47981
intro 47982
gen 47983
mp 277 5750 47984
intro 47985
dne 47986
mp 33409 5750 47987
intro 47988
gen 47989
mp 277 5750 47990
intro 47991
dne 47992
intro 47993
intro 47994
gen 47995
gen 47996
gen 47997
mp 861 47965 47998
intro 47999
imp 660 265
imp 8587 48001
imp 878 265
imp 897 48003
all 48004
imp 37682 265
imp 1302 48006
all 48007
imp 48005 48008
all 48009
imp 30189 265
imp 22416 48011
all 48012
ind 48005
imp 43799 125
imp 37762 48015
all 43821
imp 35525 125
imp 1544 48018
all 48019
all 48020
= 908 498
imp 48022 89
all 48023
imp 48024 89
imp 48025 89
imp 496 48026
imp 48027 89
= 908 653
imp 48029 89
all 48030
imp 48031 89
imp 48032 89
imp 652 48033
imp 48034 89
imp 48035 125
imp 48028 48036
all 48037
all 48038
all 48039
spec 666 148 5750
spec 48040 133 48041
spec 48021 0 48042
spec 48017 1 48043
spec 48016 51 48044
mp 30189 48045 5750
mp 1525 48046 5750
subst 776 1 51 48047 9621
subst 265 51 1 48048 31958
intro 48049
intro 48050
gen 48051
mp 48013 48014 48052
imp 37956 265
imp 261 48054
imp 37993 265
imp 261 48056
all 48057
spec 784 17 5750
spec 48058 1 48059
spec 48055 5 48060
imp 8765 265
imp 14546 48062
spec 48063 1 5750
mp 14536 48064 38035
mp 30269 48065 5750
mp 265 48061 48066
mp 43862 48067 38008
mp 261 5750 48068
intro 48069
gen 48070
mp 37879 37896 48071
intro 48072
dne 48073
intro 48074
intro 48075
gen 48076
intro 48077
gen 48078
mp 48010 48053 48079
spec 48005 5 48080
spec 48002 1 48081
mp 8577 48082 38366
mp 361 48083 5750
intro 48084
intro 48085
intro 48086
gen 48087
gen 48088
gen 48089
gen 48090
mp 848 48000 48091
intro 48092
subst 265 5 1 47934 5750
mp 265 5750 48094
intro 48095
spec 20116 189 20117
mp 261 48097 5750
mp 31992 48098 32001
subst 265 772 1 47945 48099
mp 265 5750 48100
intro 48101
mp 775 48096 48102
intro 48103
dne 48104
intro 48105
intro 48106
gen 48107
gen 48108
gen 48109
mp 785 48093 48110
intro 48111
imp 265 37656
all 48113
= 14559 5
imp 48115 89
all 48116
imp 48117 89
imp 48118 89
imp 48114 48119
imp 48120 89
imp 48121 89
imp 265 48122
imp 48123 89
imp 48124 89
all 48125
+ 3161 1
= 48127 5
imp 48128 89
all 48129
imp 48130 89
imp 48131 89
imp 307 48132
imp 48133 89
imp 48134 89
imp 265 48135
imp 48136 89
imp 48137 89
all 48138
imp 48139 89
spec 317 134 5750
spec 48140 5 48141
imp 2484 361
imp 2620 48143
all 48144
all 48145
imp 48146 89
imp 2679 48147
imp 48148 89
imp 48149 89
all 48150
imp 48151 89
imp 48152 89
all 48153
imp 48154 89
imp 735 686
imp 719 48156
all 48157
all 48158
imp 48159 89
all 48160
imp 265 38018
all 48162
imp 2484 686
imp 2620 48164
all 48165
all 48166
imp 48167 89
all 48168
imp 48169 89
imp 11411 48170
imp 48163 48171
imp 265 48172
imp 5852 686
imp 547 48174
all 48175
all 48176
imp 48177 89
all 48178
imp 48179 89
imp 6551 48180
imp 307 48181
imp 265 48182
all 48183
= 2285 557
imp 48185 89
all 48186
imp 48187 89
imp 48188 89
imp 554 48189
imp 48190 89
imp 48191 686
imp 547 48192
all 48193
all 48194
imp 48195 89
all 48196
imp 48197 89
imp 7575 48198
imp 307 48199
imp 265 48200
all 48201
all 48202
spec 699 148 5750
spec 48203 133 48204
spec 48184 17 48205
spec 48173 1 48206
mp 265 48207 5750
mp 48114 48208 5750
= 3031 14558
imp 48210 89
all 48211
imp 48212 89
= 2704 3161
imp 48214 89
all 48215
imp 48216 89
imp 48131 11411
imp 48217 48218
spec 16614 8016 16615
spec 48219 1 48220
= 8016 8016
spec 48211 5 5750
refl 8016
law 48224
mp 48222 48223 48225
intro 48226
mp 48213 48221 48227
mp 48118 48228 5750
mp 10003 48209 48229
imp 5852 361
imp 2788 48231
all 48232
all 48233
imp 48234 89
imp 23061 48235
imp 48236 89
imp 48237 89
all 48238
imp 48239 89
imp 48240 89
all 48241
imp 48242 89
= 598 35153
imp 48244 89
all 48245
imp 48246 89
* 1 35153
+ 48248 148
= 5 48249
imp 48250 89
all 48251
imp 48252 89
imp 48253 89
imp 48247 48254
imp 48255 89
= 148 871
imp 48257 89
all 48258
imp 48259 89
imp 48260 89
imp 869 48261
imp 48262 89
= 133 871
imp 48264 89
all 48265
imp 48266 89
imp 48267 89
imp 869 48268
imp 48269 89
imp 48263 48270
imp 2620 48271
all 48272
all 48273
imp 48274 89
imp 48256 48275
imp 48276 89
imp 48277 89
all 48278
imp 265 38101
all 48280
imp 265 38120
all 48282
s 20097
= 190 48284
imp 48285 89
all 48286
imp 48287 89
* 1 48284
+ 48289 17
= 5 48290
imp 48291 89
all 48292
imp 48293 89
imp 48294 89
imp 48288 48295
imp 48296 89
= 400 557
imp 48298 89
all 48299
imp 48300 89
imp 48301 89
imp 554 48302
imp 48303 89
imp 48304 571
imp 2788 48305
all 48306
all 48307
imp 48308 89
imp 48297 48309
imp 48310 89
imp 48311 89
all 48312
imp 48313 89
imp 300 48314
imp 48283 48315
imp 529 48316
imp 300 404
imp 265 48318
all 48319
= 5 5661
imp 48321 89
all 48322
imp 48323 89
imp 48324 89
imp 5659 48325
imp 48326 89
= 548 728
imp 48328 89
all 48329
imp 48330 89
imp 48331 89
imp 725 48332
imp 48333 89
= 133 728
imp 48335 89
all 48336
imp 48337 89
imp 48338 89
imp 725 48339
imp 48340 89
imp 48334 48341
imp 547 48342
all 48343
all 48344
imp 48345 89
imp 48327 48346
imp 48347 89
imp 48348 89
all 48349
imp 48350 89
imp 399 48351
imp 48320 48352
imp 395 48353
all 48354
spec 587 1 5750
spec 586 5 48356
spec 48355 133 48357
spec 48317 17 48358
mp 261 48359 5750
mp 48281 48360 5750
= 48127 17
imp 48362 89
all 48363
imp 48364 89
= 134 3161
imp 48366 89
all 48367
imp 48368 89
= 149 19832
imp 48370 89
all 48371
imp 48372 89
+ 19832 1
= 48374 5
imp 48375 89
all 48376
imp 48377 89
imp 48378 671
imp 48373 48379
spec 10006 14558 10007
spec 48380 5 48381
= 41167 14558
spec 48367 400 5750
spec 8007 400 8008
mp 48383 48384 48385
intro 48386
mp 48369 48382 48387
mp 48365 48388 5750
mp 138 48361 48389
imp 7723 361
imp 3735 48391
all 48392
all 48393
imp 48394 89
imp 12419 48395
imp 48396 89
imp 48397 89
all 48398
imp 48399 89
imp 48400 89
all 48401
imp 48402 89
spec 48401 1 5750
imp 2484 48270
imp 2620 48405
all 48406
all 48407
imp 48408 89
imp 48256 48409
imp 48410 89
spec 48238 17 5750
mp 48256 5750 5750
= 400 30262
imp 48414 89
all 48415
imp 48416 89
imp 48417 89
imp 30261 48418
imp 48419 89
= 148 30262
imp 48421 89
all 48422
imp 48423 89
imp 48424 89
imp 30261 48425
imp 48426 89
imp 48420 48427
imp 2284 48428
= 400 728
imp 48430 89
all 48431
imp 48432 89
imp 48433 89
imp 725 48434
imp 48435 89
imp 48334 48436
imp 3735 48437
all 48438
spec 48439 5 5750
spec 48429 1 48440
mp 2620 48441 5750
imp 8806 48420
imp 2284 48443
imp 7723 48334
imp 3735 48445
all 48446
spec 48447 5 5750
spec 48444 1 48448
mp 2620 48449 5750
mp 2484 48450 5750
mp 48263 48442 48451
intro 48452
intro 48453
gen 48454
gen 48455
mp 48408 48413 48456
intro 48457
mp 48411 48412 48458
intro 48459
mp 48240 48404 48460
intro 48461
intro 48462
mp 48274 5750 5750
intro 48464
intro 48465
mp 48276 5750 48466
intro 48467
dne 48468
mp 48274 48463 48469
intro 48470
intro 48413
intro 48472
mp 48276 5750 48473
intro 48474
dne 48475
mp 48256 48471 48476
intro 48477
mp 48277 48478 5750
mp 48403 5750 48479
intro 48480
gen 48481
mp 48279 48390 48482
intro 48483
dne 48484
mp 48243 5750 48485
intro 48486
gen 48487
mp 48161 48230 48488
intro 48489
dne 48490
intro 48491
mp 48118 5750 5750
intro 48493
intro 48494
mp 48120 5750 48495
intro 48496
dne 48497
mp 48118 48492 48498
intro 48499
mp 48114 5750 5750
intro 48501
intro 48502
mp 48120 5750 48503
intro 48504
dne 48505
mp 48114 48500 48506
intro 48507
mp 48121 5750 5750
intro 48509
intro 48510
mp 48123 5750 48511
intro 48512
dne 48513
mp 48121 48508 48514
intro 48515
mp 265 5750 5750
intro 48517
intro 48518
mp 48123 5750 48519
intro 48520
dne 48521
mp 265 48516 48522
intro 48523
mp 48124 48524 5750
mp 48155 5750 48525
intro 48526
gen 48527
mp 48126 48142 48528
intro 48529
dne 48530
gen 48531
gen 48532
gen 48533
gen 48534
mp 752 48112 48535
intro 48536
imp 735 48270
imp 1302 48538
all 48539
all 48540
imp 48541 89
all 48542
imp 48543 89
imp 300 48544
all 48545
spec 48545 5 5750
mp 8577 48547 38366
intro 48548
= 190 597
imp 48550 89
all 48551
imp 48552 89
imp 48553 48538
all 48554
all 48555
imp 48556 89
all 48557
imp 48558 89
imp 459 48559
imp 48545 48560
all 48561
imp 2434 687
all 48563
all 48564
imp 48565 89
all 48566
imp 48567 89
imp 22385 48568
ind 48545
= 0 354
imp 48571 89
all 48572
imp 48573 89
imp 48574 89
imp 343 48575
imp 48576 89
imp 878 48577
imp 2434 48578
all 48579
all 48580
spec 48566 0 5750
mp 48581 48582 30909
intro 48583
intro 48584
mp 48569 48570 48585
mp 300 5750 5750
imp 2484 571
imp 15805 48588
all 48589
all 48590
imp 48591 89
all 48592
imp 48593 89
imp 5852 48341
imp 2525 48595
all 48596
all 48597
imp 48598 89
all 48599
imp 48600 89
= 190 880
imp 48602 89
all 48603
imp 48604 89
+ 885 17
= 5 48606
imp 48607 89
all 48608
imp 48609 89
imp 48610 89
imp 48605 48611
imp 48612 89
imp 48436 48341
imp 719 48614
all 48615
all 48616
imp 48617 89
imp 48613 48618
imp 48619 89
imp 48620 89
all 48621
imp 9789 1364
imp 265 48623
all 48624
= 190 2267
imp 48626 89
all 48627
imp 48628 89
+ 2272 17
= 5 48630
imp 48631 89
all 48632
imp 48633 89
imp 48634 89
imp 48629 48635
imp 48636 89
= 548 2477
imp 48638 89
all 48639
imp 48640 89
imp 48641 89
imp 2475 48642
imp 48643 89
= 133 2477
imp 48645 89
all 48646
imp 48647 89
imp 48648 89
imp 2475 48649
imp 48650 89
imp 48644 48651
imp 2620 48652
all 48653
all 48654
imp 48655 89
imp 48637 48656
imp 48657 89
imp 48658 89
all 48659
imp 48660 89
imp 9789 48661
imp 48625 48662
imp 1950 48663
imp 300 31289
imp 265 48665
all 48666
= 5 1537
imp 48668 89
all 48669
imp 48670 89
imp 48671 89
imp 1535 48672
imp 48673 89
= 555 5845
imp 48675 89
all 48676
imp 48677 89
imp 48678 89
imp 5843 48679
imp 48680 89
= 133 5845
imp 48682 89
all 48683
imp 48684 89
imp 48685 89
imp 5843 48686
imp 48687 89
imp 48681 48688
imp 547 48689
all 48690
all 48691
imp 48692 89
imp 48674 48693
imp 48694 89
imp 48695 89
all 48696
imp 48697 89
imp 13642 48698
imp 48667 48699
imp 31277 48700
all 48701
= 726 557
imp 48703 89
all 48704
imp 48705 89
imp 48706 89
imp 554 48707
imp 48708 89
imp 48709 571
imp 547 48710
all 48711
all 48712
imp 48713 89
imp 543 48714
imp 48715 89
imp 48716 89
all 48717
imp 48718 89
imp 300 48719
imp 536 48720
imp 529 48721
all 48722
all 48723
spec 587 5 5750
spec 48724 133 48725
spec 48702 17 48726
spec 48664 1 48727
mp 395 48728 5750
imp 3289 1364
imp 265 48730
spec 48731 1 5750
mp 265 48732 5750
spec 44032 400 44033
mp 399 48734 5750
mp 14546 48735 5750
mp 13642 48733 48736
intro 48737
intro 48738
gen 48739
mp 407 48729 48740
= 6547 148
imp 48742 89
all 48743
imp 48744 89
imp 7575 129
imp 16572 48746
spec 145 548 8528
spec 48747 133 48748
imp 8765 17668
imp 2484 17686
all 48751
imp 35537 7179
all 48753
all 48754
spec 592 548 5750
spec 48755 400 48756
spec 48752 17 48757
spec 48750 1 48758
mp 30269 48759 5750
mp 3289 48749 48760
mp 48745 48761 5750
mp 399 48741 48762
imp 7723 48651
imp 4910 48764
all 48765
all 48766
imp 48767 89
all 48768
imp 48769 89
spec 48768 1 5750
imp 40093 89
= 548 35620
imp 48773 89
all 48774
imp 48775 89
imp 48776 89
imp 35619 48777
imp 48778 89
= 148 35620
imp 48780 89
all 48781
imp 48782 89
imp 48783 89
imp 35619 48784
imp 48785 89
imp 48779 48786
imp 901 48787
= 400 5845
imp 48789 89
all 48790
imp 48791 89
imp 48792 89
imp 5843 48793
imp 48794 89
imp 48681 48795
imp 2788 48796
all 48797
spec 48798 5 5750
spec 48788 1 48799
mp 719 48800 5750
imp 47867 48779
imp 901 48802
imp 30347 48681
imp 2788 48804
all 48805
spec 48806 5 5750
spec 48803 1 48807
mp 719 48808 5750
mp 5852 48809 5750
mp 48436 48801 48810
intro 48811
spec 30438 400 30439
spec 9806 400 9807
mp 2525 48814 5750
mp 22178 48813 48815
mp 48772 48816 5750
mp 719 48812 48817
mp 48341 5750 48818
intro 48819
= 190 10932
imp 48821 89
all 48822
imp 48823 89
+ 10937 17
= 148 48825
imp 48826 89
all 48827
imp 48828 89
imp 48829 89
imp 48824 48830
imp 48831 89
subst 986 5 400 5750 8857
= 7 36098
imp 48834 89
all 48835
imp 48836 89
+ 36103 5
= 2357 48838
imp 48839 89
all 48840
imp 48841 89
imp 48842 89
imp 48837 48843
imp 48844 89
= 148 36152
imp 48846 89
all 48847
imp 48848 89
imp 48849 89
imp 36150 48850
imp 48851 89
= 598 36098
imp 48853 89
all 48854
imp 48855 89
+ 36103 148
= 2357 48857
imp 48858 89
all 48859
imp 48860 89
imp 48861 89
imp 48856 48862
imp 48863 89
= 2719 36131
imp 48865 89
all 48866
imp 48867 89
+ 36136 400
= 2285 48869
imp 48870 89
all 48871
imp 48872 89
imp 48873 89
imp 48868 48874
imp 48875 89
= 7 36131
imp 48877 89
all 48878
imp 48879 89
+ 36136 5
= 2285 48881
imp 48882 89
all 48883
imp 48884 89
imp 48885 89
imp 48880 48886
imp 48887 89
imp 48888 7675
imp 48876 48889
* 2892 2285
s 48891
= 190 48892
imp 48893 89
all 48894
imp 48895 89
* 1 48892
+ 48897 17
= 2292 48898
imp 48899 89
all 48900
imp 48901 89
imp 48902 89
imp 48896 48903
imp 48904 89
= 7 48892
imp 48906 89
all 48907
imp 48908 89
+ 48897 5
= 2292 48910
imp 48911 89
all 48912
imp 48913 89
imp 48914 89
imp 48909 48915
imp 48916 89
imp 48917 125
imp 48905 48918
all 48919
* 319 2292
s 48921
= 190 48922
imp 48923 89
all 48924
imp 48925 89
* 1 48922
+ 48927 17
= 2720 48928
imp 48929 89
all 48930
imp 48931 89
imp 48932 89
imp 48926 48933
imp 48934 89
= 7 48922
imp 48936 89
all 48937
imp 48938 89
+ 48927 5
= 2720 48940
imp 48941 89
all 48942
imp 48943 89
imp 48944 89
imp 48939 48945
imp 48946 89
imp 48947 125
imp 48935 48948
all 48949
all 48950
= 2749 498
imp 48952 89
all 48953
imp 48954 89
imp 48955 89
imp 496 48956
imp 48957 89
= 2749 653
imp 48959 89
all 48960
imp 48961 89
imp 48962 89
imp 652 48963
imp 48964 89
imp 48965 125
imp 48958 48966
all 48967
all 48968
all 48969
spec 666 908 5750
spec 48970 726 48971
spec 48951 400 48972
spec 48920 133 48973
spec 48890 1 48974
mp 48864 48975 5750
mp 48845 48976 5750
subst 48852 133 1 48977 5750
intro 48978
* 6 2357
s 48980
= 190 48981
imp 48982 89
all 48983
imp 48984 89
* 1 48981
+ 48986 17
= 2285 48987
imp 48988 89
all 48989
imp 48990 89
imp 48991 89
imp 48985 48992
imp 48993 89
subst 7782 400 5 48833 8213
subst 48994 5 400 48995 5750
mp 48845 48979 48996
subst 48832 400 5 48833 48997
mp 48341 5750 48998
intro 48999
mp 48772 48820 49000
intro 49001
dne 49002
intro 49003
intro 49004
gen 49005
gen 49006
mp 48598 48771 49007
intro 49008
intro 49009
mp 48617 5750 5750
intro 49011
intro 49012
mp 48619 5750 49013
intro 49014
dne 49015
mp 48617 49010 49016
intro 49017
mp 48613 5750 5750
intro 49019
intro 49020
mp 48619 5750 49021
intro 49022
dne 49023
mp 48613 49018 49024
intro 49025
mp 48620 49026 5750
mp 48770 5750 49027
intro 49028
gen 49029
mp 48622 48763 49030
intro 49031
dne 49032
mp 48601 5750 49033
intro 49034
gen 49035
mp 37879 37896 49036
intro 49037
dne 49038
mp 48594 5750 49039
intro 49040
gen 49041
mp 48543 48587 49042
intro 49043
dne 49044
intro 49045
mp 459 37367 5750
mp 300 49046 49047
intro 49048
intro 49049
gen 49050
mp 48562 48586 49051
mp 48546 48549 49052
intro 49053
intro 49054
intro 49055
gen 49056
gen 49057
gen 49058
gen 49059
mp 700 48537 49060
intro 49061
+ 506 5
= 49063 400
imp 49064 89
all 49065
imp 49066 89
imp 49067 89
imp 652 49068
imp 49069 89
+ 506 17
= 49071 400
imp 49072 89
all 49073
imp 49074 89
imp 49075 89
imp 496 49076
imp 49077 89
* 880 1
+ 49079 133
= 49080 548
imp 49081 89
all 49082
imp 49083 89
imp 49084 89
imp 884 49085
imp 49086 89
+ 49079 5
= 49088 548
imp 49089 89
all 49090
imp 49091 89
imp 49092 89
imp 43744 49093
imp 49094 89
imp 49095 1259
imp 49087 49096
* 2267 1
+ 49098 17
= 49099 555
imp 49100 89
all 49101
imp 49102 89
imp 49103 89
imp 48629 49104
imp 49105 89
+ 49098 5
= 49107 555
imp 49108 89
all 49109
imp 49110 89
imp 49111 89
imp 47571 49112
imp 49113 89
imp 49114 125
imp 49106 49115
all 49116
= 623 726
imp 49118 89
all 49119
imp 49120 89
imp 49121 89
imp 622 49122
imp 49123 89
= 325 726
imp 49125 89
all 49126
imp 49127 89
imp 49128 89
imp 323 49129
imp 49130 89
imp 49131 125
imp 49124 49132
all 49133
all 49134
spec 642 148 5750
spec 49135 338 49136
spec 49117 5 49137
spec 49097 1 49138
imp 43752 49095
* 550 1
+ 49141 5
= 49142 555
imp 49143 89
all 49144
imp 49145 89
imp 49146 89
imp 554 49147
imp 49148 89
imp 564 49149
all 49150
= 726 354
imp 49152 89
all 49153
imp 49154 89
imp 49155 89
imp 343 49156
imp 49157 89
= 345 726
imp 49159 89
all 49160
imp 49161 89
imp 49162 89
imp 343 49163
imp 49164 89
imp 49158 49165
all 49166
all 49167
spec 647 148 5750
spec 49168 133 49169
spec 49151 17 49170
spec 49140 5 49171
mp 505 49172 5750
mp 49078 49139 49173
spec 49140 1 49171
mp 660 49175 5750
mp 49070 49174 49176
intro 49177
intro 49178
gen 49179
gen 49180
gen 49181
gen 49182
gen 49183
mp 667 49062 49184
intro 49185
mp 343 5750 5750
intro 49187
intro 49188
mp 360 5750 49189
intro 49190
dne 49191
mp 343 5750 49192
mp 358 5750 5750
intro 49194
intro 49195
mp 360 5750 49196
intro 49197
dne 49198
spec 49073 1 5750
* 464 5
+ 49201 17
= 49202 1
subst 3020 148 354 5750 6507
= 49202 42
= 506 497
spec 66 339 5750
spec 49206 1 49207
refl 345
law 49209
subst 49205 344 353 49208 49210
subst 49203 354 148 49204 49211
mp 346 49200 49212
intro 49213
mp 49075 5750 49214
intro 49215
gen 49216
mp 357 49199 49217
intro 49218
dne 49219
mp 349 49193 49220
intro 49221
intro 49222
gen 49223
gen 49224
gen 49225
gen 49226
mp 648 49186 49227
intro 49228
imp 609 89
all 49230
+ 604 17
= 605 49232
= 6142 8006
imp 49234 25096
spec 34449 17 34450
spec 49235 604 49236
+ 25940 148
= 49238 1
+ 25391 133
+ 25940 133
= 49240 49241
= 701 599
imp 49243 89
all 49244
imp 49245 89
+ 2624 133
= 49247 548
+ 25391 148
= 49249 548
imp 49250 225
imp 49248 49251
imp 24123 49252
+ 2792 148
= 49254 555
+ 26257 400
= 49256 555
imp 49257 225
imp 49255 49258
imp 24212 49259
all 49260
= 4494 2892
imp 49262 89
all 49263
imp 49264 89
+ 3739 400
= 49266 726
+ 26128 17
= 49268 726
imp 49269 225
imp 49267 49270
imp 49265 49271
all 49272
all 49273
+ 2893 133
= 49275 908
* 2892 1
+ 49277 17
= 49278 908
imp 49279 225
imp 49276 49280
imp 13867 49281
all 49282
all 49283
all 49284
all 45619
spec 617 400 5750
spec 49286 148 49287
spec 49285 17 49288
spec 49274 133 49289
spec 49261 1 49290
spec 49253 5 49291
mp 49246 49292 5750
mp 609 49293 5750
mp 606 49294 5750
mp 129 41053 49295
= 49238 548
= 49240 548
imp 49298 300
imp 49297 49299
imp 15359 49300
+ 2792 400
= 49302 555
+ 26257 148
= 49304 555
imp 49305 225
imp 49303 49306
imp 15417 49307
all 49308
+ 3739 548
= 49310 726
imp 49311 49270
imp 24405 49312
all 49313
all 49314
spec 49285 133 49288
spec 49315 17 49316
spec 49309 5 49317
spec 49301 1 49318
mp 603 49319 5750
mp 606 49320 5750
mp 609 49321 5750
mp 225 49296 49322
subst 986 5 1 49323 8857
subst 776 1 5 49324 9621
refl 49232
law 49326
subst 49242 5 1 49325 49327
= 1 49247
refl 608
law 49330
subst 49329 608 400 5750 49331
subst 18327 608 49232 49328 49332
subst 49239 400 49232 49333 5750
mp 49233 49237 49334
mp 24375 5750 49335
intro 49336
gen 49337
mp 49231 5750 49338
intro 49339
dne 49340
mp 37 5750 49341
intro 49342
gen 49343
mp 626 5750 49344
intro 49345
dne 49346
intro 49347
mp 634 5750 5750
intro 49349
intro 49350
mp 636 5750 49351
intro 49352
dne 49353
mp 634 49348 49354
intro 49355
mp 323 5750 5750
intro 49357
intro 49358
mp 636 5750 49359
intro 49360
dne 49361
mp 323 49356 49362
intro 49363
mp 637 49364 5750
intro 49365
mp 627 5750 5750
intro 49367
intro 49368
mp 629 5750 49369
intro 49370
dne 49371
mp 627 49366 49372
intro 49373
intro 47362
intro 49375
mp 629 5750 49376
intro 49377
dne 49378
mp 622 49374 49379
intro 49380
mp 630 49381 5750
intro 49382
intro 49383
gen 49384
gen 49385
gen 49386
gen 49387
mp 643 49229 49388
intro 49389
s 49238
+ 49391 1
= 49392 49238
imp 49393 89
all 49394
imp 49395 89
spec 202 605 5750
+ 49247 1
= 49398 49238
imp 49399 89
all 49400
imp 49401 89
= 49392 49247
imp 49403 89
all 49404
imp 49405 89
+ 25942 400
s 49407
+ 49408 1
+ 18328 148
= 49409 49410
imp 49411 89
all 49412
imp 49413 89
+ 49410 1
= 49415 5
imp 49416 89
all 49417
imp 49418 89
= 49409 5
imp 49420 89
all 49421
imp 49422 89
imp 49419 49423
imp 49414 49424
* 2697 148
+ 49426 548
s 49427
+ 49428 1
= 49429 17
imp 49430 89
all 49431
imp 49432 89
= 49429 5
imp 49434 89
all 49435
imp 49436 89
imp 129 49437
imp 49433 49438
all 49439
s 605
spec 146 49441 5750
spec 49440 608 49442
spec 49425 605 49443
+ 25940 599
+ 49445 1
= 49446 49247
imp 49447 89
all 49448
imp 49449 89
= 49392 49445
imp 49451 89
all 49452
imp 49453 89
+ 25942 2521
= 49409 49455
imp 49456 89
all 49457
imp 49458 89
+ 49455 1
= 49460 5
imp 49461 89
all 49462
imp 49463 89
imp 49464 49423
imp 49459 49465
+ 604 597
spec 49440 49467 49442
spec 49466 608 49468
+ 25940 597
+ 49470 1
= 49471 49445
imp 49472 89
all 49473
imp 49474 89
= 49392 49470
imp 49476 89
all 49477
imp 49478 89
+ 25942 599
= 49409 49480
imp 49481 89
all 49482
imp 49483 89
+ 49480 1
= 49485 5
imp 49486 89
all 49487
imp 49488 89
imp 49489 49423
imp 49484 49490
+ 604 319
spec 49440 49492 49442
spec 49491 49467 49493
= 49441 49492
= 49391 1
imp 49496 49423
spec 131 49441 5750
spec 49497 49492 49498
= 1 49470
addS 604 133
law 49501
refl 49492
law 49503
subst 49500 49492 49441 49502 49504
mp 49495 49499 49505
mp 49479 49494 49506
= 42284 25940
imp 49508 89
all 49509
imp 49510 89
+ 25942 1
= 49512 25942
imp 49513 89
all 49514
imp 49515 89
+ 25942 5
= 49485 49517
imp 49518 89
all 49519
imp 49520 89
imp 7579 49521
imp 49516 49522
+ 49426 1
= 49524 49426
imp 49525 89
all 49526
imp 49527 89
+ 49426 17
+ 49529 1
+ 49426 5
= 49530 49531
imp 49532 89
all 49533
imp 49534 89
imp 129 49535
imp 49528 49536
all 49537
+ 30591 1
= 49539 133
imp 49540 89
all 49541
imp 49542 89
+ 30591 17
+ 49544 1
= 49545 156
imp 49546 89
all 49547
imp 49548 89
imp 129 49549
imp 49543 49550
all 49551
all 49552
spec 165 604 5750
spec 49553 604 49554
spec 49538 319 49555
spec 49523 597 49556
spec 107 604 5750
mp 49511 49557 49558
mp 603 49559 5750
mp 49475 49507 49560
mp 49454 49469 49561
+ 2624 1
= 49563 49247
imp 49564 89
all 49565
imp 49566 89
= 49446 2624
imp 49568 89
all 49569
imp 49570 89
= 49460 18328
imp 49572 89
all 49573
imp 49574 89
= 42292 5
imp 49576 89
all 49577
imp 49578 89
imp 49579 49464
imp 49575 49580
+ 49426 2697
+ 49582 1
= 49583 17
imp 49584 89
all 49585
imp 49586 89
= 49583 5
imp 49588 89
all 49589
imp 49590 89
imp 129 49591
imp 49587 49592
all 49593
spec 146 49467 5750
spec 49594 607 49595
spec 49581 608 49596
* 599 189
+ 49598 1
= 49599 2624
imp 49600 89
all 49601
imp 49602 89
= 49446 49598
imp 49604 89
all 49605
imp 49606 89
* 2521 319
= 49460 49608
imp 49609 89
all 49610
imp 49611 89
+ 49608 1
= 49613 5
imp 49614 89
all 49615
imp 49616 89
imp 49617 49464
imp 49612 49618
* 597 6
spec 49594 49620 49595
spec 49619 607 49621
= 49467 49620
= 49445 1
imp 49624 49464
spec 131 49467 5750
spec 49625 49620 49626
= 1 49598
mulS 597 5
law 49629
refl 49620
law 49631
subst 49628 49620 49467 49630 49632
mp 49623 49627 49633
mp 49607 49622 49634
= 49613 2792
imp 49636 89
all 49637
imp 49638 89
imp 5797 49639
imp 7473 49640
= 2698 2697
imp 49642 89
all 49643
imp 49644 89
= 43313 3739
imp 49646 89
all 49647
imp 49648 89
imp 129 49649
imp 49645 49650
all 49651
* 2892 17
+ 49653 1
= 49654 169
imp 49655 89
all 49656
imp 49657 89
imp 129 49658
imp 15670 49659
all 49660
all 49661
spec 178 597 5750
spec 49662 597 49663
spec 49652 6 49664
spec 49641 1 49665
mp 7462 49666 29724
mp 207 49667 5750
mp 49603 49635 49668
mp 49571 49597 49669
= 608 608
spec 49565 17 5750
mp 49671 49672 49331
intro 49673
mp 49567 49670 49674
mp 49450 49562 49675
mp 49406 49444 49676
= 608 605
= 49247 1
imp 49679 49419
spec 131 608 5750
spec 49680 605 49681
= 1 49238
refl 605
law 49684
subst 49683 605 400 5750 49685
subst 49679 400 605 49686 5750
mp 49678 49682 49687
mp 49402 49677 49688
mp 49396 49397 49689
intro 49690
mp 207 49691 39434
intro 49692
dne 49693
intro 49694
intro 49695
intro 49696
gen 49697
gen 49698
gen 49699
gen 49700
gen 49701
gen 49702
mp 618 49390 49703
intro 49704
mp 225 42799 22320
subst 776 1 5 5750 9621
mp 125 16415 49707
mp 129 5750 49708
intro 49709
mp 1706 49706 49710
intro 49711
gen 49712
gen 49713
mp 596 49705 49714
intro 49715
+ 5 353
= 49717 148
spec 23005 353 5750
* 5 464
+ 17 49720
= 49721 1
spec 33949 353 33950
subst 49722 354 148 49204 49723
mp 49718 49719 49724
intro 49725
mp 23007 5750 49726
intro 49727
gen 49728
mp 357 49199 49729
intro 49730
dne 49731
intro 49732
gen 49733
gen 49734
gen 49735
gen 49736
mp 593 49716 49737
intro 49738
s 45643
* 49740 1
* 880 17
s 49742
= 49741 49743
imp 49744 89
all 49745
imp 49746 89
imp 1215 49747
all 49748
imp 49749 89
all 49750
imp 225 404
imp 265 49752
all 49753
* 6 548
s 49755
* 49756 1
* 806 17
s 49758
= 49757 49759
imp 49760 89
all 49761
imp 49762 89
imp 459 49763
all 49764
imp 49765 89
all 49766
imp 49767 89
imp 49754 49768
imp 395 49769
spec 478 17 5750
spec 49770 5 49771
mp 529 49772 5750
mp 536 49773 5750
= 5 886
imp 49775 89
all 49776
imp 49777 89
imp 49778 89
imp 884 49779
imp 49780 89
imp 735 48341
imp 719 49782
all 49783
all 49784
imp 49785 89
imp 49781 49786
imp 49787 89
imp 49788 89
all 49789
imp 49790 89
s 49201
* 463 400
+ 49793 17
* 49792 49794
+ 400 49795
= 49796 498
imp 49797 89
all 49798
imp 49799 89
imp 49800 89
imp 496 49801
imp 49802 89
* 2267 133
s 49804
* 2266 555
+ 49806 148
* 49805 49807
+ 555 49808
= 49809 557
imp 49810 89
all 49811
imp 49812 89
imp 49813 89
imp 554 49814
imp 49815 89
imp 564 49816
imp 547 49817
all 49818
all 49819
imp 49820 89
imp 49803 49821
imp 49822 89
s 344
* 338 148
+ 49825 5
* 49824 49826
+ 148 49827
spec 49789 49828 5750
= 25 463
imp 49830 89
all 49831
imp 49832 89
spec 42382 338 42383
= 149 463
imp 49835 89
all 49836
imp 49837 89
imp 10003 142
imp 14536 49839
spec 13214 133 13215
spec 49840 338 49841
mp 897 49842 5750
= 22608 463
imp 49844 89
all 49845
imp 49846 89
= 3031 10898
imp 49848 89
all 49849
imp 49850 89
imp 22653 10003
imp 49851 49852
spec 34774 786 34775
spec 49853 338 49854
= 133 786
spec 46986 786 46987
= 1 1511
refl 786
law 49859
subst 49858 786 133 6173 49860
mp 49856 49857 49861
mp 22607 49855 49862
= 22645 604
imp 49864 89
all 49865
imp 49866 89
imp 10003 49867
imp 7293 49868
= 252 599
imp 49870 89
all 49871
imp 49872 89
= 22666 2624
imp 49874 89
all 49875
imp 49876 89
imp 129 49877
imp 49873 49878
all 49879
spec 22674 189 22675
spec 49880 133 49881
spec 49869 133 49882
mp 31992 49883 32001
mp 11306 49884 11347
mp 49847 49863 49885
mp 49838 49843 49886
mp 49833 49834 49887
mp 496 5750 49888
* 1 49826
+ 49890 148
* 49891 339
+ 49892 5
= 49828 49893
spec 49798 49891 5750
s 506
* 49896 49794
+ 400 49897
* 1 49794
+ 49899 400
* 49900 464
+ 49901 17
= 49898 49902
s 49079
* 879 548
+ 49905 5
* 49904 49906
+ 548 49907
* 1 49906
+ 49909 548
* 49910 880
+ 49911 5
= 49908 49912
all 49913
s 49098
* 2266 17
+ 49916 5
* 49915 49917
+ 17 49918
* 1 49917
+ 49920 17
* 49921 2267
+ 49922 5
= 49919 49923
all 49924
all 49925
spec 491 338 5750
spec 49926 148 49927
spec 49914 5 49928
spec 49903 1 49929
mp 49894 49895 49930
intro 49931
mp 49800 49889 49932
intro 49933
mp 49803 5750 49934
= 49141 49808
imp 49936 89
all 49937
imp 49938 89
* 1531 1
= 49940 5
imp 49941 89
all 49942
imp 49943 89
= 17298 1537
imp 49945 89
all 49946
imp 49947 89
imp 49948 89
imp 1535 49949
imp 49950 89
imp 49944 49951
imp 1544 49952
+ 49905 133
* 49743 49954
* 35546 1
= 49956 5
imp 49957 89
all 49958
imp 49959 89
+ 908 5
= 49961 43937
imp 49962 89
all 49963
imp 49964 89
imp 49965 89
imp 43936 49966
imp 49967 89
imp 49960 49968
imp 43944 49969
all 49970
* 2352 1
= 49972 5
imp 49973 89
all 49974
imp 49975 89
+ 2357 5
= 49977 2359
imp 49978 89
all 49979
imp 49980 89
imp 49981 89
imp 2356 49982
imp 49983 89
imp 49976 49984
imp 2366 49985
all 49986
all 49987
+ 2285 5
= 49989 498
imp 49990 89
all 49991
imp 49992 89
imp 49993 89
imp 496 49994
imp 49995 89
imp 510 49996
imp 8817 49997
all 49998
all 49999
all 50000
spec 524 548 5750
spec 50001 400 50002
spec 49988 5 50003
spec 49971 1 50004
spec 49953 49955 50005
mp 564 50006 5750
= 49141 49805
imp 50008 89
all 50009
imp 50010 89
* 36113 148
s 50012
= 49940 50013
imp 50014 89
all 50015
imp 50016 89
* 50013 5
= 49940 50018
imp 50019 89
all 50020
imp 50021 89
imp 50017 50022
= 49956 17
imp 50024 89
all 50025
imp 50026 89
= 49956 69
imp 50028 89
all 50029
imp 50030 89
imp 50027 50031
all 50032
spec 285 49740 5750
spec 50033 49743 50034
spec 50023 49954 50035
* 8837 1
= 50037 50013
imp 50038 89
all 50039
imp 50040 89
imp 7781 50041
spec 50042 5 5750
mp 547 50043 5750
mp 50011 50036 50044
mp 49939 50007 50045
intro 50046
intro 50047
gen 50048
gen 50049
mp 49820 49935 50050
intro 50051
mp 49823 49829 50052
intro 50053
mp 49791 5750 50054
intro 50055
gen 50056
mp 49751 49774 50057
intro 50058
dne 50059
intro 50060
intro 50061
intro 50062
gen 50063
gen 50064
gen 50065
gen 50066
mp 588 49739 50067
intro 50068
mp 496 5750 5750
intro 50070
intro 50071
mp 504 5750 50072
intro 50073
dne 50074
mp 496 5750 50075
mp 502 5750 5750
intro 50077
intro 50078
mp 504 5750 50079
intro 50080
dne 50081
= 41262 886
imp 50083 89
all 50084
imp 50085 89
= 49079 17
imp 50087 89
all 50088
+ 2272 148
= 3042 50090
imp 50091 89
all 50092
imp 50093 89
* 8 880
+ 50095 133
= 41262 50096
spec 50092 8 5750
* 18 2267
+ 50099 148
= 8006 50100
* 5 880
+ 50102 133
subst 6114 548 50103 5750 6116
* 17 2267
+ 50105 148
+ 50106 1
= 50107 50100
* 2267 5
= 1 50109
refl 49079
law 50111
subst 50110 49079 17 5750 50112
subst 1032 17 49079 50113 8852
+ 50106 50109
= 50115 1
+ 3458 133
+ 26494 50117
+ 5 50118
+ 10915 50119
+ 36983 50120
+ 1 50121
= 1 50100
= 50100 1
+ 26494 3458
+ 5 50125
+ 10915 50126
+ 36983 50127
+ 1 50128
+ 50129 133
+ 26513 17771
+ 17 50131
+ 3558 50132
+ 27656 50133
+ 5 50134
+ 50135 148
= 50136 1
+ 50128 133
+ 1 50138
+ 50134 148
+ 5 50140
= 50141 8
= 50140 1
+ 50127 133
+ 36983 50144
+ 50133 148
+ 27656 50146
= 50147 36997
= 50146 1
+ 50126 133
+ 10915 50150
+ 50132 148
+ 3558 50152
= 50153 36999
= 50152 1
+ 50125 133
+ 5 50156
+ 50131 148
+ 17 50158
= 50159 25
+ 50131 1
+ 26513 41590
= 50161 50162
+ 26642 5
+ 50164 1
+ 26642 8
= 50165 50166
all 50167
spec 23 26494 5750
spec 50168 3458 50169
spec 50163 133 50170
refl 50157
law 50172
subst 50160 50156 50118 50171 50173
+ 50132 1
+ 17 50161
= 50175 50176
spec 19889 50125 19890
spec 50177 133 50178
subst 50155 50157 50119 50174 50179
refl 50151
law 50181
subst 50154 50150 50119 50180 50182
+ 50133 1
+ 3558 50175
= 50184 50185
+ 20207 5
+ 50187 1
= 50188 37002
all 50189
spec 23 10915 5750
spec 50190 50126 50191
spec 50186 133 50192
subst 50149 50151 50120 50183 50193
refl 50145
law 50195
subst 50148 50144 50120 50194 50196
+ 50134 1
+ 27656 50184
= 50198 50199
+ 27663 5
+ 50201 1
+ 27663 8
= 50202 50203
all 50204
spec 23 36983 5750
spec 50205 50127 50206
spec 50200 133 50207
subst 50143 50145 50121 50197 50208
refl 50139
law 50210
subst 50142 50138 50121 50209 50211
+ 50135 1
+ 5 50198
= 50213 50214
spec 22 50128 19740
spec 50215 133 50216
subst 50137 50139 50122 50212 50217
= 50100 6142
= 50099 1
+ 26493 400
+ 51 50221
* 13 50222
+ 26486 548
+ 51 50224
* 18168 50225
= 50226 1
+ 36983 10915
+ 1 50228
+ 50229 50126
+ 27656 3558
+ 5 50231
+ 50232 50132
= 50233 1
+ 50228 50126
+ 1 50235
+ 50231 50132
+ 5 50237
= 50238 8
+ 50231 1
= 50240 37000
spec 50205 10915 50206
spec 50241 50126 50242
refl 50236
law 50244
subst 50239 50235 50128 50243 50245
+ 50232 1
+ 5 50240
= 50247 50248
spec 22 50228 19740
spec 50249 50126 50250
subst 50234 50236 50129 50246 50251
* 1 50222
* 5 50222
+ 50253 50254
* 5 50225
* 17 50225
+ 50256 50257
= 50258 1
+ 50229 50254
+ 50232 50257
= 50261 50247
= 50257 1
* 5 50221
+ 4973 50264
* 17 50224
+ 8516 50266
= 50267 1
+ 5 50264
+ 17 50266
= 50270 25
+ 26486 1
* 17 50272
+ 26513 70
= 50273 50274
spec 19918 26493 19919
spec 50275 400 50276
refl 50269
law 50278
subst 50271 50264 50125 50277 50279
+ 1 50266
= 50267 50281
refl 50265
law 50283
subst 50282 4973 5 19911 50284
subst 50268 50269 50126 50280 50285
spec 19917 50221 19920
subst 50263 50265 50126 50286 50287
refl 50260
law 50289
subst 50262 50254 50126 50288 50290
+ 1 50257
= 50258 50292
= 50256 1
* 1 50221
+ 52 50295
* 5 50224
+ 4973 50297
= 50298 1
+ 1 50295
+ 5 50297
= 50301 8
* 5 50272
+ 27656 59
= 50303 50304
spec 73 26493 19196
spec 50305 400 50306
refl 50300
law 50308
subst 50302 50295 50228 50307 50309
+ 1 50297
= 50298 50311
refl 50296
law 50313
subst 50312 52 1 8535 50314
subst 50299 50300 50229 50310 50315
spec 19195 50221 19197
subst 50294 50296 50229 50316 50317
refl 50255
law 50319
subst 50293 50253 50229 50318 50320
subst 50259 50260 50230 50291 50321
* 18168 1
+ 59 70
= 50323 50324
spec 79 5 19700
spec 50325 50222 50326
subst 50227 50255 50230 50322 50327
subst 50227 50230 50129 50252 50328
* 13 880
* 18168 2267
= 50331 50323
= 2267 1
+ 50221 51
+ 50224 51
= 50335 1
+ 26493 10829
+ 26486 252
+ 51 50272
= 50338 50339
+ 26515 8
+ 26515 1
+ 5 50342
= 50341 50343
all 50344
spec 34 26493 5750
spec 50345 51 50346
spec 50340 400 50347
+ 26493 10841
+ 26486 4792
= 50350 50272
refl 50349
law 50352
subst 50351 10841 10829 17576 50353
+ 50224 1
+ 26486 2704
= 50355 50356
+ 26515 5
+ 50358 1
= 50359 50341
all 50360
spec 23 26493 5750
spec 50361 400 50362
spec 50357 51 50363
subst 50336 50349 50337 50354 50364
subst 50336 50337 50222 50348 50365
s 50221
= 1 50335
+ 50221 0
s 50369
+ 50224 0
s 50371
= 50372 214
add0 50221
law 50374
refl 50370
law 50376
subst 50373 50369 50221 50375 50377
addS 50221 0
law 50379
subst 50336 50370 50367 50378 50380
refl 50334
law 50382
subst 50368 50334 50367 50381 50383
= 2267 214
= 2266 1
* 6223 400
* 10829 548
= 50388 1
+ 400 26493
spec 17574 26493 17575
+ 10898 26493
+ 2236 26486
+ 1 26486
= 50393 50394
spec 56 400 5750
refl 50392
law 50397
subst 50395 10898 400 50396 50398
= 27612 27614
spec 6190 148 6191
spec 50400 400 50401
subst 50389 50392 50390 50399 50402
subst 50389 50390 50221 50391 50403
= 2266 19125
refl 879
law 50406
subst 50405 597 6223 10858 50407
subst 50386 50387 50221 50404 50408
refl 880
law 50410
subst 50385 879 50221 50409 50411
subst 50333 50367 50334 50384 50412
subst 50333 50334 50222 50366 50413
refl 50330
law 50415
subst 50332 880 50222 50414 50416
= 50099 2272
refl 50095
law 50419
subst 50418 8 13 46880 50420
subst 50220 50330 50223 50417 50421
subst 50220 50223 50129 50329 50422
refl 50096
law 50424
subst 50219 50095 50129 50423 50425
subst 50124 50130 50122 50218 50426
subst 50123 50096 50122 50427 50425
+ 50119 50229
+ 17771 148
+ 26513 50430
+ 17 50431
+ 50432 50232
= 50433 1
+ 10915 50118
+ 36983 50435
+ 1 50436
+ 5 50437
+ 3558 50431
+ 27656 50439
+ 5 50440
+ 17 50441
= 50442 1
+ 5 50436
+ 1 50444
+ 17 50440
+ 5 50446
= 50447 8
= 50446 1
+ 5 50435
+ 36983 50450
+ 17 50439
+ 27656 50452
= 50453 36997
+ 17 36999
+ 3558 25
= 50455 50456
spec 33897 10915 33898
spec 50457 50118 50458
refl 50451
law 50460
subst 50454 50450 50120 50459 50461
+ 17 36997
+ 27656 25
= 50463 50464
spec 33897 36983 33898
spec 50465 50435 50466
subst 50449 50451 50121 50462 50467
refl 50445
law 50469
subst 50448 50444 50121 50468 50470
spec 33897 1 33898
spec 32 50436 50472
subst 50443 50445 50122 50471 50473
+ 50118 50229
+ 5 50475
+ 50431 50232
+ 17 50477
= 50478 25
= 50477 1
+ 10915 50117
+ 36983 50481
+ 1 50482
+ 26494 50483
+ 3558 50430
+ 27656 50485
+ 5 50486
+ 26513 50487
= 50488 1
+ 26494 50482
+ 1 50490
+ 26513 50486
+ 5 50492
= 50493 8
= 50492 1
+ 26494 50481
+ 36983 50496
+ 26513 50485
+ 27656 50498
= 50499 36997
+ 26513 36999
+ 26513 1
+ 3558 50502
= 50501 50503
+ 26642 1
+ 5 50505
= 50166 50506
all 50507
spec 34 26494 5750
spec 50508 10915 50509
spec 50504 50117 50510
refl 50497
law 50512
subst 50500 50496 50435 50511 50513
+ 26513 36997
+ 27656 50502
= 50515 50516
spec 50508 36983 50509
spec 50517 50481 50518
subst 50495 50497 50436 50514 50519
refl 50491
law 50521
subst 50494 50490 50436 50520 50522
+ 26513 8
+ 5 50502
= 50524 50525
spec 50508 1 50509
spec 50526 50482 50527
subst 50489 50491 50437 50523 50528
+ 50117 50229
+ 26494 50530
+ 50430 50232
+ 26513 50532
= 50533 50502
= 50532 1
+ 36983 41541
+ 1 50536
+ 3458 50537
+ 3558 148
+ 27656 50539
+ 5 50540
+ 17771 50541
= 50542 1
+ 3458 50536
+ 1 50544
+ 17771 50540
+ 5 50546
= 50547 8
= 50546 1
+ 3458 41541
+ 36983 50550
+ 17771 50539
+ 27656 50552
= 50553 36997
+ 17771 36999
+ 3558 41590
= 50555 50556
+ 17859 8
+ 5 26054
= 50558 50559
all 50560
spec 34 3458 5750
spec 50561 10915 50562
spec 50557 133 50563
refl 50551
law 50565
subst 50554 50550 50481 50564 50566
+ 17771 36997
+ 27656 41590
= 50568 50569
spec 50561 36983 50562
spec 50570 41541 50571
subst 50549 50551 50482 50567 50572
refl 50545
law 50574
subst 50548 50544 50482 50573 50575
+ 17771 8
+ 5 41590
= 50577 50578
spec 50561 1 50562
spec 50579 50536 50580
subst 50543 50545 50483 50576 50581
+ 133 50229
+ 3458 50583
+ 148 50232
+ 17771 50585
= 50586 41590
= 50585 1
+ 133 50228
+ 1 50589
+ 148 50231
+ 5 50591
= 50592 8
= 50591 1
+ 36983 41548
+ 27656 41550
= 50596 36997
refl 50595
law 50598
subst 50597 41548 41541 41553 50599
+ 148 36997
+ 27656 149
= 50601 50602
spec 6134 36983 6135
spec 50603 10915 50604
subst 50594 50595 50536 50600 50605
refl 50590
law 50607
subst 50593 50589 50536 50606 50608
spec 6134 1 6135
spec 7998 50228 50610
subst 50588 50590 50537 50609 50611
refl 50584
law 50613
subst 50587 50583 50537 50612 50614
+ 50430 1
+ 17771 149
= 50616 50617
+ 17859 5
+ 50619 1
= 50620 50558
all 50621
spec 23 3458 5750
spec 50622 133 50623
spec 50618 50229 50624
subst 50535 50584 50538 50615 50625
subst 50535 50538 50483 50582 50626
refl 50531
law 50628
subst 50534 50530 50483 50627 50629
+ 50431 1
+ 26513 50616
= 50631 50632
spec 50168 50117 50169
spec 50633 50229 50634
subst 50480 50531 50484 50630 50635
subst 50480 50484 50437 50529 50636
refl 50476
law 50638
subst 50479 50475 50437 50637 50639
+ 50432 1
+ 17 50631
= 50641 50642
spec 19889 50118 19890
spec 50643 50229 50644
subst 50434 50476 50438 50640 50645
subst 50434 50438 50122 50474 50646
+ 50119 49079
+ 50432 50109
= 50649 50641
= 50109 1
* 50222 1
* 50225 5
= 50653 1
* 50221 1
+ 55 50655
* 50224 5
+ 2416 50657
= 50658 1
+ 1 50655
+ 5 50657
= 50661 8
= 50657 1
+ 44780 1120
* 26486 5
+ 50665 1976
= 50666 1
+ 36983 1120
+ 27656 1976
= 50669 36997
refl 50668
law 50671
subst 50670 1120 10915 27019 50672
= 50666 27621
= 50665 1
* 148 10915
* 400 3558
= 50677 1
* 6195 400
* 3458 1
* 5 1120
= 50680 50681
spec 85 148 19145
spec 50682 400 50683
* 1153 400
* 1118 548
= 50686 19125
refl 50685
law 50688
subst 50687 1153 6195 34001 50689
= 1 50686
spec 18687 1 18688
spec 26967 400 50692
subst 50691 50685 50676 50693 50689
subst 50678 50685 50679 50690 50694
subst 50678 50679 36983 50684 50695
* 400 1976
= 50697 1120
refl 44781
law 50699
subst 50698 1120 10915 27019 50700
spec 27823 1 27824
subst 50675 44781 50676 50701 50702
subst 50675 50676 36983 50696 50703
refl 50664
law 50705
subst 50674 44780 36983 50704 50706
subst 50667 50668 50228 50673 50707
* 50224 1
+ 27821 1978
= 50709 50710
* 50358 1
+ 27847 59
= 50712 50713
all 50714
spec 80 26493 5750
spec 50715 400 50716
spec 50711 1 50717
subst 50663 50664 50228 50708 50718
refl 50660
law 50720
subst 50662 50655 50228 50719 50721
+ 1 50657
= 50658 50723
refl 50656
law 50725
subst 50724 55 1 11950 50726
subst 50659 50660 50229 50722 50727
* 50225 1
+ 55 50709
= 50729 50730
spec 6190 50221 6191
spec 50731 1 50732
subst 50654 50656 50229 50728 50733
= 50109 64
subst 50735 880 50222 50414 50112
subst 50651 50652 50229 50734 50736
refl 50648
law 50738
subst 50650 49079 50229 50737 50739
+ 1 50109
= 50115 50741
= 50106 1
= 50106 6142
= 50105 1
= 50105 70
refl 50102
law 50747
subst 50746 880 50222 50414 50748
subst 50745 50254 50126 50288 50749
refl 50103
law 50751
subst 50744 50102 50126 50750 50752
subst 50743 50150 50119 50180 50753
+ 50103 49079
refl 50755
law 50756
subst 50742 50103 50119 50754 50757
subst 50116 50648 50429 50740 50758
subst 50116 50429 50122 50647 50759
subst 50116 50122 50096 50428 50760
subst 50108 49079 17 50114 50761
subst 50101 50103 548 50104 50762
mp 50097 50098 50763
intro 50764
mp 50094 5750 50765
intro 50766
gen 50767
mp 50089 5750 50768
intro 50769
dne 50770
mp 50086 5750 50771
intro 50772
gen 50773
mp 501 50082 50774
intro 50775
dne 50776
mp 515 50076 50777
intro 50778
intro 50779
intro 50780
gen 50781
gen 50782
gen 50783
gen 50784
gen 50785
mp 525 50069 50786
intro 50787
* 702 1244
+ 133 50789
= 50790 1
* 17 5285
* 1 50792
+ 5 19626
+ 50793 50794
+ 32355 50795
+ 23682 50796
+ 64 50797
* 5 1244
+ 50799 133
* 50800 597
+ 50801 17
= 1 50802
= 50802 1
+ 50793 19626
+ 32355 50805
+ 23682 50806
+ 64 50807
+ 50808 5
* 133 35891
* 5 50810
+ 133 11914
+ 50811 50812
+ 44758 50813
+ 18619 50814
+ 16587 50815
+ 50816 17
= 50817 1
+ 50807 5
+ 64 50819
+ 50815 17
+ 16587 50821
= 50822 16588
= 50821 1
+ 50806 5
+ 23682 50825
+ 50814 17
+ 18619 50827
= 50828 26549
= 50827 1
+ 50805 5
+ 32355 50831
+ 50813 17
+ 44758 50833
+ 44758 1
= 50834 50835
= 50833 1
+ 19626 5
+ 50793 50838
+ 50812 17
+ 50811 50840
+ 50811 1
= 50841 50842
= 50840 1
+ 5 1384
+ 17 50845
+ 133 25
+ 17 134
= 50847 50848
spec 7999 5 8000
spec 50849 1384 50850
+ 17 27185
+ 11914 17
+ 133 50853
= 50854 134
= 17623 19639
spec 15 1384 5750
spec 50856 5 50857
refl 50852
law 50859
subst 50855 27185 50845 50858 50860
+ 50812 1
+ 133 17623
= 50862 50863
spec 8019 1384 8020
spec 50864 5 50865
subst 50844 50852 50846 50861 50866
subst 50844 50846 50794 50851 50867
refl 50839
law 50869
subst 50843 50838 50794 50868 50870
+ 50813 1
+ 50811 50862
= 50872 50873
* 148 42584
* 17 50875
+ 50876 5
+ 50877 1
+ 50876 8
= 50878 50879
all 50880
spec 23 50793 5750
spec 50881 19626 50882
spec 50874 5 50883
subst 50837 50839 50795 50871 50884
refl 50832
law 50886
subst 50836 50831 50795 50885 50887
+ 50814 1
+ 44758 50872
= 50889 50890
* 17 26493
+ 50892 5
+ 50893 1
+ 50892 8
= 50894 50895
all 50896
spec 23 32355 5750
spec 50897 50805 50898
spec 50891 5 50899
subst 50830 50832 50796 50888 50900
refl 50826
law 50902
subst 50829 50825 50796 50901 50903
+ 50815 1
+ 18619 50889
= 50905 50906
spec 26922 50806 26923
spec 50907 5 50908
subst 50824 50826 50797 50904 50909
refl 50820
law 50911
subst 50823 50819 50797 50910 50912
+ 50816 1
+ 16587 50905
= 50914 50915
spec 28074 50807 28075
spec 50916 5 50917
subst 50818 50820 50798 50913 50918
= 50802 42
= 50801 1
+ 32355 17
+ 64 50922
* 50923 6126
+ 44758 133
+ 16587 50925
* 50926 6223
= 50927 1
+ 64 23682
+ 50929 50806
+ 16587 18619
+ 50931 1
+ 16587 26549
= 50932 50933
spec 28074 23682 28075
spec 50934 50806 50935
* 64 6126
* 50922 6126
+ 50937 50938
* 16587 6223
* 50925 6223
+ 50940 50941
= 50942 1
+ 50929 50938
+ 50931 50941
= 50945 50932
= 50941 1
+ 32355 50793
+ 50948 19626
+ 44758 50811
+ 50950 1
+ 44758 50842
= 50951 50952
spec 50897 50793 50898
spec 50953 19626 50954
* 32355 6126
+ 50956 19634
* 44758 6223
+ 50958 19635
= 50959 1
+ 50948 19634
+ 50950 19635
= 50962 50951
refl 50961
law 50964
subst 50963 19634 19626 19650 50965
= 50959 19904
= 50958 1
* 32355 51
* 32355 133
+ 50969 50970
* 44758 51
* 44758 148
+ 50972 50973
= 50974 1
+ 32355 50970
+ 44758 50973
= 50977 50835
= 50973 1
* 1384 133
* 1 50980
* 11914 148
* 5 50982
= 50983 59
spec 32523 133 32524
refl 50981
law 50986
subst 50984 50980 50792 50985 50987
* 44758 1
* 5 20497
= 50989 50990
spec 85 1384 19145
spec 50991 133 50992
subst 50979 50981 50793 50988 50993
refl 50976
law 50995
subst 50978 50970 50793 50994 50996
+ 1 50973
= 50974 50998
spec 53 32355 5750
refl 50971
law 51001
subst 50999 50969 32355 51000 51002
subst 50975 50976 50948 50997 51003
* 44758 252
+ 50972 50989
= 51005 51006
* 50892 8
* 50892 5
* 50892 1
+ 51009 51010
= 51008 51011
all 51012
spec 74 32355 5750
spec 51013 51 51014
spec 51007 133 51015
subst 50968 50971 50948 51004 51016
refl 50957
law 51018
subst 50967 50956 50948 51017 51019
subst 50960 50961 50949 50966 51020
* 50925 1
+ 50989 274
= 51022 51023
* 50893 1
+ 51010 59
= 51025 51026
all 51027
spec 80 32355 5750
spec 51028 17 51029
spec 51024 6126 51030
subst 50947 50957 50949 51021 51031
subst 50947 50949 50806 50955 51032
refl 50944
law 51034
subst 50946 50938 50806 51033 51035
+ 1 50941
= 50942 51037
= 50940 1
* 64 51
+ 51040 23201
* 16587 51
+ 51042 18622
= 51043 1
+ 64 23201
+ 16587 18622
= 51046 16588
refl 51045
law 51048
subst 51047 23201 23682 23689 51049
+ 1 18622
= 51043 51051
spec 53 64 5750
refl 51041
law 51054
subst 51052 51040 64 51053 51055
subst 51044 51045 50929 51050 51056
* 16587 252
+ 51042 23685
= 51058 51059
spec 28037 51 28038
spec 51060 133 51061
subst 51039 51041 50929 51057 51062
refl 50939
law 51064
subst 51038 50937 50929 51063 51065
subst 50943 50944 50930 51036 51066
* 50926 1
+ 23685 51022
= 51068 51069
spec 27189 50922 27190
spec 51070 6126 51071
subst 50928 50939 50930 51067 51072
subst 50928 50930 50808 50936 51073
* 50923 319
* 50926 597
= 51076 51068
refl 51075
law 51078
subst 51077 319 6126 6253 51079
= 50801 19811
= 50800 1
+ 64 32355
+ 51083 17
+ 16587 44758
+ 51085 1
+ 16587 50835
= 51086 51087
spec 28074 32355 28075
spec 51088 17 51089
= 50800 8006
= 50799 1
* 1 50845
* 5 25
+ 16587 59
= 51094 51095
spec 73 5 19196
spec 51096 1384 51097
= 50799 59
= 1244 1
= 1244 42
refl 481
law 51102
subst 51101 384 1384 19693 51103
subst 51100 27185 50845 50858 51104
refl 484
law 51106
subst 51099 481 50845 51105 51107
subst 51092 51093 51083 51098 51108
refl 485
law 51110
subst 51091 484 51083 51109 51111
subst 51082 51084 50923 51090 51112
refl 486
law 51114
subst 51081 485 50923 51113 51115
subst 50921 51075 50924 51080 51116
subst 50921 50924 50808 51074 51117
refl 487
law 51119
subst 50920 486 50808 51118 51120
subst 50804 50809 50798 50919 51121
subst 50803 487 50798 51122 51120
+ 50793 50845
+ 32355 51124
+ 23682 51125
+ 64 51126
+ 17 51127
+ 17 11914
+ 50811 51129
+ 44758 51130
+ 18619 51131
+ 16587 51132
+ 133 51133
= 51134 1
+ 17 51126
+ 64 51136
+ 133 51132
+ 16587 51138
= 51139 16588
= 51138 1
+ 17 51125
+ 23682 51142
+ 133 51131
+ 18619 51144
= 51145 26549
= 51144 1
+ 17 51124
+ 32355 51148
+ 133 51130
+ 44758 51150
= 51151 50835
= 51150 1
+ 50793 50846
+ 133 51129
+ 50811 51155
= 51156 50842
refl 51154
law 51158
subst 51157 50846 50794 50851 51159
+ 133 50842
+ 50811 134
= 51161 51162
spec 7999 50793 8000
spec 51163 50845 51164
subst 51153 51154 50795 51160 51165
refl 51149
law 51167
subst 51152 51148 50795 51166 51168
+ 133 50835
+ 44758 134
= 51170 51171
spec 7999 32355 8000
spec 51172 51124 51173
subst 51147 51149 50796 51169 51174
refl 51143
law 51176
subst 51146 51142 50796 51175 51177
+ 133 26549
+ 18619 134
= 51179 51180
spec 7999 23682 8000
spec 51181 51125 51182
subst 51141 51143 50797 51178 51183
refl 51137
law 51185
subst 51140 51136 50797 51184 51186
+ 133 16588
+ 16587 134
= 51188 51189
spec 7999 64 8000
spec 51190 51126 51191
subst 51135 51137 50798 51187 51192
= 50790 134
= 50789 1
+ 1 3632
+ 51 51196
* 51197 50845
+ 5 18338
+ 51 51199
* 51200 51129
= 51201 1
+ 23682 50948
+ 64 51203
+ 50845 51204
+ 18619 50950
+ 16587 51206
+ 51129 51207
= 51208 1
+ 50793 1384
+ 32355 51210
+ 23682 51211
+ 64 51212
+ 5 51213
+ 50811 11914
+ 44758 51215
+ 18619 51216
+ 16587 51217
+ 17 51218
= 51219 1
+ 5 51212
+ 64 51221
+ 17 51217
+ 16587 51223
= 51224 16588
= 51223 1
+ 5 51211
+ 23682 51227
+ 17 51216
+ 18619 51229
= 51230 26549
= 51229 1
+ 5 51210
+ 32355 51233
+ 17 51215
+ 44758 51235
= 51236 50835
+ 17 50842
+ 50811 25
= 51238 51239
spec 33897 50793 33898
spec 51240 1384 51241
refl 51234
law 51243
subst 51237 51233 51124 51242 51244
+ 17 50835
+ 44758 25
= 51246 51247
spec 33897 32355 33898
spec 51248 51210 51249
subst 51232 51234 51125 51245 51250
refl 51228
law 51252
subst 51231 51227 51125 51251 51253
+ 17 26549
+ 18619 25
= 51255 51256
spec 33897 23682 33898
spec 51257 51211 51258
subst 51226 51228 51126 51254 51259
refl 51222
law 51261
subst 51225 51221 51126 51260 51262
+ 17 16588
+ 16587 25
= 51264 51265
spec 33897 64 33898
spec 51266 51212 51267
subst 51220 51222 51127 51263 51268
+ 1384 51204
+ 5 51270
+ 11914 51207
+ 17 51272
= 51273 25
= 51272 1
+ 1384 51203
+ 64 51276
+ 11914 51206
+ 16587 51278
= 51279 16588
= 51278 1
+ 1384 50948
+ 23682 51282
+ 11914 50950
+ 18619 51284
= 51285 26549
= 51284 1
+ 1384 50793
+ 32355 51288
+ 11914 50811
+ 44758 51290
= 51291 50835
spec 50856 50793 50857
refl 51289
law 51294
subst 51292 51288 51210 51293 51295
+ 11914 50835
+ 44758 17623
= 51297 51298
+ 26493 8
+ 26493 1
+ 5 51301
= 51300 51302
all 51303
spec 34 1384 5750
spec 51304 32355 51305
spec 51299 50793 51306
subst 51287 51289 51211 51296 51307
refl 51283
law 51309
subst 51286 51282 51211 51308 51310
+ 11914 26549
+ 18619 17623
= 51312 51313
spec 51304 23682 51305
spec 51314 50948 51315
subst 51281 51283 51212 51311 51316
refl 51277
law 51318
subst 51280 51276 51212 51317 51319
+ 11914 16588
+ 16587 17623
= 51321 51322
spec 51304 64 51305
spec 51323 51203 51324
subst 51275 51277 51213 51320 51325
refl 51271
law 51327
subst 51274 51270 51213 51326 51328
+ 51129 1
+ 17 17623
= 51330 51331
spec 19889 1384 19890
spec 51332 51204 51333
subst 51209 51271 51214 51329 51334
subst 51209 51214 51127 51269 51335
* 51 50845
* 51196 50845
+ 51337 51338
* 51 51129
* 51199 51129
+ 51340 51341
= 51342 1
+ 50845 51338
+ 51129 51341
= 51345 51330
= 51341 1
+ 23682 50793
+ 51083 51348
+ 18619 50811
+ 51085 51350
= 51351 1
+ 32355 51348
+ 64 51353
+ 44758 51350
+ 16587 51355
= 51356 16588
+ 44758 26549
+ 18619 50835
= 51358 51359
+ 50892 1
+ 5 51361
= 50895 51362
all 51363
spec 34 32355 5750
spec 51364 23682 51365
spec 51360 50793 51366
refl 51354
law 51368
subst 51357 51353 51203 51367 51369
spec 51088 51348 51089
subst 51352 51354 51204 51370 51371
* 3632 50845
+ 51093 51373
* 5 51129
* 18338 51129
+ 51375 51376
= 51377 1
+ 51083 51373
+ 51085 51376
= 51380 51086
= 51376 1
* 3632 1384
+ 33042 51383
* 18338 11914
+ 18667 51385
= 51386 1
+ 23682 51383
+ 18619 51385
= 51389 26549
= 51385 1
* 1 32331
* 148 11914
* 5 51393
= 51394 59
= 51393 1
* 1243 148
= 51397 6195
refl 32338
law 51399
subst 51398 384 1384 19693 51400
= 1 51397
* 148 274
= 44819 51403
spec 26968 17 26969
spec 51404 133 51405
subst 51402 32338 32331 51406 51400
subst 51396 32338 50980 51401 51407
subst 51396 50980 50792 50985 51408
refl 51392
law 51410
subst 51395 32331 50792 51409 51411
spec 28872 1384 28873
subst 51391 51392 50793 51412 51413
refl 51388
law 51415
subst 51390 51383 50793 51414 51416
+ 1 51385
= 51386 51418
refl 51384
law 51420
subst 51419 33042 23682 33050 51421
subst 51387 51388 51348 51417 51422
* 18338 25
+ 18667 28870
= 51424 51425
* 1374 8
* 1374 5
+ 51428 18668
= 51427 51429
all 51430
spec 74 3632 5750
spec 51431 5 51432
spec 51426 1384 51433
subst 51382 51384 51348 51423 51434
refl 51379
law 51436
subst 51381 51373 51348 51435 51437
+ 1 51376
= 51377 51439
refl 51374
law 51441
subst 51440 51093 51083 51098 51442
subst 51378 51379 51349 51438 51443
* 51199 1
+ 59 28870
= 51445 51446
spec 79 3632 19700
spec 51447 50845 51448
subst 51347 51374 51349 51444 51449
subst 51347 51349 51204 51372 51450
refl 51344
law 51452
subst 51346 51338 51204 51451 51453
+ 1 51341
= 51342 51455
= 51340 1
* 51 1384
+ 2416 51458
* 51 11914
+ 5611 51460
= 51461 1
+ 5 51458
+ 17 51460
= 51464 25
spec 56 1384 5750
refl 51463
law 51467
subst 51465 51458 1384 51466 51468
+ 1 51460
= 51461 51470
refl 51459
law 51472
subst 51471 2416 5 27253 51473
subst 51462 51463 50845 51469 51474
* 51 25
+ 5611 55
= 51476 51477
spec 8136 5 8137
spec 51478 1384 51479
subst 51457 51459 50845 51475 51480
refl 51339
law 51482
subst 51456 51337 50845 51481 51483
subst 51343 51344 51205 51454 51484
* 51200 1
+ 55 51445
= 51486 51487
spec 6190 51196 6191
spec 51488 50845 51489
subst 51202 51339 51205 51485 51490
subst 51202 51205 51127 51336 51491
* 51197 481
* 51200 1244
= 51494 51486
refl 51493
law 51496
subst 51495 481 50845 51105 51497
* 1 1244
= 50789 51499
= 702 1
+ 51196 51
+ 51199 51
= 51503 1
+ 51 3632
+ 1 51505
spec 19728 3632 19730
+ 3632 51
+ 1 51508
+ 18338 51
+ 5 51510
= 51511 8
+ 18338 1
+ 1 18338
= 51513 51514
spec 15 3632 5750
spec 51515 51 51516
refl 51509
law 51518
subst 51512 51508 51505 51517 51519
+ 51199 1
+ 5 51513
= 51521 51522
spec 22 3632 19740
spec 51523 51 51524
subst 51504 51509 51506 51520 51525
subst 51504 51506 51197 51507 51526
s 51196
= 1 51503
+ 51196 0
s 51530
+ 51199 0
s 51532
= 51533 214
add0 51196
law 51535
refl 51531
law 51537
subst 51534 51530 51196 51536 51538
addS 51196 0
law 51540
subst 51504 51531 51528 51539 51541
refl 51502
law 51543
subst 51529 51502 51528 51542 51544
= 702 214
= 604 1
* 6126 1
* 6223 5
= 51549 1
+ 55 274
+ 2416 1151
= 51552 1
+ 1 274
+ 5 1151
= 51555 8
refl 51554
law 51557
subst 51556 274 3632 28876 51558
+ 1 1151
= 51552 51560
refl 51551
law 51562
subst 51561 55 1 11950 51563
subst 51553 51554 51196 51559 51564
spec 43278 1 43279
subst 51550 51551 51196 51565 51566
= 604 64
refl 324
law 51569
subst 51568 319 6126 6253 51570
subst 51547 51548 51196 51567 51571
refl 480
law 51573
subst 51546 324 51196 51572 51574
subst 51501 51528 51502 51545 51575
subst 51501 51502 51197 51527 51576
refl 482
law 51578
subst 51500 480 51197 51577 51579
subst 51195 51493 51198 51498 51580
subst 51195 51198 51127 51492 51581
refl 483
law 51583
subst 51194 482 51127 51582 51584
subst 50791 51128 50798 51193 51585
subst 50791 50798 487 51123 51586
gen 51587
gen 51588
gen 51589
gen 51590
mp 492 50788 51591
intro 51592
imp 459 49747
all 51594
imp 51595 89
all 51596
imp 51597 89
imp 225 51598
all 51599
spec 51599 1 5750
mp 107 51601 7635
intro 51602
imp 323 49747
all 51604
imp 51605 89
all 51606
imp 51607 89
imp 415 51608
imp 51599 51609
all 51610
imp 3814 470
all 51612
imp 51613 89
all 51614
imp 51615 89
imp 112 51616
ind 51599
s 45588
* 51619 1
* 339 0
s 51621
= 51620 51622
imp 51623 89
all 51624
imp 51625 89
imp 3814 51626
all 51627
spec 51614 0 5750
mp 51628 51629 5811
intro 51630
intro 51631
mp 51617 51618 51632
spec 37363 5 37364
mp 123 51634 37366
mp 415 51635 5750
mp 225 5750 51636
* 2267 17
s 51638
= 49757 51639
imp 51640 89
all 51641
imp 51642 89
imp 24757 51643
all 51644
imp 51645 89
all 51646
imp 51647 89
* 420 5
= 51649 49904
imp 51650 89
all 51651
imp 51652 89
imp 51653 89
all 51654
* 550 5
= 51656 49915
imp 51657 89
all 51658
imp 51659 89
imp 51660 89
all 51661
imp 51662 89
imp 1215 51663
imp 11306 51664
imp 48625 51665
imp 1950 51666
imp 13642 31289
imp 265 51668
all 51669
* 721 5
s 49940
= 51671 51672
imp 51673 89
all 51674
imp 51675 89
imp 51676 89
all 51677
imp 51678 89
imp 415 51679
imp 23007 51680
imp 51670 51681
imp 31277 51682
all 51683
imp 399 31404
imp 265 51685
all 51686
* 2471 5
* 903 1
s 51689
= 51688 51690
imp 51691 89
all 51692
imp 51693 89
imp 51694 89
all 51695
imp 51696 89
imp 415 51697
imp 411 51698
imp 51687 51699
imp 31392 51700
all 51701
all 51702
spec 436 133 5750
spec 51703 17 51704
spec 51684 17 51705
spec 51667 5 51706
mp 395 51707 5750
mp 407 51708 5750
mp 8587 51709 22680
mp 1910 51710 5750
* 36113 17
s 51712
= 50037 51713
imp 51714 89
all 51715
imp 51716 89
imp 47346 51717
all 51718
imp 51719 89
all 51720
imp 51721 89
* 10932 1
* 36146 17
s 51724
= 51723 51725
imp 51726 89
all 51727
imp 51728 89
imp 10951 51729
all 51730
imp 51731 89
all 51732
imp 51733 89
* 148 51713
+ 51735 17
* 36113 51736
s 51737
= 50037 51738
imp 51739 89
all 51740
imp 51741 89
imp 47346 51742
all 51743
* 17 49904
+ 51745 1
spec 51732 51746 5750
* 2471 1
= 51748 5
imp 51749 89
all 51750
imp 51751 89
s 50109
* 49805 51753
* 133 51753
+ 51755 5
* 2267 51756
s 51757
= 1 51738
* 36113 1
s 51760
* 148 51761
+ 51762 1
* 36113 51763
s 51764
* 50013 51761
= 51765 51766
* 36146 1
s 51768
* 5 51769
+ 51770 1
* 36146 51771
s 51772
* 36146 5
s 51774
* 51775 51769
= 51773 51776
all 51777
spec 447 2267 5750
spec 51778 133 51779
spec 51767 5 51780
refl 51758
law 51782
subst 51759 51758 51754 51781 51783
imp 7669 89
* 50013 51713
= 50037 51786
imp 51787 89
all 51788
imp 51789 89
* 36146 400
s 51791
= 51748 51792
imp 51793 89
all 51794
imp 51795 89
* 51792 5
= 51748 51797
imp 51798 89
all 51799
imp 51800 89
imp 51796 51801
= 49972 17
imp 51803 89
all 51804
imp 51805 89
= 49972 69
imp 51807 89
all 51808
imp 51809 89
imp 51806 51810
all 51811
* 214 548
s 51813
spec 285 51814 5750
spec 51812 49805 51815
spec 51802 51753 51816
= 51723 51792
imp 51818 89
all 51819
imp 51820 89
imp 7781 51821
spec 51822 1 5750
spec 230 148 39010
spec 287 148 39004
mp 47346 51825 5750
mp 9789 51824 51826
mp 51785 51827 5750
mp 1252 51823 51828
mp 50041 51817 51829
mp 51790 5750 51830
intro 51831
* 36146 133
s 51833
* 51792 51834
= 51723 51835
imp 51836 89
all 51837
imp 51838 89
subst 776 1 148 5750 9621
* 2521 726
s 51841
* 51842 1
= 51843 5
imp 51844 89
all 51845
imp 51846 89
* 51753 49805
= 1 51786
* 50013 1
* 1 50013
= 51850 51851
spec 66 49805 5750
spec 51852 51753 51853
refl 51754
law 51855
subst 51849 51754 51848 51854 51856
* 5697 1
= 51858 51713
imp 51859 89
all 51860
imp 51861 89
= 51843 51834
imp 51863 89
all 51864
imp 51865 89
* 51834 5
= 51843 51867
imp 51868 89
all 51869
imp 51870 89
imp 51866 51871
* 2697 908
s 51873
* 51874 1
= 51875 17
imp 51876 89
all 51877
imp 51878 89
= 51875 69
imp 51880 89
all 51881
imp 51882 89
imp 51879 51883
all 51884
spec 285 35561 5750
spec 51885 51753 51886
spec 51872 49805 51887
* 35561 17
= 51889 51753
spec 51860 17 5750
mp 51890 51891 5750
intro 51892
mp 51862 51888 51893
subst 51847 51848 51754 51857 51894
subst 51839 148 1 51840 51895
mp 51790 5750 51896
intro 51897
mp 51785 51832 51898
intro 51899
dne 51900
subst 51752 51754 51758 51784 51901
intro 51902
gen 51903
mp 51744 51747 51904
intro 51905
mp 51734 5750 51906
intro 51907
gen 51908
mp 51652 5750 51909
intro 51910
dne 51911
mp 51722 5750 51912
intro 51913
gen 51914
mp 51655 51711 51915
intro 51916
dne 51917
mp 51648 5750 51918
intro 51919
gen 51920
mp 51597 51637 51921
intro 51922
dne 51923
intro 51924
intro 51925
gen 51926
mp 51611 51633 51927
mp 51600 51603 51928
intro 51929
intro 51930
gen 51931
gen 51932
mp 479 51593 51933
intro 51934
* 17 6509
+ 51936 5
* 133 51937
s 51938
= 51939 1
+ 2388 16587
+ 32262 51941
+ 51 51942
s 384
* 51944 6509
= 1 51945
= 51945 1
+ 51 16587
+ 51 2388
* 51948 51949
+ 51 1384
* 51951 43117
= 51952 1
+ 32262 16587
+ 51949 51954
* 5 50792
+ 51956 1384
+ 43117 51957
= 51958 1
+ 2388 51954
+ 51 51960
+ 4941 51957
+ 51 51962
= 51963 252
+ 51956 1
+ 4941 51965
+ 51956 19138
= 51966 51967
+ 1379 8
+ 5 19884
= 51969 51970
all 51971
spec 34 2388 5750
spec 51972 32262 51973
spec 51968 16587 51974
refl 51961
law 51976
subst 51964 51960 51942 51975 51977
+ 43117 1
+ 51 19138
= 51979 51980
spec 6229 2388 6230
spec 51981 51954 51982
subst 51959 51961 51943 51978 51983
* 51 51949
* 16587 51949
+ 51985 51986
* 51 43117
* 1384 43117
+ 51988 51989
= 51990 1
+ 51949 51986
+ 43117 51989
= 51993 51979
= 51989 1
+ 16587 32262
+ 1 1384
= 16601 51997
spec 15 16587 5750
spec 51998 32262 51999
+ 51042 32264
* 1384 51
+ 52002 32265
= 52003 1
+ 16587 32264
+ 1384 32265
= 52006 16601
refl 52005
law 52008
subst 52007 32264 32262 32310 52009
+ 1 32265
= 52003 52011
spec 53 16587 5750
refl 52001
law 52014
subst 52012 51042 16587 52013 52015
subst 52004 52005 51996 52010 52016
* 1384 252
+ 52002 18623
= 52018 52019
* 11914 8
+ 32499 20497
= 52021 52022
all 52023
spec 74 16587 5750
spec 52024 51 52025
spec 52020 2388 52026
subst 51995 52001 51996 52017 52027
subst 51995 51996 51954 52000 52028
refl 51992
law 52030
subst 51994 51986 51954 52029 52031
+ 1 51989
= 51990 52033
= 51988 1
* 51 2388
+ 1601 52036
* 51 4941
+ 1601 52038
= 52039 1
+ 51 52036
+ 51 52038
= 52042 252
spec 56 2388 5750
refl 52041
law 52045
subst 52043 52036 2388 52044 52046
+ 1 52038
= 52039 52048
refl 52037
law 52050
subst 52049 1601 51 8125 52051
subst 52040 52041 51949 52047 52052
spec 8132 2388 8138
subst 52035 52037 51949 52053 52054
refl 51987
law 52056
subst 52034 51985 51949 52055 52057
subst 51991 51992 51955 52032 52058
* 51951 1
+ 55 18623
= 52060 52061
spec 6190 16587 6191
spec 52062 51949 52063
subst 51953 51987 51955 52059 52064
subst 51953 51955 51943 51984 52065
* 51948 438
* 51951 6509
= 52068 52060
= 6509 1
+ 2388 51
+ 1 4941
= 19138 52072
spec 15 2388 5750
spec 52073 51 52074
s 2388
= 1 43120
= 43120 1
+ 2388 0
s 52079
= 43134 214
add0 2388
law 52082
refl 52080
law 52084
subst 52081 52079 2388 52083 52085
addS 2388 0
law 52087
subst 52078 52080 52076 52086 52088
refl 52071
law 52090
subst 52077 52071 52076 52089 52091
= 6509 214
refl 438
law 52094
subst 52093 70 2388 19151 52095
subst 52070 52076 52071 52092 52096
subst 52070 52071 51949 52075 52097
refl 52067
law 52099
subst 52069 438 51949 52098 52100
* 1 6509
= 51945 52102
= 51944 1
+ 16587 51
spec 51998 51 51999
s 16587
+ 1384 51
= 1 52108
= 52108 1
+ 16587 0
s 52111
+ 1384 0
s 52113
= 52114 214
add0 16587
law 52116
refl 52112
law 52118
subst 52115 52111 16587 52117 52119
addS 16587 0
law 52121
subst 52110 52112 52107 52120 52122
refl 52105
law 52124
subst 52109 52105 52107 52123 52125
= 51944 214
refl 443
law 52128
subst 52127 69 16587 18638 52129
subst 52104 52107 52105 52126 52130
subst 52104 52105 51948 52106 52131
refl 444
law 52133
subst 52103 443 51948 52132 52134
subst 51947 52067 51950 52101 52135
subst 51947 51950 51943 52066 52136
subst 51946 444 51943 52137 52134
+ 51942 51
+ 4941 1384
+ 51956 52140
+ 52141 51
= 52142 1
+ 51 51941
+ 32262 52144
+ 51956 252
+ 51 51965
= 52146 52147
* 17 50810
+ 52149 8
+ 52149 1
+ 5 52151
= 52150 52152
all 52153
spec 34 32262 5750
spec 52154 51 52155
spec 52148 51941 52156
+ 51941 51
+ 32262 52158
+ 52140 51
+ 51956 52160
= 52161 51965
= 52160 1
+ 2388 51948
+ 4941 252
= 52165 51980
spec 51972 51 51973
spec 52166 16587 52167
+ 2388 52105
+ 4941 52108
= 52170 19138
refl 52169
law 52172
subst 52171 52105 51948 52106 52173
+ 52140 1
+ 4941 16601
= 52175 52176
+ 1379 5
+ 52178 1
= 52179 51969
all 52180
spec 23 2388 5750
spec 52181 16587 52182
spec 52177 51 52183
subst 52163 52169 52164 52174 52184
subst 52163 52164 52144 52168 52185
refl 52159
law 52187
subst 52162 52158 52144 52186 52188
+ 52141 1
+ 51956 52175
= 52190 52191
+ 52149 5
+ 52193 1
= 52194 52150
all 52195
spec 23 32262 5750
spec 52196 51941 52197
spec 52192 51 52198
subst 52143 52159 52145 52189 52199
subst 52143 52145 51943 52157 52200
s 51942
= 1 52142
+ 51942 0
s 52204
+ 52141 0
s 52206
= 52207 214
add0 51942
law 52209
refl 52205
law 52211
subst 52208 52204 51942 52210 52212
addS 51942 0
law 52214
subst 52143 52205 52202 52213 52215
refl 52139
law 52217
subst 52203 52139 52202 52216 52218
= 51939 214
= 51938 1
+ 32324 5
+ 1 52222
* 17 52223
+ 32326 17
+ 5 52225
* 133 52226
= 52227 1
* 17 52222
+ 70 52229
* 133 52225
+ 169 52231
= 52232 1
+ 2388 52229
+ 4941 52231
= 52235 19138
= 52231 1
+ 32325 69
+ 32327 384
= 52239 1
+ 32262 69
+ 51956 384
= 52242 51965
refl 52241
law 52244
subst 52243 69 16587 18638 52245
+ 1 384
= 52239 52247
refl 52238
law 52249
subst 52248 32325 32262 32365 52250
subst 52240 52241 51954 52246 52251
+ 32326 1
* 133 52253
+ 32327 274
= 52254 52255
spec 19176 32324 19177
spec 52256 5 52257
subst 52237 52238 51954 52252 52258
refl 52234
law 52260
subst 52236 52229 51954 52259 52261
+ 1 52231
= 52232 52263
refl 52230
law 52265
subst 52264 70 2388 19151 52266
subst 52233 52234 51960 52262 52267
spec 19172 52222 19178
subst 52228 52230 51960 52268 52269
subst 52228 51960 51942 51975 52270
= 51938 274
= 51937 1
+ 52222 1
+ 52225 5
= 52275 1
+ 32324 13
+ 32326 8
+ 5 52253
= 52278 52279
+ 38576 8
+ 38576 1
+ 5 52282
= 52281 52283
all 52284
spec 34 32324 5750
spec 52285 1 52286
spec 52280 5 52287
+ 32324 8
+ 32326 18
= 52290 52253
refl 52289
law 52292
subst 52291 8 13 46880 52293
+ 52225 1
+ 32326 25
= 52295 52296
+ 38576 5
+ 52298 1
= 52299 52281
all 52300
spec 23 32324 5750
spec 52301 5 52302
spec 52297 1 52303
subst 52276 52289 52277 52294 52304
subst 52276 52277 52223 52288 52305
= 51937 13
= 51936 1
* 5 51949
* 17 43117
= 52310 1
+ 5 32324
spec 33949 32324 33950
* 5 2388
+ 4973 52314
* 17 4941
+ 8516 52316
= 52317 1
+ 5 52314
+ 17 52316
= 52320 25
= 52316 1
* 64 17
spec 23687 17 23688
* 59 17
* 69 133
= 52326 3632
refl 52325
law 52328
subst 52327 59 64 23693 52329
= 1 52326
spec 84 17 27213
subst 52331 52325 52314 52332 52329
subst 52322 52325 52323 52330 52333
subst 52322 52323 32324 52324 52334
refl 52319
law 52336
subst 52321 52314 32324 52335 52337
+ 1 52316
= 52317 52339
refl 52315
law 52341
subst 52340 4973 5 19911 52342
subst 52318 52319 52312 52338 52343
spec 19917 2388 19920
subst 52311 52315 52312 52344 52345
subst 52311 52312 52222 52313 52346
= 51936 70
refl 439
law 52349
subst 52348 438 51949 52098 52350
subst 52308 52309 52222 52347 52351
refl 440
law 52353
subst 52307 439 52222 52352 52354
subst 52273 52274 52223 52306 52355
refl 441
law 52357
subst 52272 440 52223 52356 52358
subst 52221 52224 51942 52271 52359
refl 442
law 52361
subst 52220 441 51942 52360 52362
subst 51940 52202 52139 52219 52363
subst 51940 52139 51943 52201 52364
subst 51940 51943 444 52138 52365
gen 52366
gen 52367
gen 52368
mp 448 51935 52369
intro 52370
* 806 5
* 35561 1
s 52373
= 52372 52374
imp 52375 89
all 52376
imp 52377 89
imp 52378 89
all 52379
imp 52380 89
= 58 400
imp 52382 89
all 52383
spec 48624 214 5750
spec 256 1 5750
mp 256 52385 52386
spec 41128 133 41129
+ 214 5
= 52389 17
spec 457 5 5750
+ 6 17
= 52392 1
+ 51 13
+ 189 5
= 1 52395
= 52395 1
+ 7991 5
= 52398 1
+ 51 18
= 52400 252
refl 6227
law 52402
subst 52401 8 13 46880 52403
spec 39269 1 39270
subst 52399 6227 52394 52404 52405
= 52395 13
refl 7
law 52408
subst 52407 6 6186 33965 52409
subst 52397 6226 52394 52406 52410
subst 52396 7 52394 52411 52409
+ 252 5
spec 6228 5 41939
= 52392 42
refl 52389
law 52416
subst 52415 214 252 41960 52417
subst 52393 52413 52394 52414 52418
subst 52393 52394 7 52412 52419
subst 52393 7 17 5750 52420
mp 52390 52391 52421
intro 52422
mp 459 52388 52423
mp 4132 52424 5750
mp 1215 52387 52425
* 8740 5
s 51858
= 52427 52428
imp 52429 89
all 52430
imp 52431 89
imp 52432 89
all 52433
imp 52434 89
* 806 1
* 805 805
* 805 52437
s 52438
= 52436 52439
imp 52440 89
all 52441
= 252 805
imp 52443 89
all 52444
imp 52445 89
spec 382 416 5750
spec 31998 400 31999
mp 31992 52448 32001
mp 31277 52449 5750
mp 52446 52447 52450
* 2252 5
s 51843
= 52452 52453
imp 52454 89
all 52455
imp 52456 89
imp 52457 89
all 52458
imp 52459 89
* 597 8739
* 19602 52461
+ 52462 5
* 8740 52463
= 52464 52428
imp 52465 89
all 52466
imp 52467 89
* 319 805
* 4671 52469
+ 52470 1
spec 52458 52471 5750
* 806 52471
* 35561 52470
s 52474
= 52473 52475
spec 52466 52470 5750
= 52464 1
* 806 52470
+ 52479 52436
* 8740 52462
+ 52481 52427
= 52482 1
+ 52479 52439
* 8739 8739
* 8739 52485
s 52486
+ 52481 52487
= 52488 1
* 549 52470
s 52490
+ 52479 52491
* 1530 52462
s 52493
+ 52481 52494
= 52495 1
+ 806 549
* 52497 52470
s 52498
+ 8740 1530
* 52500 52462
s 52501
* 1 52462
s 52503
= 52502 52504
= 1 5697
= 5697 1
+ 319 189
* 52508 548
s 52509
+ 597 319
* 52511 555
s 52512
= 52513 1
+ 805 549
s 52515
= 1 52500
+ 8740 1
+ 8739 1
s 52519
= 52518 52520
spec 11 805 5750
spec 52521 549 52522
refl 52497
law 52524
subst 52517 52497 52516 52523 52525
= 52513 214
* 52511 1
+ 607 324
= 52528 52529
* 7463 1
+ 25391 59
= 52531 52532
all 52533
spec 80 319 5750
spec 52534 189 52535
spec 52530 548 52536
refl 52510
law 52538
subst 52527 52509 52515 52537 52539
subst 52514 52516 52497 52526 52540
s 17774
= 5697 52542
s 3898
= 1 52511
addS 319 17
law 52546
refl 52508
law 52548
subst 52545 52508 52544 52547 52549
= 599 214
+ 597 133
= 1 52552
refl 3898
law 52554
subst 52553 3898 148 5750 52555
refl 597
law 52557
subst 52551 148 3898 52556 52558
subst 10837 52544 52508 52550 52559
refl 35561
law 52561
subst 52543 597 52508 52560 52562
subst 52507 52510 52497 52541 52563
subst 52506 35561 52497 52564 52562
refl 52499
law 52566
subst 52505 52497 35561 52565 52567
+ 52479 52490
s 52569
+ 52481 52493
s 52571
= 52572 214
= 1 52501
* 52500 1
* 8740 1
* 1530 1
+ 52576 52577
= 52575 52578
+ 2252 5
* 52580 1
* 2252 1
+ 52582 59
= 52581 52583
all 52584
spec 80 806 5750
spec 52585 549 52586
spec 52579 52470 52587
refl 52498
law 52589
subst 52574 52498 52569 52588 52590
refl 52570
law 52592
subst 52573 52569 52498 52591 52593
addS 52479 52490
law 52595
subst 52496 52570 52499 52594 52596
subst 52496 52499 52475 52568 52597
+ 52481 214
= 52488 52599
= 1 52493
= 52493 1
* 189 4671
* 548 52469
* 52603 52604
* 555 52461
* 1 52606
= 52607 52486
* 319 19602
= 1 52609
= 52609 1
* 319 2435
* 597 35257
= 52613 607
refl 52612
law 52615
subst 52614 2435 548 5750 52616
+ 32326 4941
+ 16587 52618
+ 5 52619
= 1 52613
= 52613 1
+ 5 16587
* 6126 52623
* 6223 19626
= 52625 1
+ 52623 52618
+ 19626 1
+ 17 16601
= 52628 52629
spec 19889 16587 19890
spec 52630 52618 52631
* 51 52623
* 133 52623
+ 52633 52634
* 51 19626
* 148 19626
+ 52636 52637
= 52638 1
+ 52623 52634
+ 19626 52637
= 52641 52628
= 52637 1
+ 4941 32326
spec 43121 32326 43122
+ 169 32368
* 148 1384
+ 167 52647
= 52648 1
+ 4941 32368
+ 1379 52647
= 52651 19884
= 52647 1
= 38580 70
refl 32373
law 52655
subst 52654 384 1384 19693 52656
* 4941 17
spec 38616 17 38617
* 167 133
= 52660 3632
refl 32381
law 52662
subst 52661 169 4941 33045 52663
= 1 52660
spec 38625 17 38626
subst 52665 32381 32368 52666 52663
subst 52653 32381 52658 52664 52667
subst 52653 52658 32373 52659 52668
subst 52653 32373 32326 52657 52669
refl 52650
law 52671
subst 52652 32368 32326 52670 52672
+ 1 52647
= 52648 52674
refl 52646
law 52676
subst 52675 169 4941 33045 52677
subst 52649 52650 52644 52673 52678
* 148 25
+ 167 1153
= 52680 52681
spec 14803 5 14804
spec 52682 16587 52683
subst 52643 52646 52644 52679 52684
subst 52643 52644 52618 52645 52685
refl 52640
law 52687
subst 52642 52634 52618 52686 52688
+ 1 52637
= 52638 52690
= 52636 1
* 51 16587
+ 2416 52693
+ 5611 51458
= 52695 1
+ 5 52693
+ 17 51458
= 52698 25
spec 56 16587 5750
refl 52697
law 52701
subst 52699 52693 16587 52700 52702
+ 1 51458
= 52695 52704
refl 52694
law 52706
subst 52705 2416 5 27253 52707
subst 52696 52697 52623 52703 52708
spec 51478 16587 51479
subst 52692 52694 52623 52709 52710
refl 52635
law 52712
subst 52691 52633 52623 52711 52713
subst 52639 52640 52627 52689 52714
spec 43278 52623 43279
subst 52626 52635 52627 52715 52716
subst 52626 52627 52620 52632 52717
* 6126 2435
* 6223 35257
= 52720 43276
= 35257 1
* 7991 5
= 44159 1
+ 2416 69
= 44162 1
+ 5 69
= 44165 25
refl 52727
law 52729
subst 52728 69 16587 18638 52730
= 44162 52247
refl 52725
law 52733
subst 52732 2416 5 27253 52734
subst 52726 52727 52623 52731 52735
= 51548 51551
spec 6190 17 6191
spec 52737 5 52738
subst 52724 52725 52623 52736 52739
= 35257 2388
refl 2435
law 52742
subst 52741 189 7991 8173 52743
subst 52722 52723 52623 52740 52744
refl 52719
law 52746
subst 52721 2435 52623 52745 52747
* 1 35257
= 52613 52749
subst 52750 319 6126 6253 52616
subst 52622 52719 52624 52748 52751
subst 52622 52624 52620 52718 52752
subst 52621 52612 52620 52753 52616
* 7991 19880
* 6126 19882
= 52756 1
+ 16587 32326
+ 19880 52758
+ 1384 38576
+ 19882 52760
= 52761 1
+ 4941 52758
+ 5 52763
+ 1379 52760
+ 17 52765
= 52766 25
= 52765 1
+ 16587 52644
+ 1379 38576
+ 1384 52770
= 52771 16601
refl 52769
law 52773
subst 52772 52644 52618 52645 52774
+ 1379 16601
+ 1384 19884
= 52776 52777
+ 3522 8
+ 3522 1
+ 5 52780
= 52779 52781
all 52782
spec 34 4941 5750
spec 52783 16587 52784
spec 52778 32326 52785
subst 52768 52769 52619 52775 52786
refl 52764
law 52788
subst 52767 52763 52619 52787 52789
spec 19886 52758 19891
subst 52762 52764 52620 52790 52791
* 51 19880
* 17 19880
+ 52793 52794
* 51 19882
* 133 19882
+ 52796 52797
= 52798 1
+ 19880 52794
+ 19882 52797
= 52801 19883
= 52797 1
+ 69 52316
* 133 1379
+ 384 52805
= 52806 1
+ 16587 52316
+ 1384 52805
= 52809 16601
= 52805 1
* 16587 133
spec 18625 133 18631
= 38573 6195
refl 52326
law 52815
subst 52814 69 16587 18638 52816
= 1 38573
spec 18644 133 18650
subst 52818 52326 52316 52819 52816
subst 52811 52326 52812 52817 52820
subst 52811 52812 32326 52813 52821
refl 52808
law 52823
subst 52810 52316 32326 52822 52824
+ 1 52805
= 52806 52826
refl 52804
law 52828
subst 52827 69 16587 18638 52829
subst 52807 52808 52758 52825 52830
* 133 25
+ 384 274
= 52832 52833
spec 19176 5 19177
spec 52834 4941 52835
subst 52803 52804 52758 52831 52836
refl 52800
law 52838
subst 52802 52794 52758 52837 52839
+ 1 52797
= 52798 52841
= 52796 1
+ 2416 52038
* 51 1379
+ 5611 52845
= 52846 1
+ 5 52038
+ 17 52845
= 52849 25
spec 56 4941 5750
refl 52848
law 52852
subst 52850 52038 4941 52851 52853
+ 1 52845
= 52846 52855
refl 52844
law 52857
subst 52856 2416 5 27253 52858
subst 52847 52848 19880 52854 52859
spec 51478 4941 51479
subst 52843 52844 19880 52860 52861
refl 52795
law 52863
subst 52842 52793 19880 52862 52864
subst 52799 52800 52759 52840 52865
spec 52737 19880 52738
subst 52757 52795 52759 52866 52867
subst 52757 52759 52620 52792 52868
* 7991 4671
* 6126 19602
= 52871 51548
refl 52870
law 52873
subst 52872 4671 19880 43286 52874
* 1 19602
= 52609 52876
refl 52603
law 52878
subst 52877 189 7991 8173 52879
subst 52611 52870 52755 52875 52880
subst 52611 52755 52620 52869 52881
subst 52611 52620 52612 52754 52882
subst 52611 52612 805 52617 52883
subst 52610 52603 805 52884 52879
* 8739 1
= 52886 52486
= 1 52606
= 52606 1
* 548 319
* 52890 805
* 555 597
* 52892 8739
* 1 8739
= 52893 52894
spec 17775 319 17776
refl 52891
law 52897
subst 52895 52890 805 52896 52898
= 1 52893
* 52892 1
* 555 607
= 52901 52902
spec 21983 319 21984
spec 52903 805 52904
subst 52900 52891 52604 52905 52898
subst 52889 52891 52437 52899 52906
refl 52604
law 52908
subst 52888 52604 52437 52907 52909
refl 52438
law 52911
subst 52887 52437 52604 52910 52912
subst 52608 805 52603 52885 52913
* 19602 1
* 1530 52915
* 52609 17773
= 52916 52917
* 35545 59
* 604 20284
= 52919 52920
all 52921
* 25940 59
* 2624 70
= 52923 52924
all 52925
all 52926
spec 390 189 5750
spec 52927 548 52928
spec 52922 4671 52929
spec 52918 52469 52930
subst 52602 52605 52438 52914 52931
refl 52490
law 52933
subst 52601 52490 52438 52932 52934
refl 52484
law 52936
subst 52600 52438 52490 52935 52937
subst 52489 52492 52475 52598 52938
+ 52481 1
= 52482 52940
refl 52480
law 52942
subst 52941 52436 52439 5750 52943
subst 52483 52484 52475 52939 52944
+ 52462 1
* 8740 52946
+ 52481 52576
= 52947 52948
* 2252 8
+ 52452 52582
= 52950 52951
all 52952
spec 74 806 5750
spec 52953 52470 52954
spec 52949 1 52955
subst 52478 52480 52475 52945 52956
mp 52476 52477 52957
intro 52958
mp 52468 52472 52959
intro 52960
mp 52460 5750 52961
intro 52962
gen 52963
mp 52442 52451 52964
intro 52965
dne 52966
mp 52435 5750 52967
intro 52968
gen 52969
mp 52384 52426 52970
intro 52971
dne 52972
mp 52381 5750 52973
intro 52974
gen 52975
mp 414 5750 52976
intro 52977
dne 52978
intro 52979
intro 52980
intro 52981
intro 52982
gen 52983
gen 52984
gen 52985
gen 52986
mp 437 52371 52987
intro 52988
* 1243 69
= 52990 1
* 133 83
* 148 37489
= 52993 1
* 133 23686
* 167 169
= 1 52996
spec 38625 70 38626
refl 386
law 52999
subst 52997 386 52995 52998 53000
= 52993 1153
= 37489 1
* 17 169
= 1 53004
= 53004 1
= 53004 70
refl 23686
law 53008
subst 53007 70 2388 19151 53009
subst 53006 52314 32324 52335 53010
subst 53005 23686 32324 53011 53009
subst 37490 59 64 23693 37492
subst 53003 32366 32324 32391 53013
subst 53003 32324 23686 53012 53014
refl 52992
law 53016
subst 53002 83 23686 53015 53017
subst 52994 52995 386 53001 53018
spec 51404 59 51405
subst 52991 52992 386 53019 53020
gen 53021
gen 53022
gen 53023
gen 53024
mp 391 52989 53025
intro 53026
* 17 1736
s 53028
= 2651 53029
imp 53030 89
all 53031
imp 53032 89
s 59
* 6 53034
= 53035 377
spec 53031 53034 5750
s 64
* 214 53038
* 1 32088
s 53040
= 53039 53041
* 6 5
s 53043
* 30451 53044
= 53045 1
+ 32088 53040
+ 32088 53047
+ 32088 53048
+ 1 53049
+ 1 53050
+ 1 53051
+ 51 53052
+ 51 53053
* 214 42697
s 53055
* 6 1615
s 53057
= 1 53058
= 53058 1
+ 53053 51
+ 375 376
+ 375 53062
+ 375 53063
+ 5 53064
+ 5 53065
+ 5 53066
+ 51 53067
+ 53068 51
= 53069 1
+ 53052 51
+ 51 53071
+ 53067 51
+ 51 53073
= 53074 252
= 53073 1
+ 51 53051
+ 1 53077
spec 19728 53051 19730
+ 53051 51
+ 1 53080
+ 53066 51
+ 5 53082
= 53083 8
= 53082 1
+ 51 53050
+ 1 53086
spec 19728 53050 19730
+ 53050 51
+ 1 53089
+ 53065 51
+ 5 53091
= 53092 8
= 53091 1
+ 51 53049
+ 1 53095
spec 19728 53049 19730
+ 53049 51
+ 1 53098
+ 53064 51
+ 5 53100
= 53101 8
= 53100 1
+ 51 53048
+ 32088 53104
+ 375 252
= 53106 43635
spec 43626 51 43627
spec 53107 53048 53108
+ 53048 51
+ 32088 53110
+ 53063 51
+ 375 53112
= 53113 1621
= 53112 1
+ 51 53047
+ 32088 53116
spec 53107 53047 53108
+ 53047 51
+ 32088 53119
+ 53062 51
+ 375 53121
= 53122 1621
= 53121 1
+ 51 53040
+ 32088 53125
spec 53107 53040 53108
+ 53040 51
+ 32088 53128
+ 376 51
+ 375 53130
= 53131 1621
+ 376 1
+ 1 376
= 53133 53134
spec 15 53040 5750
spec 53135 51 53136
refl 53129
law 53138
subst 53132 53128 53125 53137 53139
+ 53062 1
+ 375 53133
= 53141 53142
+ 1736 5
+ 53144 1
= 53145 43623
all 53146
spec 23 32088 5750
spec 53147 53040 53148
spec 53143 51 53149
subst 53124 53129 53126 53140 53150
subst 53124 53126 53116 53127 53151
refl 53120
law 53153
subst 53123 53119 53116 53152 53154
+ 53063 1
+ 375 53141
= 53156 53157
spec 53147 53047 53148
spec 53158 51 53159
subst 53115 53120 53117 53155 53160
subst 53115 53117 53104 53118 53161
refl 53111
law 53163
subst 53114 53110 53104 53162 53164
+ 53064 1
+ 375 53156
= 53166 53167
spec 53147 53048 53148
spec 53168 51 53169
subst 53103 53111 53105 53165 53170
subst 53103 53105 53095 53109 53171
refl 53099
law 53173
subst 53102 53098 53095 53172 53174
+ 53065 1
+ 5 53166
= 53176 53177
spec 22 53049 19740
spec 53178 51 53179
subst 53094 53099 53096 53175 53180
subst 53094 53096 53086 53097 53181
refl 53090
law 53183
subst 53093 53089 53086 53182 53184
+ 53066 1
+ 5 53176
= 53186 53187
spec 22 53050 19740
spec 53188 51 53189
subst 53085 53090 53087 53185 53190
subst 53085 53087 53077 53088 53191
refl 53081
law 53193
subst 53084 53080 53077 53192 53194
+ 53067 1
+ 5 53186
= 53196 53197
spec 22 53051 19740
spec 53198 51 53199
subst 53076 53081 53078 53195 53200
subst 53076 53078 53053 53079 53201
refl 53072
law 53203
subst 53075 53071 53053 53202 53204
+ 53068 1
+ 51 53196
= 53206 53207
spec 6229 53052 6230
spec 53208 51 53209
subst 53070 53072 53054 53205 53210
s 53053
= 1 53069
+ 53053 0
s 53214
+ 53068 0
s 53216
= 53217 214
add0 53053
law 53219
refl 53215
law 53221
subst 53218 53214 53053 53220 53222
addS 53053 0
law 53224
subst 53070 53215 53212 53223 53225
refl 53061
law 53227
subst 53213 53061 53212 53226 53228
= 53058 214
= 53057 1
* 252 43532
+ 5 375
+ 5 53233
+ 51 53234
* 6186 53235
= 53236 1
+ 1 53048
+ 43532 53238
+ 5 53063
+ 53235 53240
= 53241 1
+ 43531 53238
+ 51 53243
+ 53234 53240
+ 51 53245
= 53246 252
= 53245 1
+ 43530 53238
+ 1 53249
+ 53233 53240
+ 5 53251
= 53252 8
= 53251 1
+ 32088 53238
+ 1 53255
+ 375 53240
+ 5 53257
= 53258 8
spec 43622 53048 43628
refl 53256
law 53261
subst 53259 53255 53050 53260 53262
+ 53233 1
= 53264 43621
spec 22 32088 19740
spec 53265 53238 53266
subst 53254 53256 53051 53263 53267
refl 53250
law 53269
subst 53253 53249 53051 53268 53270
+ 53234 1
+ 5 53264
= 53272 53273
spec 22 43530 19740
spec 53274 53238 53275
subst 53248 53250 53052 53271 53276
refl 53244
law 53278
subst 53247 53243 53052 53277 53279
+ 53235 1
+ 51 53272
= 53281 53282
spec 6229 43531 6230
spec 53283 53238 53284
subst 53242 53244 53053 53280 53285
* 51 43532
* 1 43532
+ 53287 53288
* 51 53235
* 5 53235
+ 53290 53291
= 53292 1
+ 43532 53288
+ 53235 53291
= 53295 53281
= 53291 1
* 1 43531
+ 52 53298
* 5 53234
+ 4973 53300
= 53301 1
+ 1 53298
+ 5 53300
= 53304 8
= 53300 1
* 1 43530
+ 32088 53307
* 5 53233
+ 375 53309
= 53310 1621
* 5 8
+ 375 59
= 53312 53313
spec 73 1 19196
spec 53314 32088 53315
refl 53308
law 53317
subst 53311 53307 53047 53316 53318
spec 53314 43530 53315
subst 53306 53308 53048 53319 53320
refl 53303
law 53322
subst 53305 53298 53048 53321 53323
+ 1 53300
= 53301 53325
refl 53299
law 53327
subst 53326 52 1 8535 53328
subst 53302 53303 53238 53324 53329
spec 19195 43531 19197
subst 53297 53299 53238 53330 53331
refl 53294
law 53333
subst 53296 53288 53238 53332 53334
+ 1 53291
= 53292 53336
= 53290 1
* 51 43531
+ 1601 53339
* 51 53234
+ 1601 53341
= 53342 1
+ 51 53339
+ 51 53341
= 53345 252
= 53341 1
* 51 43530
+ 55 53348
* 51 53233
+ 2416 53350
= 53351 1
+ 1 53348
+ 5 53350
= 53354 8
= 53350 1
* 51 32088
+ 55 53357
* 51 375
+ 2416 53359
= 53360 1
+ 1 53357
+ 5 53359
= 53363 8
spec 56 32088 5750
refl 53362
law 53366
subst 53364 53357 32088 53365 53367
+ 1 53359
= 53360 53369
refl 53358
law 53371
subst 53370 55 1 11950 53372
subst 53361 53362 43530 53368 53373
spec 8136 1 8137
spec 8135 32088 53375
subst 53356 53358 43530 53374 53376
refl 53353
law 53378
subst 53355 53348 43530 53377 53379
+ 1 53350
= 53351 53381
refl 53349
law 53383
subst 53382 55 1 11950 53384
subst 53352 53353 43531 53380 53385
spec 8135 43530 53375
subst 53347 53349 43531 53386 53387
refl 53344
law 53389
subst 53346 53339 43531 53388 53390
+ 1 53341
= 53342 53392
refl 53340
law 53394
subst 53393 1601 51 8125 53395
subst 53343 53344 43532 53391 53396
spec 8132 43531 8138
subst 53338 53340 43532 53397 53398
refl 53289
law 53400
subst 53337 53287 43532 53399 53401
subst 53293 53294 53239 53335 53402
spec 6189 43532 43580
subst 53237 53289 53239 53403 53404
subst 53237 53239 53053 53286 53405
* 252 42697
* 6186 1615
= 53408 6187
refl 53407
law 53410
subst 53409 42697 43532 43596 53411
* 1 1615
= 53057 53413
refl 53055
law 53415
subst 53414 214 252 41960 53416
subst 53231 53407 53232 53412 53417
subst 53231 53232 53053 53406 53418
refl 53056
law 53420
subst 53230 53055 53053 53419 53421
subst 53060 53212 53061 53229 53422
subst 53060 53061 53054 53211 53423
subst 53059 53056 53054 53424 53421
+ 51 43530
* 8614 53426
+ 51 6186
+ 51 53233
* 53428 53429
= 53430 1
+ 1 53238
+ 51 53432
+ 53426 53433
+ 5 53240
+ 51 53435
+ 53429 53436
= 53437 1
+ 43530 53433
+ 51 53439
+ 53233 53436
+ 51 53441
= 53442 252
= 53441 1
+ 32088 53433
+ 1 53445
+ 375 53436
+ 5 53447
= 53448 8
= 53447 1
+ 32088 53432
+ 51 53451
+ 375 53435
+ 51 53453
= 53454 252
= 53453 1
spec 43622 53238 43628
subst 53456 53256 53051 53263 53457
refl 53452
law 53459
subst 53455 53451 53051 53458 53460
spec 53107 53432 53108
subst 53450 53452 53077 53461 53462
refl 53446
law 53464
subst 53449 53445 53077 53463 53465
spec 53265 53433 53266
subst 53444 53446 53078 53466 53467
subst 53444 53078 53053 53079 53468
refl 53440
law 53470
subst 53443 53439 53053 53469 53471
+ 53429 1
+ 51 53264
= 53473 53474
spec 6229 43530 6230
spec 53475 53433 53476
subst 53438 53440 53054 53472 53477
* 51 53426
* 252 53426
+ 53479 53480
* 51 53429
* 6186 53429
+ 53482 53483
= 53484 1
+ 53426 53480
+ 53429 53483
= 53487 53473
= 53483 1
+ 1 53047
+ 53426 53490
+ 5 53062
+ 53429 53492
= 53493 1
+ 43530 53490
+ 51 53495
+ 53233 53492
+ 51 53497
= 53498 252
= 53497 1
+ 32088 53490
+ 1 53501
+ 375 53492
+ 5 53503
= 53504 8
spec 43622 53047 43628
refl 53502
law 53507
subst 53505 53501 53238 53506 53508
spec 53265 53490 53266
subst 53500 53502 53432 53509 53510
refl 53496
law 53512
subst 53499 53495 53432 53511 53513
spec 53475 53490 53476
subst 53494 53496 53433 53514 53515
* 1 53426
+ 53479 53517
* 5 53429
+ 53482 53519
= 53520 1
+ 53426 53517
+ 53429 53519
= 53523 53473
= 53519 1
+ 52 53307
+ 4973 53309
= 53527 1
+ 1 53307
+ 5 53309
= 53530 8
refl 53529
law 53532
subst 53531 53307 53047 53316 53533
+ 1 53309
= 53527 53535
refl 53526
law 53537
subst 53536 52 1 8535 53538
subst 53528 53529 53490 53534 53539
spec 19195 43530 19197
subst 53525 53526 53490 53540 53541
refl 53522
law 53543
subst 53524 53517 53490 53542 53544
+ 1 53519
= 53520 53546
= 53482 1
+ 1601 53348
+ 1601 53350
= 53550 1
+ 51 53348
+ 51 53350
= 53553 252
refl 53552
law 53555
subst 53554 53348 43530 53377 53556
= 53550 53381
refl 53549
law 53559
subst 53558 1601 51 8125 53560
subst 53551 53552 53426 53557 53561
spec 8132 43530 8138
subst 53548 53549 53426 53562 53563
refl 53518
law 53565
subst 53547 53479 53426 53564 53566
subst 53521 53522 53491 53545 53567
spec 6189 53426 43580
subst 53489 53518 53491 53568 53569
subst 53489 53491 53433 53516 53570
refl 53486
law 53572
subst 53488 53480 53433 53571 53573
+ 1 53483
= 53484 53575
refl 53481
law 53577
subst 53576 53479 53426 53564 53578
subst 53485 53486 53434 53574 53579
* 53428 1
+ 55 6187
= 53581 53582
spec 6190 252 6191
spec 53583 53426 53584
subst 53431 53481 53434 53580 53585
subst 53431 53434 53054 53478 53586
* 214 1
s 53588
* 8614 53589
* 53428 53044
= 53591 53581
= 53044 1
+ 43530 51
+ 53233 51
= 53595 1
+ 1 43598
spec 19728 32088 19730
+ 1 43643
+ 5 43645
= 53600 8
refl 53599
law 53602
subst 53601 43643 43598 43644 53603
spec 53265 51 53266
subst 53596 53599 53597 53604 53605
subst 53596 53597 53426 53598 53606
s 43530
= 1 53595
+ 43530 0
s 53610
+ 53233 0
s 53612
= 53613 214
add0 43530
law 53615
refl 53611
law 53617
subst 53614 53610 43530 53616 53618
addS 43530 0
law 53620
subst 53596 53611 53608 53619 53621
refl 53594
law 53623
subst 53609 53594 53608 53622 53624
= 53044 214
= 53043 1
* 252 1
* 6186 5
= 53629 1
+ 55 32088
+ 2416 375
= 53632 43550
refl 53631
law 53634
subst 53633 55 1 11950 53635
spec 6189 1 43580
subst 53630 53631 43530 53636 53637
= 53043 64
refl 53588
law 53640
subst 53639 214 252 41960 53641
subst 53627 53628 43530 53638 53642
refl 53589
law 53644
subst 53626 53588 43530 53643 53645
subst 53593 53608 53594 53625 53646
subst 53593 53594 53426 53607 53647
refl 53590
law 53649
subst 53592 53589 53426 53648 53650
* 1 53044
= 53045 53652
s 214
= 30451 1
+ 252 51
+ 6186 51
= 53657 1
+ 51 6160
+ 51 33948
= 53660 252
refl 53659
law 53662
subst 53661 6160 252 41946 53663
spec 6228 51 41939
subst 53658 53659 8614 53664 53665
s 252
= 1 53657
+ 252 0
s 53669
+ 6186 0
s 53671
= 53672 214
add0 252
law 53674
refl 53670
law 53676
subst 53673 53669 252 53675 53677
addS 252 0
law 53679
subst 53658 53670 53667 53678 53680
refl 53656
law 53682
subst 53668 53656 53667 53681 53683
= 30451 214
refl 53654
law 53686
subst 53685 214 252 41960 53687
subst 53655 53667 53656 53684 53688
subst 53655 53656 8614 53666 53689
* 53654 53589
refl 53691
law 53692
subst 53653 53654 8614 53690 53693
subst 53046 53590 53427 53651 53694
subst 53046 53427 53054 53587 53695
subst 53046 53054 53056 53425 53696
subst 53042 214 5 47319 53697
mp 53036 53037 53698
intro 53699
mp 53033 5750 53700
intro 53701
gen 53702
mp 217 38770 53703
intro 53704
dne 53705
intro 53706
gen 53707
mp 383 53027 53708
intro 53709
mp 213 23914 45836
intro 53711
gen 53712
mp 374 53710 53713
intro 53714
imp 352 89
all 53716
= 49063 17
imp 53718 89
all 53719
imp 53720 89
imp 53721 89
imp 652 53722
imp 53723 89
imp 53724 89
all 53725
imp 53726 89
* 214 5
spec 336 53728 5750
spec 53727 17 53729
imp 660 89
all 53731
imp 53732 89
spec 53731 1 5750
imp 49070 660
* 417 1
+ 53736 5
= 53737 548
imp 53738 89
all 53739
imp 53740 89
imp 53741 89
imp 869 53742
imp 53743 89
imp 53744 878
all 53745
= 345 555
imp 53747 89
all 53748
imp 53749 89
imp 53750 89
imp 343 53751
imp 53752 89
= 555 354
imp 53754 89
all 53755
imp 53756 89
imp 53757 89
imp 343 53758
imp 53759 89
imp 53753 53760
all 53761
all 53762
spec 365 133 5750
spec 53763 17 53764
spec 53746 5 53765
spec 53735 1 53766
mp 352 53767 5750
mp 361 53734 53768
intro 53769
mp 53733 5750 53770
intro 53771
gen 53772
mp 53717 53730 53773
intro 53774
dne 53775
gen 53776
gen 53777
gen 53778
mp 372 53715 53779
intro 53780
mp 351 5750 49189
intro 53782
dne 53783
mp 343 5750 53784
mp 349 5750 5750
intro 53786
intro 53787
mp 351 5750 53788
intro 53789
dne 53790
spec 500 1 5750
= 1 49202
subst 53793 345 148 5750 49210
subst 6017 345 354 49211 53794
mp 355 53792 53795
intro 53796
mp 502 5750 53797
intro 53798
gen 53799
mp 348 53791 53800
intro 53801
dne 53802
mp 358 53785 53803
intro 53804
intro 53805
gen 53806
gen 53807
gen 53808
gen 53809
mp 366 53781 53810
intro 53811
= 325 189
imp 53813 89
all 53814
imp 53815 89
imp 53816 89
imp 323 53817
imp 53818 89
imp 53819 89
all 53820
imp 53821 89
imp 335 53822
all 53823
= 47320 0
imp 53825 89
all 53826
imp 53827 89
imp 53828 89
imp 5770 53829
imp 53830 89
imp 53831 89
all 53832
imp 53833 89
ind 335
+ 58 0
= 53836 0
imp 53837 89
all 53838
imp 53839 89
imp 53840 89
imp 256 53841
imp 53842 89
spec 53832 0 5750
mp 256 5750 52386
* 214 0
+ 53846 0
= 53847 0
spec 53838 0 5750
* 6 0
+ 53850 0
= 53851 1
mul0 214
law 53853
add0 53846
law 53855
subst 53852 53846 0 53854 53856
mp 53848 53849 53857
intro 53858
mp 53840 53845 53859
intro 53860
mp 53843 53844 53861
intro 53862
mp 53834 53835 53863
+ 607 5
= 53865 319
imp 53866 89
all 53867
imp 53868 89
imp 53869 89
imp 24757 53870
imp 53871 89
imp 53872 89
all 53873
imp 53874 89
mp 329 5750 5750
intro 53876
intro 53877
mp 331 5750 53878
intro 53879
dne 53880
+ 25391 5
= 53882 597
imp 53883 89
all 53884
imp 53885 89
imp 53886 89
imp 47346 53887
imp 53888 89
imp 53889 89
all 53890
imp 53891 89
= 6 319
imp 53893 89
= 24269 597
imp 53895 89
all 53896
imp 53897 89
+ 607 189
= 53899 319
imp 53900 89
all 53901
imp 53902 89
imp 53903 89
imp 53898 53904
imp 53905 89
spec 53890 6 5750
imp 33947 89
imp 53908 24332
imp 5797 53909
spec 231 6 5750
spec 53910 319 53911
mp 48553 53912 5750
mp 53894 53913 5750
mp 53898 5750 53914
+ 324 6
= 53916 189
spec 53901 1 5750
+ 604 189
= 53919 1
s 325
s 49232
= 53922 214
refl 53921
law 53924
subst 53923 325 17 5750 53925
addS 324 5
law 53927
subst 53920 53921 189 53926 53928
mp 53917 53918 53929
intro 53930
mp 53903 53915 53931
intro 53932
mp 53906 53907 53933
intro 53934
mp 53892 5750 53935
intro 53936
+ 607 0
= 53938 319
imp 53939 89
all 53940
imp 53941 89
imp 53942 89
imp 7293 53943
imp 53944 89
spec 53890 0 5750
mp 7293 5750 7614
* 319 214
+ 53948 0
= 53949 189
spec 53940 214 5750
+ 49620 0
= 53952 1
+ 324 319
= 49467 1
+ 64 1
+ 64 189
= 53956 53957
= 1 189
refl 6
law 53960
subst 53959 6 319 5750 53961
subst 1480 319 6 53962 13016
+ 58 6
refl 53964
law 53965
subst 53958 6 319 53963 53966
subst 53955 53916 189 53929 53967
mulS 319 1
law 53969
add0 53948
law 53971
subst 53953 53948 53954 53970 53972
subst 53953 53954 189 53968 53973
mp 53950 53951 53974
intro 53975
mp 53942 53947 53976
intro 53977
mp 53945 53946 53978
intro 53979
mp 53892 5750 53980
intro 53981
mp 53894 53937 53982
intro 53983
dne 53984
mp 53892 5750 53985
intro 53986
gen 53987
mp 328 53881 53988
intro 53989
dne 53990
intro 53991
mp 331 5750 49359
intro 53993
dne 53994
mp 323 53992 53995
mp 53875 5750 53996
intro 53997
gen 53998
mp 334 5750 53999
intro 54000
dne 54001
intro 54002
gen 54003
mp 53824 53864 54004
gen 54005
mp 337 53812 54006
intro 54007
imp 265 37684
all 54009
imp 54010 308
imp 54011 89
imp 54012 89
imp 265 54013
imp 54014 89
imp 54015 89
all 54016
imp 54017 89
imp 316 54018
all 54019
imp 265 37699
all 54021
imp 54022 221
imp 54023 89
imp 54024 89
imp 265 54025
imp 54026 89
imp 54027 89
all 54028
imp 54029 89
ind 316
= 59 189
imp 54032 89
all 54033
imp 54034 89
imp 1004 54035
imp 265 54036
all 54037
imp 123 89
imp 54038 54039
imp 54040 89
imp 54041 89
imp 256 54042
imp 54043 89
spec 54028 214 5750
= 252 0
imp 54046 89
all 54047
imp 54048 89
spec 202 0 5750
spec 33354 1 33355
spec 33353 0 54051
mp 265 54052 5750
mp 1004 54053 5750
mp 54049 54050 54054
intro 54055
dne 54056
intro 54057
intro 54058
gen 54059
mp 54038 5750 54060
mp 123 54061 37366
intro 54062
mp 54041 53845 54063
intro 54064
mp 54044 54045 54065
intro 54066
mp 54030 54031 54067
imp 265 1500
all 54069
imp 54070 18176
imp 54071 89
imp 54072 89
imp 265 54073
imp 54074 89
imp 54075 89
all 54076
imp 54077 89
= 252 772
imp 54079 89
all 54080
imp 54081 89
= 59 1487
imp 54083 89
all 54084
imp 54085 89
imp 24337 54086
imp 265 54087
all 54088
= 134 772
imp 54090 89
all 54091
imp 54092 89
imp 54093 89
imp 54089 54094
imp 54095 89
imp 54096 89
imp 54082 54097
imp 54098 89
spec 54076 43590 5750
spec 271 6 15328
mp 265 54101 5750
spec 256 5 5750
mp 45855 54102 54103
mp 54082 5750 54104
imp 53959 89
spec 44333 189 44334
imp 265 1468
spec 54108 1 5750
mp 265 54109 5750
spec 287 17 39004
spec 230 189 39010
mp 24337 54112 5750
mp 54106 54113 5750
mp 323 54111 54114
mp 300 54110 54115
mp 304 54107 54116
mp 54086 5750 54117
intro 54118
= 64 772
spec 54084 5 5750
= 2388 1487
subst 776 1 189 5750 9621
= 324 8177
spec 66 189 5750
spec 54124 5 54125
subst 54122 189 1 54123 54126
mp 54120 54121 54127
intro 54128
mp 54086 5750 54129
intro 54130
mp 54106 54119 54131
intro 54132
dne 54133
intro 54134
intro 54135
gen 54136
mp 54089 5750 54137
= 8 772
imp 54139 89
all 54140
imp 54141 89
spec 13213 43590 15970
mp 142 54143 5750
spec 295 1 5750
spec 294 6 54145
mp 45855 54146 54103
mp 54142 54144 54147
mp 54093 54138 54148
intro 54149
mp 54096 54105 54150
intro 54151
mp 54099 54100 54152
intro 54153
intro 54154
mp 142 5750 5750
intro 54156
intro 54157
mp 309 5750 54158
intro 54159
dne 54160
mp 142 54155 54161
intro 54162
mp 307 5750 5750
intro 54164
intro 54165
mp 309 5750 54166
intro 54167
dne 54168
mp 307 54163 54169
intro 54170
mp 310 5750 5750
intro 54172
intro 54173
mp 312 5750 54174
intro 54175
dne 54176
mp 310 54171 54177
intro 54178
mp 312 5750 48519
intro 54180
dne 54181
mp 265 54179 54182
intro 54183
mp 313 54184 5750
mp 54078 5750 54185
intro 54186
gen 54187
mp 315 5750 54188
intro 54189
dne 54190
intro 54191
gen 54192
mp 54020 54068 54193
gen 54194
mp 318 54008 54195
intro 54196
= 134 8558
imp 54198 89
all 54199
imp 54200 89
imp 8567 142
imp 54201 54202
spec 13214 4973 13215
spec 54203 59 54204
= 5 4973
spec 16413 4973 16414
= 1 8516
refl 4973
law 54209
subst 54208 4973 5 19911 54210
mp 54206 54207 54211
mp 8520 54205 54212
= 8559 169
imp 54214 89
all 54215
imp 54216 89
imp 265 54217
imp 8587 54218
= 168 1151
imp 54220 89
all 54221
imp 54222 89
imp 129 54223
imp 11306 54224
all 54225
spec 42538 5 42539
spec 54226 51 54227
spec 54219 1 54228
mp 8577 54229 38366
mp 265 54230 5750
mp 8581 54213 54231
intro 54232
gen 54233
gen 54234
mp 296 54197 54235
intro 54236
+ 8003 1
= 54238 33948
imp 54239 89
all 54240
imp 54241 89
= 8017 18
imp 54243 89
all 54244
imp 54245 89
imp 54246 3041
all 54247
spec 187 5 5750
spec 54248 1 54249
spec 185 51 54250
= 190 33948
imp 54252 89
all 54253
imp 54254 89
= 54238 189
imp 54256 89
all 54257
imp 54258 89
+ 6138 1
= 54260 319
imp 54261 89
all 54262
imp 54263 89
= 54260 5
imp 54265 89
all 54266
imp 54267 89
imp 5797 54268
imp 54264 54269
+ 5125 1
= 54271 17
imp 54272 89
all 54273
imp 54274 89
= 54271 5
imp 54276 89
all 54277
imp 54278 89
imp 129 54279
imp 54275 54280
all 54281
spec 146 33948 5750
spec 54282 6 54283
spec 54270 6160 54284
= 33948 6
imp 33953 54268
spec 131 33948 5750
spec 54287 6 54288
subst 53959 6 6186 33965 53961
subst 33953 6186 6 54290 33951
mp 54286 54289 54291
mp 54259 54285 54292
= 7 33948
imp 54294 89
all 54295
imp 54296 89
spec 42379 6160 42380
mp 194 54298 5750
= 214 6160
spec 42990 6160 42991
subst 41947 6160 252 41946 41958
subst 41945 252 6160 54302 41960
mp 54300 54301 54303
mp 54297 54299 54304
mp 54255 54293 54305
mp 54242 54251 54306
intro 54307
gen 54308
gen 54309
mp 289 54237 54310
intro 54311
= 1153 384
imp 54313 89
all 54314
imp 54315 89
* 133 64
= 54317 69
spec 54314 64 5750
= 18658 1
subst 33051 274 17 5750 33053
spec 18647 5 28881
subst 33040 33039 54317 54322 33053
subst 54320 33039 69 54321 54323
mp 54318 54319 54324
intro 54325
mp 54316 5750 54326
intro 54327
gen 54328
mp 277 5750 54329
intro 54330
dne 54331
intro 54332
gen 54333
gen 54334
gen 54335
mp 286 54312 54336
intro 54337
+ 1601 1
= 54339 69
imp 54340 89
all 54341
imp 54342 89
= 54339 5
imp 54344 89
all 54345
imp 54346 89
imp 54347 265
imp 1605 54348
spec 33354 1601 33355
spec 54349 59 54350
= 51 1601
spec 13360 1601 13361
mp 54352 54353 43703
mp 1605 54351 54354
= 54339 169
imp 54356 89
all 54357
imp 54358 89
imp 265 54359
imp 529 54360
= 22666 1151
imp 54362 89
all 54363
imp 54364 89
imp 129 54365
imp 395 54366
all 54367
spec 22674 5 22675
spec 54368 51 54369
spec 54361 1 54370
mp 261 54371 5750
mp 265 54372 5750
mp 54343 54355 54373
intro 54374
intro 54375
gen 54376
gen 54377
mp 273 54338 54378
intro 54379
gen 45861
mp 257 54380 54381
intro 54382
= 242 241
= 241 44746
imp 54385 24377
imp 4132 54386
= 44746 242
imp 54388 1258
imp 3041 54389
all 54390
spec 247 5 5750
spec 54391 17 54392
spec 54387 1 54393
mp 411 54394 18180
* 133 6
= 1 54396
refl 241
law 54398
subst 54397 241 242 5750 54399
mp 54384 54395 54400
subst 986 5 17 54401 8857
mp 37 5750 54402
intro 54403
= 44746 241
imp 54405 24375
imp 153 54406
= 38683 242
imp 54408 40402
imp 3035 54409
all 54410
spec 247 17 5750
spec 54411 5 54412
spec 54407 1 54413
mp 138 54414 5750
mp 243 54415 5750
mp 37 5750 54416
intro 54417
mp 18165 54404 54418
intro 54419
dne 54420
intro 54421
gen 54422
gen 54423
gen 54424
mp 251 54383 54425
intro 54426
= 43590 0
= 148 149
= 1 6239
refl 6237
law 54431
subst 54430 6237 133 6243 54432
subst 54429 0 1 23902 54433
subst 7675 134 17 5750 54434
intro 54435
= 53956 0
= 16588 0
imp 54438 212
spec 239 64 5750
spec 54439 1 54440
+ 16587 5
= 54442 1
mulS 1 5
law 54444
refl 43590
law 54446
subst 773 43590 53956 54445 54447
subst 54443 43590 0 5750 54448
mp 54437 54441 54449
mp 212 54436 54450
intro 54451
+ 54396 43590
+ 54396 0
= 54453 54454
+ 1 772
= 54456 22348
= 772 0
imp 54457 54458
+ 1 1487
= 54460 13
= 1487 5
imp 54461 54462
all 54463
spec 46 43590 5750
spec 54464 0 54465
spec 54459 54396 54466
+ 12349 772
= 54468 1
* 134 6
* 8016 189
= 54471 1
* 17 6
* 133 189
= 54474 1
+ 12349 0
= 1 54476
add0 54396
law 54478
refl 54454
law 54480
subst 54477 54454 54396 54479 54481
= 1 12349
refl 54396
law 54484
subst 54483 54396 54473 5750 54485
subst 54475 54396 54454 54482 54486
= 54471 4672
refl 54470
law 54489
subst 54488 134 17 5750 54490
subst 54472 54473 54454 54487 54491
+ 4941 133
+ 64 54493
+ 1 54494
= 1 54471
* 8006 6186
* 19668 7991
= 54498 1
+ 1 64
+ 54500 54493
+ 52623 1
+ 5 16588
= 54502 54503
spec 22 64 19740
spec 54504 54493 54505
* 1 6186
* 133 6186
+ 54507 54508
* 5 7991
+ 54510 12356
= 54511 1
+ 54500 54508
+ 52623 12356
= 54514 54502
= 12356 1
+ 133 4941
spec 6143 4941 6144
+ 8558 169
= 12362 1
+ 133 169
= 12366 149
refl 54521
law 54523
subst 54522 169 4941 33045 54524
= 12362 43270
refl 54519
law 54527
subst 54526 8558 133 14787 54528
subst 54520 54521 54517 54525 54529
spec 14799 5 14805
subst 54516 54519 54517 54530 54531
subst 54516 54517 54493 54518 54532
refl 54513
law 54534
subst 54515 54508 54493 54533 54535
+ 1 12356
= 54511 54537
= 54510 1
+ 52 64
+ 4973 16587
+ 1 16587
= 54541 54542
refl 54540
law 54544
subst 54543 52 1 8535 54545
spec 19195 5 19197
subst 54539 54540 54500 54546 54547
refl 54509
law 54549
subst 54538 54507 54500 54548 54550
subst 54512 54513 54501 54536 54551
spec 19699 6186 19701
subst 54499 54509 54501 54552 54553
subst 54499 54501 54495 54506 54554
* 8006 6
* 19668 189
= 54557 19697
refl 54556
law 54559
subst 54558 6 6186 33965 54560
subst 54488 134 8006 19764 54490
subst 54472 54556 54497 54561 54562
subst 54472 54497 54495 54555 54563
subst 54496 54470 54495 54564 54490
+ 54493 54500
+ 12352 52623
= 54567 1
+ 64 133
+ 1 54569
+ 4941 54570
+ 16587 148
+ 5 54572
+ 1379 54573
= 54574 1
+ 4941 54569
+ 1 54576
+ 1379 54572
+ 5 54578
= 54579 8
+ 1379 16588
+ 16587 19884
= 54581 54582
spec 52783 64 52784
spec 54583 133 54584
refl 54577
law 54586
subst 54580 54576 54494 54585 54587
spec 52783 1 52784
spec 51971 54569 54589
subst 54575 54577 54495 54588 54590
+ 133 54500
+ 4941 54592
+ 148 52623
+ 1379 54594
= 54595 19884
= 54594 1
+ 133 64
+ 1 54598
+ 148 16587
+ 5 54600
= 54601 8
spec 6143 64 6144
refl 54599
law 54604
subst 54602 54598 54569 54603 54605
spec 7998 64 50610
subst 54597 54599 54570 54606 54607
refl 54593
law 54609
subst 54596 54592 54570 54608 54610
+ 12352 1
+ 1379 149
= 54612 54613
+ 3522 5
+ 54615 1
= 54616 52779
all 54617
spec 23 4941 5750
spec 54618 133 54619
spec 54614 54500 54620
subst 54568 54593 54571 54611 54621
subst 54568 54571 54495 54591 54622
+ 54493 43590
+ 12352 772
= 54625 54612
= 772 1
= 772 59
subst 54628 6 6186 33965 54447
subst 54627 54507 54500 54548 54629
refl 54624
law 54631
subst 54626 43590 54500 54630 54632
= 54468 54456
= 12349 1
= 12349 1153
subst 54636 6 6186 33965 54485
subst 54635 54508 54493 54533 54637
refl 54453
law 54639
subst 54634 54396 54493 54638 54640
subst 54469 54624 54566 54633 54641
subst 54469 54566 54495 54623 54642
subst 54469 54495 54470 54565 54643
subst 54469 54470 54454 54492 54644
mp 54455 54467 54645
mp 54428 54452 54646
mp 24375 5750 54647
intro 54648
gen 54649
mp 137 5750 54650
intro 54651
dne 54652
intro 54653
intro 54654
gen 54655
gen 54656
gen 54657
mp 248 54427 54658
intro 54659
+ 5 214
= 54661 0
= 214 0
imp 54662 54663
imp 238 54664
all 54665
= 22348 0
imp 54667 3728
ind 238
mp 54668 54669 22367
= 9 0
nz 8
law 54672
s 18
= 54674 1
+ 17 6
= 1 54676
addS 5 1
law 54678
refl 54661
law 54680
subst 54677 54661 9 54679 54681
subst 54675 54661 0 5750 54682
mp 54671 54673 54683
intro 54684
dne 54685
intro 54686
intro 54687
gen 54688
mp 54666 54670 54689
gen 54690
mp 240 54660 54691
intro 54692
spec 30438 1 30439
mp 129 54694 5750
mp 208 54695 5750
mp 207 28538 54696
mp 225 54697 5750
mp 24876 28537 54698
intro 54699
dne 54700
intro 54701
intro 54702
gen 54703
gen 54704
mp 236 54693 54705
intro 54706
spec 1677 1 5750
= 24389 1
= 1 154
refl 156
law 54711
subst 54710 156 17 5750 54712
subst 1032 17 156 54713 8852
= 24389 149
+ 133 214
+ 148 6
= 1 54717
= 54717 1
+ 148 6186
= 54720 1
+ 51 8016
= 54722 252
refl 7994
law 54724
subst 54723 134 8006 19764 54725
spec 6130 1 6136
subst 54721 7994 19666 54726 54727
= 54717 149
refl 54716
law 54730
subst 54729 214 252 41960 54731
subst 54719 7993 19666 54728 54732
subst 54718 54716 19666 54733 54731
+ 6223 5
= 54735 1
spec 6225 1 6231
subst 54736 7994 19666 54726 54737
= 24389 13
refl 701
law 54740
subst 54739 319 6126 6253 54741
subst 54709 8101 19666 54738 54742
subst 54709 19666 54716 54734 54743
subst 54715 214 5 47319 54744
subst 54709 156 17 54714 54745
mp 3390 54708 54746
intro 54747
mp 1679 5750 54748
intro 54749
gen 54750
mp 217 23915 54751
intro 54752
dne 54753
mp 3393 5750 54754
intro 54755
= 133 134
subst 54757 0 1 23902 28713
subst 15029 25 5 5750 54758
mp 37 5750 54759
intro 54760
dne 54761
mp 3393 5750 54762
intro 54763
mp 213 54756 54764
intro 54765
dne 54766
mp 3393 5750 54767
intro 54768
gen 54769
mp 128 5750 54770
intro 54771
dne 54772
intro 54773
intro 54774
gen 54775
gen 54776
mp 232 54707 54777
intro 54778
imp 1609 24278
all 54780
imp 227 54781
all 54782
imp 112 89
imp 54784 1004
all 54785
ind 227
mp 112 5750 5805
intro 54788
dne 54789
intro 54790
gen 54791
mp 54786 54787 54792
spec 196 1 5750
spec 195 17 54794
spec 18177 1 5750
imp 671 41892
spec 196 17 5750
spec 54797 1 54798
mp 142 54799 5750
subst 7237 214 5 47319 54800
mp 3393 5750 54801
intro 54802
mp 308 54796 54803
mp 300 54795 54804
subst 1498 214 5 47319 54805
mp 23736 5750 54806
intro 54807
gen 54808
mp 217 23915 54809
intro 54810
dne 54811
mp 24278 5750 54812
intro 54813
spec 112 6 5750
subst 24337 0 1 23902 54815
mp 24278 5750 54816
intro 54817
mp 213 54814 54818
intro 54819
dne 54820
intro 54821
gen 54822
intro 54823
gen 54824
mp 54783 54793 54825
mp 228 54779 54826
intro 54827
imp 54663 89
= 6 214
imp 54830 89
all 54831
imp 54832 89
imp 54829 54833
imp 219 54834
all 54835
imp 3728 89
= 0 214
imp 54838 89
all 54839
imp 54840 89
imp 54837 54841
ind 219
mp 3728 5750 7543
intro 54844
dne 54845
intro 54846
mp 54842 54843 54847
= 214 214
spec 54831 1 5750
refl 214
law 54851
mp 54849 54850 54852
intro 54853
intro 54854
intro 54855
gen 54856
mp 54836 54848 54857
mp 220 54828 54858
intro 54859
spec 130 5 8532
mp 776 54861 40956
mp 225 28539 54862
mp 24876 28537 54863
intro 54864
intro 54865
gen 54866
gen 54867
mp 211 54860 54868
intro 54869
nz 1
law 54871
= 54661 22356
= 41964 22348
= 6 0
imp 54874 54875
+ 1 189
= 54877 13
= 189 5
imp 54878 54879
all 54880
spec 46 214 5750
spec 54881 0 54882
spec 54876 5 54883
= 54676 1
subst 52397 5 22356 41442 5750
+ 17 6186
= 54887 1
spec 33894 1 33899
subst 54888 6227 52394 52404 54889
= 54676 25
subst 54891 214 252 41960 54681
subst 54885 19727 52394 54890 54892
subst 54885 52394 7 52412 54893
subst 54885 7 22356 54886 54894
mp 54873 54884 54895
mp 54663 54872 54896
mp 89 5750 54897
intro 54898
gen 54899
mp 200 5750 54900
intro 54901
dne 54902
intro 54903
gen 54904
mp 203 54870 54905
intro 54906
spec 42375 1 5750
+ 319 5
= 54909 214
subst 986 5 25 41329 8857
= 54909 1
+ 51 42
s 25
= 1 33884
= 33884 1
+ 42 51
= 33889 1
+ 1 7991
spec 19728 17 19730
+ 1 8003
= 33901 8
refl 54921
law 54923
subst 54922 8003 7991 8009 54924
= 41147 33895
spec 22 17 19740
spec 54926 51 54927
subst 54918 54921 54919 54925 54928
subst 54918 54919 54913 54920 54929
s 42
= 1 33889
+ 42 0
s 54933
= 33916 214
add0 42
law 54936
refl 54934
law 54938
subst 54935 54933 42 54937 54939
addS 42 0
law 54941
subst 54918 54934 54931 54940 54942
refl 54917
law 54944
subst 54932 54917 54931 54943 54945
= 33884 214
refl 54914
law 54948
subst 54947 25 42 41082 54949
subst 54916 54931 54917 54946 54950
subst 54916 54917 54913 54930 54951
subst 54915 54914 54913 54952 54949
+ 6126 5
= 54954 1
= 33939 252
refl 33893
law 54957
subst 54956 25 42 41082 54958
spec 8102 1 8103
subst 54955 33893 54913 54959 54960
= 54909 13
refl 190
law 54963
subst 54962 189 7991 8173 54964
subst 54912 39268 54913 54961 54965
subst 54912 54913 54914 54953 54966
subst 54910 25 5 54911 54967
mp 191 54908 54968
intro 54969
mp 42377 5750 54970
intro 54971
gen 54972
mp 128 5750 54973
intro 54974
dne 54975
intro 54976
gen 54977
gen 54978
mp 197 54907 54979
intro 54980
spec 151 1 5750
+ 134 5
= 54983 18
= 8017 134
= 8016 133
imp 54985 54986
= 14559 8
imp 54988 32712
all 54989
spec 40 134 5750
spec 54990 17 54991
spec 54987 5 54992
+ 8016 17
= 54994 1
+ 1 1897
+ 154 5
= 1 54997
= 54997 1
+ 1849 5
= 55000 1
+ 5 8006
spec 32 133 50472
+ 17 8016
= 55004 25
refl 33895
law 55006
subst 55005 134 8006 19764 55007
spec 33908 1 33909
subst 55001 33895 55002 55008 55009
subst 55001 55002 54996 55003 55010
= 54997 13
refl 180
law 55013
subst 55012 156 1897 33930 55014
subst 54999 41147 54996 55011 55015
subst 54998 180 54996 55016 55014
+ 8006 5
+ 19668 17
= 55019 1
+ 1 156
+ 5 154
= 55022 8
refl 55021
law 55024
subst 55023 156 1897 33930 55025
spec 19739 5 19741
subst 55020 55021 54996 55026 55027
= 54994 42
refl 54983
law 55030
subst 55029 134 8006 19764 55031
subst 54995 55018 54996 55028 55032
subst 54995 54996 180 55017 55033
subst 54995 180 18 5750 55034
mp 54984 54993 55035
mp 135 54982 55036
intro 55037
mp 153 5750 55038
intro 55039
gen 55040
mp 183 5750 55041
intro 55042
dne 55043
intro 55044
gen 55045
gen 55046
gen 55047
mp 188 54981 55048
intro 55049
= 43201 167
imp 55051 89
all 55052
imp 55053 89
= 43213 3694
imp 55055 89
all 55056
imp 55057 89
+ 4941 1153
+ 3694 55059
= 55060 167
spec 55056 55059 5750
+ 1379 64
+ 5208 55063
= 55064 3632
= 1 41262
refl 511
law 55067
subst 55066 511 148 5750 55068
subst 3020 148 511 55069 6507
* 41262 5
+ 1379 55071
+ 5208 55072
* 41262 1
= 55073 55074
subst 19606 134 17 5750 19620
subst 1032 17 134 55076 8852
= 55073 1
+ 4941 3522
+ 10915 55079
+ 64 55080
* 511 134
* 41262 8016
= 1 55083
= 55083 1
* 41060 8006
+ 17 548
* 55087 19668
= 55088 1
+ 64 4941
+ 10915 3522
+ 55090 55091
+ 16587 1379
+ 3558 17977
+ 55093 55094
= 55095 1
+ 4941 55091
+ 64 55097
+ 1379 55094
+ 16587 55099
= 55100 16588
+ 1379 36999
+ 3558 19884
= 55102 55103
spec 52783 10915 52784
spec 55104 3522 55105
refl 55098
law 55107
subst 55101 55097 55080 55106 55108
+ 55093 1
= 55110 54582
spec 28074 4941 28075
spec 55111 55091 55112
subst 55096 55098 55081 55109 55113
* 5 8006
* 400 8006
+ 55115 55116
* 17 19668
* 548 19668
+ 55118 55119
= 55120 1
+ 55090 55116
+ 55093 55119
= 55123 55110
= 55119 1
+ 1120 3694
+ 1976 5208
= 55127 1
+ 10915 3694
+ 3558 5208
= 55130 36999
refl 55129
law 55132
subst 55131 3694 3522 26975 55133
+ 1 5208
= 55127 55135
refl 55126
law 55137
subst 55136 1120 10915 27019 55138
subst 55128 55129 55091 55134 55139
spec 12387 133 37089
subst 55125 55126 55091 55140 55141
refl 55122
law 55143
subst 55124 55116 55091 55142 55144
+ 1 55119
= 55120 55146
= 55118 1
+ 59 4941
+ 69 1379
= 55150 19909
refl 55149
law 55152
subst 55151 59 64 23693 55153
spec 72 133 27607
subst 55148 55149 55090 55154 55155
refl 55117
law 55157
subst 55147 55115 55090 55156 55158
subst 55121 55122 55092 55145 55159
* 55087 1
+ 70 1978
= 55161 55162
spec 19933 400 19934
spec 55163 8006 55164
subst 55089 55117 55092 55160 55165
subst 55089 55092 55081 55114 55166
* 41060 134
* 55087 8016
= 55169 55161
refl 55168
law 55171
subst 55170 134 8006 19764 55172
* 1 8016
= 55083 55174
spec 17574 5 17575
refl 55082
law 55177
subst 55175 511 41060 55176 55178
subst 55085 55168 55086 55173 55179
subst 55085 55086 55081 55167 55180
subst 55084 55082 55081 55181 55178
+ 10915 4941
+ 64 55183
+ 3522 55184
+ 3558 1379
+ 16587 55186
+ 17977 55187
= 55188 1
+ 3522 55183
+ 64 55190
+ 17977 55186
+ 16587 55192
= 55193 16588
= 55192 1
+ 3522 4941
+ 10915 55196
+ 17977 1379
+ 3558 55198
= 55199 36999
+ 17977 1
+ 1 17977
= 55201 55202
spec 15 3522 5750
spec 55203 4941 55204
refl 55197
law 55206
subst 55200 55196 55079 55205 55207
+ 17977 36999
+ 3558 55201
= 55209 55210
+ 20180 8
+ 20180 1
+ 5 55213
= 55212 55214
all 55215
spec 34 3522 5750
spec 55216 10915 55217
spec 55211 4941 55218
subst 55195 55197 55080 55208 55219
refl 55191
law 55221
subst 55194 55190 55080 55220 55222
+ 17977 16588
+ 16587 55201
= 55224 55225
spec 55216 64 55217
spec 55226 55183 55227
subst 55189 55191 55081 55223 55228
* 511 1
+ 4941 55230
+ 3522 55231
+ 17977 55072
= 55233 55201
= 55072 1
+ 64 10915
+ 4941 55236
+ 16587 3558
+ 1379 55238
= 55239 1
+ 4941 10915
+ 64 55241
+ 1379 3558
+ 16587 55243
= 55244 16588
spec 43121 10915 43122
refl 55242
law 55247
subst 55245 55241 55183 55246 55248
spec 54583 10915 54584
subst 55240 55242 55184 55249 55250
= 55072 19884
= 55071 1
* 41060 1
* 55087 5
= 55255 1
+ 59 1120
+ 69 1976
= 55258 1
+ 64 1120
+ 16587 1976
= 55261 16588
refl 55260
law 55263
subst 55262 1120 10915 27019 55264
= 55258 27621
refl 55257
law 55267
subst 55266 59 64 23693 55268
subst 55259 55260 55236 55265 55269
spec 55163 1 55164
subst 55256 55257 55236 55270 55271
= 55071 64
refl 55230
law 55274
subst 55273 511 41060 55176 55275
subst 55253 55254 55236 55272 55276
refl 55231
law 55278
subst 55252 55230 55236 55277 55279
subst 55235 55237 55184 55251 55280
refl 55232
law 55282
subst 55234 55231 55184 55281 55283
+ 1 55072
= 55073 55285
+ 3694 55231
refl 55287
law 55288
subst 55286 3694 3522 26975 55289
subst 55078 55232 55185 55284 55290
subst 55078 55185 55081 55229 55291
subst 55078 55081 55082 55182 55292
subst 55075 134 17 55077 55293
subst 55065 511 148 55070 55294
mp 55061 55062 55295
intro 55296
mp 55058 5750 55297
intro 55298
gen 55299
mp 137 5750 55300
intro 55301
dne 55302
mp 55054 5750 55303
intro 55304
gen 55305
mp 152 5750 55306
intro 55307
dne 55308
intro 55309
intro 55310
gen 55311
gen 55312
gen 55313
gen 55314
mp 179 55050 55315
intro 55316
+ 2317 1
= 55318 154
imp 55319 89
all 55320
imp 55321 89
+ 2323 1
= 55323 2317
imp 55324 89
all 55325
imp 55326 89
+ 2317 8
= 55328 154
spec 55325 8 5750
+ 2323 18
= 55331 8006
= 55331 41263
= 55331 1
+ 5 28942
+ 1 55335
+ 511 134
+ 41262 8016
= 1 55338
= 55338 1
+ 41060 8006
+ 55087 19668
= 55342 1
+ 1 28942
+ 5 55344
spec 32 28942 50472
+ 400 8006
+ 5 55347
+ 548 19668
+ 17 55349
= 55350 25
= 55349 1
+ 1 2317
+ 5 2323
= 55354 8
spec 17574 133 17575
refl 55353
law 55357
subst 55355 2317 28942 55356 55358
spec 25773 1 25774
spec 10872 133 55360
subst 55352 55353 55344 55359 55361
refl 55348
law 55363
subst 55351 55347 55344 55362 55364
+ 55087 1
+ 17 2704
= 55366 55367
spec 19889 400 19890
spec 55368 8006 55369
subst 55343 55348 55345 55365 55370
subst 55343 55345 55336 55346 55371
+ 41060 134
+ 55087 8016
= 55374 55366
refl 55373
law 55376
subst 55375 134 8006 19764 55377
+ 1 8016
= 55338 55379
refl 55337
law 55381
subst 55380 511 41060 55176 55382
subst 55340 55373 55341 55378 55383
subst 55340 55341 55336 55372 55384
subst 55339 55337 55336 55385 55382
+ 28942 13
+ 37094 18168
= 55388 1
+ 1 41060
+ 133 55390
+ 5 55087
+ 148 55392
= 55393 1
+ 133 41060
+ 1 55395
+ 148 55087
+ 5 55397
= 55398 8
+ 148 25
= 55400 33907
spec 6134 5 6135
spec 55401 400 55402
refl 55396
law 55404
subst 55399 55395 55335 55403 55405
spec 7998 41060 50610
subst 55394 55396 55336 55406 55407
+ 400 13
+ 133 55409
+ 548 18168
+ 148 55411
= 55412 149
= 55411 1
+ 1 511
+ 5 41262
= 55416 8
refl 55415
law 55418
subst 55417 511 41060 55176 55419
spec 10872 5 55360
subst 55414 55415 55390 55420 55421
refl 55410
law 55423
subst 55413 55409 55390 55422 55424
+ 37094 1
+ 148 2704
= 55426 55427
spec 6154 400 6155
spec 55428 13 55429
subst 55389 55410 55391 55425 55430
subst 55389 55391 55336 55408 55431
+ 28942 8
+ 37094 18
= 55434 55426
refl 55433
law 55436
subst 55435 8 13 46880 55437
+ 1 18
= 55331 55439
refl 55328
law 55441
subst 55440 2317 28942 55356 55442
subst 55334 55433 55387 55438 55443
subst 55334 55387 55336 55432 55444
subst 55334 55336 55337 55386 55445
subst 55333 134 17 55077 55446
subst 55332 511 148 55070 55447
mp 55329 55330 55448
intro 55449
mp 55327 5750 55450
intro 55451
gen 55452
mp 137 5750 55453
intro 55454
dne 55455
mp 55322 5750 55456
intro 55457
gen 55458
mp 152 5750 55459
intro 55460
dne 55461
intro 55462
intro 55463
gen 55464
gen 55465
gen 55466
gen 55467
mp 166 55317 55468
intro 55469
= 7996 17
spec 14555 8 5750
+ 400 18
= 55473 1
= 55473 13
= 1 14558
subst 55476 8016 133 5750 48225
subst 7669 133 8016 55477 7671
+ 1 19668
+ 14558 5
= 1 55480
= 55480 1
+ 41167 5
= 55483 1
+ 5 6142
spec 32 148 50472
+ 17 511
= 55487 25
spec 10838 1 10839
refl 7997
law 55490
subst 55488 149 6142 55489 55491
+ 17 3031
= 41168 55493
spec 19889 148 19890
spec 55494 1 55495
subst 55484 7997 55485 55492 55496
subst 55484 55485 55479 55486 55497
= 55480 13
spec 10838 5 10839
refl 8017
law 55501
subst 55499 8016 19668 55500 55502
subst 55482 19738 55479 55498 55503
subst 55481 8017 55479 55504 55502
+ 148 13
+ 400 18168
= 55507 1
+ 5 14558
= 55509 8
refl 55379
law 55511
subst 55510 8016 19668 55500 55512
spec 10873 1 10874
spec 6133 5 55514
subst 55508 55379 55479 55513 55515
= 55473 3031
refl 7996
law 55518
subst 55517 8 13 46880 55519
subst 55474 55506 55479 55516 55520
subst 55474 55479 8017 55505 55521
subst 55475 8016 133 55478 55522
subst 55474 134 17 55077 55523
mp 55471 55472 55524
intro 55525
mp 14557 5750 55526
intro 55527
gen 55528
mp 137 5750 55529
intro 55530
dne 55531
mp 3041 5750 55532
intro 55533
gen 55534
mp 137 5750 55535
intro 55536
dne 55537
intro 55538
intro 55539
gen 55540
gen 55541
gen 55542
mp 147 55470 55543
intro 55544
spec 127 0 5750
= 8159 1
subst 55547 5 1 5750 25074
mp 22357 55546 55548
intro 55549
intro 55550
gen 55551
gen 55552
mp 132 55545 55553
intro 55554
= 6160 214
spec 121 51 5750
= 1 6
subst 55558 214 252 41960 54852
subst 41948 252 214 55559 41946
mp 55556 55557 55560
intro 55561
gen 55562
mp 124 55555 55563
intro 55564
spec 115 1 5750
mp 14504 55566 14510
intro 55567
gen 55568
gen 55569
mp 119 55565 55570
intro 55571
spec 110 1 5750
mp 3 55573 45419
intro 55574
gen 55575
mp 113 55572 55576
intro 55577
= 22348 1
spec 105 0 5750
mp 55579 55580 22363
intro 55581
gen 55582
mp 108 55578 55583
intro 55584
= 7526 0
spec 100 0 5750
mul0 1
law 55588
mp 55586 55587 55589
intro 55590
gen 55591
mp 103 55585 55592
intro 55593
spec 95 1 5750
mp 56 55595 11950
intro 55596
gen 55597
mp 98 55594 55598
intro 55599
spec 90 51 5750
mp 53 55601 8535
intro 55602
gen 55603
mp 93 55600 55604
intro 55605
* 17 242
= 38682 55607
imp 84 55608
all 55609
* 5 7526
= 3766 55611
ind 84
= 12135 70
= 1 35818
refl 7526
law 55616
subst 55615 7526 0 55589 55617
refl 35818
law 55619
subst 55614 0 7526 55618 55620
= 1 12135
subst 55622 35818 0 35820 55620
subst 7506 35818 55611 55621 55623
mul0 59
law 55625
subst 31839 0 55611 55624 55626
mp 55612 55613 55627
* 384 6
= 55629 1
+ 82 69
* 384 5
+ 55632 384
= 55633 1
+ 83 69
+ 37489 384
= 55636 1
+ 59 5
* 17 55638
+ 69 17
* 133 55640
= 55641 274
= 1 54473
mulS 5 1
law 55644
refl 242
law 55646
subst 55643 242 55638 55645 55647
refl 55639
law 55649
subst 55642 55638 242 55648 55650
= 1 55641
* 133 1017
+ 37489 274
= 55653 55654
spec 19176 59 19177
spec 55655 5 55656
subst 55652 55639 55635 55657 55650
subst 55637 55639 55607 55651 55658
= 55633 52247
refl 55631
law 55661
subst 55660 82 83 5750 55662
subst 55634 55635 55607 55659 55663
mulS 69 1
law 55665
subst 55630 55631 55607 55664 55666
intro 55667
gen 55668
mp 55610 55628 55669
gen 55670
gen 55671
mp 87 55606 55672
intro 55673
* 1870 5
= 55675 1
* 1 18
* 5 1870
= 55678 1
+ 2388 64
+ 4941 16587
= 55681 1
+ 70 64
+ 169 16587
= 55684 19583
spec 66 1 5750
spec 65 5 55686
refl 55683
law 55688
subst 55685 64 59 55687 55689
= 55681 54542
spec 65 17 55686
refl 55680
law 55693
subst 55691 2388 70 55692 55694
subst 55682 55683 77 55690 55695
spec 34051 5 34052
subst 55679 55680 77 55696 55697
* 1870 1
* 1 1870
= 55699 55700
spec 66 18 5750
spec 55701 1 55702
subst 55676 55677 77 55698 55703
gen 55704
gen 55705
gen 55706
mp 81 55674 55707
intro 55708
* 17 54661
+ 69 241
= 55710 55711
imp 72 55712
all 55713
* 5 22348
+ 59 35818
= 55715 55716
ind 72
* 17 22356
= 55719 1
+ 59 0
+ 69 0
= 55722 1017
refl 55721
law 55724
subst 55723 0 35818 55623 55725
= 1 55722
add0 59
law 55728
subst 55727 55721 59 55729 55725
subst 35817 55721 55716 55726 55730
= 55719 70
refl 55715
law 55733
subst 55732 22348 1 22363 55734
subst 55720 59 55716 55731 55735
mp 55717 55718 55736
* 133 54676
= 55738 1
* 17 9
* 133 54674
= 55741 1
+ 68 17
* 133 18
+ 55744 133
= 55745 1
+ 71 17
+ 384 169
+ 55748 133
= 55749 1
+ 70 17
+ 69 55751
+ 169 133
+ 384 55753
= 55754 1216
mulS 17 1
law 55756
subst 54397 241 55751 55757 54399
refl 55752
law 55759
subst 55755 55751 241 55758 55760
+ 55748 1
+ 384 19583
= 55762 55763
+ 45460 1
+ 1243 8
= 55765 55766
all 55767
spec 23 69 5750
spec 55768 70 55769
spec 55764 17 55770
subst 55750 55752 55711 55761 55771
= 55745 8006
refl 55743
law 55774
subst 55773 68 71 5750 55775
subst 55746 55747 55711 55772 55776
mulS 17 8
law 55778
subst 55742 55743 55711 55777 55779
= 55738 274
refl 55710
law 55782
subst 55781 54661 9 54679 55783
subst 55739 55740 55711 55780 55784
intro 55785
gen 55786
mp 55714 55737 55787
gen 55788
gen 55789
mp 75 55709 55790
intro 55791
= 242 53728
imp 65 55793
all 55794
= 7526 48
ind 65
= 35818 1
subst 55798 0 48 20048 55589
mp 55796 55797 55799
= 54473 1
= 55640 1
+ 64 5
= 1 35394
spec 62 1 5750
spec 61 5 55805
refl 53728
law 55807
subst 55804 53728 55803 55806 55808
= 55640 42
refl 55638
law 55811
subst 55810 59 64 5750 55812
subst 55802 55803 53728 55809 55813
subst 55801 55638 53728 55814 55645
intro 55815
gen 55816
mp 55795 55800 55817
gen 55818
mp 67 55792 55819
intro 55820
* 6 214
+ 242 214
= 55822 55823
imp 61 55824
all 55825
+ 7526 0
= 53846 55827
ind 61
= 53850 1
= 1 40320
add0 7526
law 55832
refl 55827
law 55834
subst 55831 55827 7526 55833 55835
subst 7506 7526 55827 55836 55618
subst 55830 0 55827 55837 53854
mp 55828 55829 55838
* 189 6
= 55840 1
+ 2435 189
= 55842 1
+ 60 6
+ 69 5
+ 55845 189
= 55846 1
+ 60 5
s 55848
+ 55845 17
s 55850
= 55851 1
+ 55638 1
s 55853
+ 55640 5
s 55855
= 55856 1
+ 55638 214
+ 55640 6
= 55859 41964
refl 55858
law 55861
subst 55860 55638 242 55648 55862
= 1 55859
addS 55638 1
law 55865
subst 55864 55858 55854 55866 55862
subst 55857 55858 55823 55863 55867
= 55851 214
+ 55845 1
+ 1017 5
= 55870 55871
+ 481 1
+ 1216 5
= 55873 55874
all 55875
spec 29 59 5750
spec 55876 1 55877
spec 55872 5 55878
refl 55849
law 55880
subst 55869 55848 55853 55879 55881
subst 55852 55854 55823 55868 55882
addS 60 5
law 55884
subst 55847 55849 55823 55883 55885
= 55842 54877
subst 55887 58 60 5750 53966
subst 55843 55844 55823 55886 55888
mulS 6 1
law 55890
subst 55841 53964 55823 55889 55891
intro 55892
gen 55893
mp 55826 55839 55894
gen 55895
mp 63 55821 55896
intro 55897
* 51 214
= 55899 214
imp 56 55900
all 55901
* 51 0
= 55903 0
ind 56
mul0 51
law 55906
mp 55904 55905 55907
* 51 6
= 55909 1
+ 55 51
+ 2416 51
= 55912 1
+ 55 0
s 55914
+ 2416 0
s 55916
= 55917 1
subst 42995 55 1 5750 42997
= 55917 214
add0 55
law 55921
refl 55915
law 55923
subst 55920 55914 55 55922 55924
subst 55918 42986 214 55919 55925
addS 55 0
law 55927
subst 55913 55915 214 55926 55928
mulS 51 1
law 55930
subst 55910 55911 214 55929 55931
intro 55932
gen 55933
mp 55902 55908 55934
mp 57 55898 55935
intro 55936
= 4973 1
+ 7526 1
+ 35818 5
= 55940 1
= 55940 13
refl 55939
law 55943
subst 55942 7526 0 55589 55944
subst 55941 2 1 45419 55945
mulS 1 0
law 55947
subst 55938 55939 1 55946 55948
gen 55949
mp 54 55937 55950
intro 55951
* 0 214
= 55953 0
imp 49 55954
all 55955
= 1595 0
ind 49
mp 55957 55958 43689
* 0 6
= 55960 1
+ 48 0
+ 1927 0
= 55963 1
add0 48
law 55965
subst 55964 48 0 5750 55966
mulS 0 1
law 55968
subst 55961 55962 0 55967 55969
intro 55970
gen 55971
mp 55956 55959 55972
mp 50 55952 55973
intro 55974
= 134 25
imp 55976 24375
= 149 8
imp 55978 40402
all 55979
spec 40 17 5750
spec 55980 5 55981
spec 55977 1 55982
= 1897 1
subst 55984 13 8 18183 5750
subst 41336 42 8 55985 41082
mp 36 55983 55986
intro 55987
gen 55988
gen 55989
gen 55990
mp 47 55975 55991
intro 55992
+ 17 214
= 55994 54661
imp 55995 37
imp 38 55996
all 55997
= 22356 22348
imp 55999 125
ind 38
subst 55547 22348 1 22363 5750
subst 1259 22356 1 56002 41442
intro 56003
mp 56000 56001 56004
= 54914 9
inj 25 8
law 56007
= 33883 1
subst 56009 54661 9 54679 5750
= 1 33883
addS 17 1
law 56012
refl 55994
law 56014
subst 56011 55994 54914 56013 56015
subst 54916 55994 9 56010 56016
mp 56006 56008 56017
mp 36 5750 56018
intro 56019
intro 56020
gen 56021
mp 55998 56005 56022
gen 56023
gen 56024
mp 41 55993 56025
intro 56026
+ 133 18
= 56028 1
+ 1870 5
= 56030 1
+ 18168 1
= 1887 50848
spec 19889 17 19890
spec 56033 1 56034
= 56030 13
refl 19
law 56037
subst 56036 18 18168 19946 56038
subst 56031 56032 31 56035 56039
= 1 56030
= 14467 50847
spec 8019 5 8020
spec 56042 1 56043
subst 56041 19 20 56044 56038
subst 56029 19 31 56040 56045
gen 56046
gen 56047
gen 56048
mp 35 56027 56049
intro 56050
+ 17 13
+ 156 17
= 1 56053
spec 8019 1 8020
spec 19888 5 56055
refl 26
law 56057
subst 56054 26 56052 56056 56058
= 56028 134
refl 20
law 56061
subst 56060 8 13 46880 56062
subst 56029 56052 26 56059 56063
subst 56031 20 26 56064 56044
gen 56065
gen 56066
gen 56067
mp 30 56051 56068
intro 56069
+ 18 214
+ 17 54661
= 56071 56072
imp 21 56073
all 56074
+ 8 0
+ 5 22348
= 56076 56077
ind 21
+ 18 0
= 56080 1
= 18 25
= 1 22356
refl 22348
law 56084
subst 56083 22348 1 22363 56085
subst 56082 1 22348 56086 14510
add0 8
law 56088
subst 56081 8 56077 56087 56089
mp 56078 56079 56090
+ 1870 6
= 56092 1
s 19
s 56030
= 56095 1
s 20
s 56028
= 56098 1
+ 17 9
+ 133 54674
= 56101 134
refl 56100
law 56103
subst 56102 9 54661 54682 56104
= 1 56101
addS 17 8
law 56107
subst 56106 56100 56097 56108 56104
subst 56099 56100 56072 56105 56109
= 56095 214
refl 56094
law 56112
subst 56111 19 20 5750 56113
subst 56096 56097 56072 56110 56114
addS 18 1
law 56116
subst 56093 56094 56072 56115 56117
intro 56118
gen 56119
mp 56075 56091 56120
gen 56121
gen 56122
mp 24 56070 56123
intro 56124
= 54661 52389
imp 14 56126
all 56127
= 22348 2
ind 14
= 1 28237
refl 2
law 56132
subst 56131 2 1 45419 56133
subst 22357 1 2 56134 22363
mp 56129 56130 56135
s 13
= 1 52392
spec 11 1 5750
spec 10 5 56139
subst 56138 52389 56137 56140 52417
= 54674 214
refl 9
law 56143
subst 56142 8 13 5750 56144
subst 54675 56137 52389 56141 56145
subst 54885 9 52389 56146 54679
intro 56147
gen 56148
mp 56128 56136 56149
gen 56150
mp 16 56125 56151
intro 56152
+ 6 214
s 54661
= 56154 56155
imp 10 56156
all 56157
+ 214 0
= 56159 41949
ind 10
+ 6 0
= 56162 1
subst 54830 1 22348 56086 54852
add0 214
law 56165
subst 56163 214 41949 56164 56166
mp 56160 56161 56167
+ 189 6
= 56169 1
s 7
s 52395
= 56172 1
s 9
s 54674
= 56175 214
refl 56174
law 56177
subst 56176 9 54661 54682 56178
= 56172 214
refl 56171
law 56181
subst 56180 7 9 5750 56182
subst 56173 56174 56155 56179 56183
addS 6 1
law 56185
subst 56170 56171 56155 56184 56186
intro 56187
gen 56188
mp 56158 56168 56189
gen 56190
mp 12 56153 56191
intro 56192
+ 0 214
= 56194 214
imp 3 56195
all 56196
= 40325 0
ind 3
mp 56198 56199 24824
+ 0 6
= 56201 1
s 2
s 28237
= 56204 214
refl 56203
law 56206
subst 56205 2 1 5750 56207
addS 0 1
law 56209
subst 56202 56203 214 56208 56210
intro 56211
gen 56212
mp 56197 56200 56213
mp 4 56193 56214"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 10
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 13
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 3
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 5
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 8
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 14
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 7
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 8
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 10
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 10
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 9
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 4
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 4
theorem result15 : part15.passed := by decide +kernel
noncomputable def part16 := take Peanis.Theory.pa part15.rest 9
theorem result16 : part16.passed := by decide +kernel
noncomputable def part17 := take Peanis.Theory.pa part16.rest 9
theorem result17 : part17.passed := by decide +kernel
noncomputable def part18 := take Peanis.Theory.pa part17.rest 4
theorem result18 : part18.passed := by decide +kernel
noncomputable def part19 := take Peanis.Theory.pa part18.rest 2
theorem result19 : part19.passed := by decide +kernel
noncomputable def part20 := take Peanis.Theory.pa part19.rest 3
theorem result20 : part20.passed := by decide +kernel
noncomputable def part21 := take Peanis.Theory.pa part20.rest 2
theorem result21 : part21.passed := by decide +kernel
noncomputable def part22 := take Peanis.Theory.pa part21.rest 3
theorem result22 : part22.passed := by decide +kernel
noncomputable def part23 := take Peanis.Theory.pa part22.rest 6
theorem result23 : part23.passed := by decide +kernel
noncomputable def part24 := take Peanis.Theory.pa part23.rest 6
theorem result24 : part24.passed := by decide +kernel
noncomputable def part25 := take Peanis.Theory.pa part24.rest 4
theorem result25 : part25.passed := by decide +kernel
noncomputable def part26 := take Peanis.Theory.pa part25.rest 7
theorem result26 : part26.passed := by decide +kernel
noncomputable def part27 := take Peanis.Theory.pa part26.rest 6
theorem result27 : part27.passed := by decide +kernel
noncomputable def part28 := take Peanis.Theory.pa part27.rest 1
theorem result28 : part28.passed := by decide +kernel
noncomputable def part29 := take Peanis.Theory.pa part28.rest 8
theorem result29 : part29.passed := by decide +kernel
noncomputable def part30 := take Peanis.Theory.pa part29.rest 3
theorem result30 : part30.passed := by decide +kernel
noncomputable def part31 := take Peanis.Theory.pa part30.rest 1
theorem result31 : part31.passed := by decide +kernel
noncomputable def part32 := take Peanis.Theory.pa part31.rest 4
theorem result32 : part32.passed := by decide +kernel
noncomputable def part33 := take Peanis.Theory.pa part32.rest 10
theorem result33 : part33.passed := by decide +kernel
noncomputable def part34 := take Peanis.Theory.pa part33.rest 2
theorem result34 : part34.passed := by decide +kernel
noncomputable def part35 := take Peanis.Theory.pa part34.rest 1
theorem result35 : part35.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part35.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 10 result1
    (link Peanis.Theory.pa target part1.rest 13 result2
    (link Peanis.Theory.pa target part2.rest 3 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 8 result7
    (link Peanis.Theory.pa target part7.rest 14 result8
    (link Peanis.Theory.pa target part8.rest 7 result9
    (link Peanis.Theory.pa target part9.rest 8 result10
    (link Peanis.Theory.pa target part10.rest 10 result11
    (link Peanis.Theory.pa target part11.rest 10 result12
    (link Peanis.Theory.pa target part12.rest 9 result13
    (link Peanis.Theory.pa target part13.rest 4 result14
    (link Peanis.Theory.pa target part14.rest 4 result15
    (link Peanis.Theory.pa target part15.rest 9 result16
    (link Peanis.Theory.pa target part16.rest 9 result17
    (link Peanis.Theory.pa target part17.rest 4 result18
    (link Peanis.Theory.pa target part18.rest 2 result19
    (link Peanis.Theory.pa target part19.rest 3 result20
    (link Peanis.Theory.pa target part20.rest 2 result21
    (link Peanis.Theory.pa target part21.rest 3 result22
    (link Peanis.Theory.pa target part22.rest 6 result23
    (link Peanis.Theory.pa target part23.rest 6 result24
    (link Peanis.Theory.pa target part24.rest 4 result25
    (link Peanis.Theory.pa target part25.rest 7 result26
    (link Peanis.Theory.pa target part26.rest 6 result27
    (link Peanis.Theory.pa target part27.rest 1 result28
    (link Peanis.Theory.pa target part28.rest 8 result29
    (link Peanis.Theory.pa target part29.rest 3 result30
    (link Peanis.Theory.pa target part30.rest 1 result31
    (link Peanis.Theory.pa target part31.rest 4 result32
    (link Peanis.Theory.pa target part32.rest 10 result33
    (link Peanis.Theory.pa target part33.rest 2 result34
    (link Peanis.Theory.pa target part34.rest 1 result35 bodyOk))))))))))))))))))))))))))))))))))))
theorem exportedNegative :
    (((((((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n4 : Nat, ((n0 = ((n4 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = (Nat.succ ((Nat.succ n2) * n1))) → False)) → False) → (((∀ n4 : Nat, ((n0 = ((n4 * (Nat.succ ((Nat.succ n2) * n1))) + n3)) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n4) + n7) = n2) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n5)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n1))) + n6)) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ n4)) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = (Nat.succ n4)) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = (Nat.succ n4))))) → False)) → False) → (n6 = (n5 * (Nat.succ n4)))) → (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ n4)) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = (Nat.succ n4)) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = (Nat.succ n4))))) → False)) → False) → False) → (n6 = n5)) → False)) → False))))))) → ((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n3) → False)) → False)))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ n4) * n1))) + n5)) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ n2) * n1))) + n3)) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((n4 + n6) = n2) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n6) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n1))) + n8)) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ n6)) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((n9 * n10) = (Nat.succ n6)) → False)) → False) → (((n9 = (Nat.succ 0)) → False) → (n9 = (Nat.succ n6))))) → False)) → False) → (n8 = (n7 * (Nat.succ n6)))) → (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ n6)) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((n9 * n10) = (Nat.succ n6)) → False)) → False) → (((n9 = (Nat.succ 0)) → False) → (n9 = (Nat.succ n6))))) → False)) → False) → False) → (n8 = n7)) → False)) → False))))))) → ((∀ n6 : Nat, (((n5 * n6) = n3) → False)) → False))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n4) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n4) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n4)))) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n5 : Nat, ((n0 = ((n5 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n3) + n5) = (Nat.succ ((Nat.succ n2) * n1))) → False)) → False) → (((∀ n5 : Nat, ((n0 = ((n5 * (Nat.succ ((Nat.succ n2) * n1))) + n3)) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n5) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n5) * n1))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) + n7)) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ n5)) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = (Nat.succ n5)) → False)) → False) → (((n8 = (Nat.succ 0)) → False) → (n8 = (Nat.succ n5))))) → False)) → False) → (n7 = (n6 * (Nat.succ n5)))) → (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ n5)) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = (Nat.succ n5)) → False)) → False) → (((n8 = (Nat.succ 0)) → False) → (n8 = (Nat.succ n5))))) → False)) → False) → False) → (n7 = n6)) → False)) → False))))))) → (((((∀ n5 : Nat, (((n4 * n5) = n3) → False)) → False) → ((∀ n5 : Nat, (((n4 + n5) = n2) → False)) → False)) → ((((∀ n5 : Nat, (((n4 + n5) = n2) → False)) → False) → ((∀ n5 : Nat, (((n4 * n5) = n3) → False)) → False)) → False)) → False)))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 = (Nat.succ 0)) → False) → (((∀ n3 : Nat, ((n0 = (((Nat.succ (Nat.succ 0)) * n3) + (Nat.succ 0))) → False)) → False) → ((((((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ n0)) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = (Nat.succ n0)) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = (Nat.succ n0))))) → False)) → False) → (n2 = (n1 * (Nat.succ n0)))) → (((((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ n0)) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = (Nat.succ n0)) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = (Nat.succ n0))))) → False)) → False) → False) → (n2 = n1)) → False)) → False) → (n2 = n1))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ (Nat.succ 0))) + n2) = n0) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2)))) → False)) → False) → (((((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((n2 + n3) = n0) → False)) → False)) → ((((∀ n3 : Nat, (((n2 + n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False)) → False)) → False))) → ((∀ n2 : Nat, ((((Nat.succ n0) + n2) = n1) → False)) → False)))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n4 : Nat, ((n0 = ((n4 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = (Nat.succ ((Nat.succ n2) * n1))) → False)) → False) → (((∀ n4 : Nat, ((n0 = ((n4 * (Nat.succ ((Nat.succ n2) * n1))) + n3)) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n4) + n7) = n2) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n5)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n1))) + n6)) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ n4)) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = (Nat.succ n4)) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = (Nat.succ n4))))) → False)) → False) → (n6 = (n5 * (Nat.succ n4)))) → (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ n4)) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = (Nat.succ n4)) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = (Nat.succ n4))))) → False)) → False) → False) → (n6 = n5)) → False)) → False))))))) → (∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n4) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n4) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n4)))) → False)) → False) → (((∀ n5 : Nat, ((((n4 * n4) * n5) = n3) → False)) → False) → False)))))))))) → ((((∀ n0 : Nat, ((((∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))) → False)) → False) → (((∀ n2 : Nat, ((((n1 * n1) * n2) = n0) → False)) → False) → False))) → (∀ n1 : Nat, (((∀ n2 : Nat, ((((n1 * n1) * n2) = n0) → False)) → False) → (n1 = (Nat.succ 0))))) → (((∀ n1 : Nat, (((∀ n2 : Nat, ((((n1 * n1) * n2) = n0) → False)) → False) → (n1 = (Nat.succ 0)))) → (∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))) → False)) → False) → (((∀ n2 : Nat, ((((n1 * n1) * n2) = n0) → False)) → False) → False)))) → False)) → False)) → ((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2)))) → False)) → False) → (((∀ n3 : Nat, (((n2 + n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False)))) → (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, (((n2 + n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n3) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n3) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n3)))) → False)) → False) → (((∀ n4 : Nat, ((((n3 * n3) * n4) = n2) → False)) → False) → False))) → ((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False)))))))) → False)) → False) → False)) → False) → False)) → False) → ((((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ 0) * n1))) + n8)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ n4) * n1))) + n5)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ n4) * n3))) + n6)) → False)) → False) → False)) → False) → ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n9) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ n9) * n1))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n1))) + n11)) → False)) → False) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ (n7 + n9))) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((n12 * n13) = (Nat.succ (n7 + n9))) → False)) → False) → (((n12 = (Nat.succ 0)) → False) → (n12 = (Nat.succ (n7 + n9)))))) → False)) → False) → (n11 = (n10 * (Nat.succ (n7 + n9))))) → (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ (n7 + n9))) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((n12 * n13) = (Nat.succ (n7 + n9))) → False)) → False) → (((n12 = (Nat.succ 0)) → False) → (n12 = (Nat.succ (n7 + n9)))))) → False)) → False) → False) → (n11 = n10)) → False)) → False))))))) → ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n9) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ n9) * n3))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n3))) + n11)) → False)) → False) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ (n7 + n9))) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((n12 * n13) = (Nat.succ (n7 + n9))) → False)) → False) → (((n12 = (Nat.succ 0)) → False) → (n12 = (Nat.succ (n7 + n9)))))) → False)) → False) → (n11 = (n10 * (Nat.succ (n7 + n9))))) → (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ (n7 + n9))) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((n12 * n13) = (Nat.succ (n7 + n9))) → False)) → False) → (((n12 = (Nat.succ 0)) → False) → (n12 = (Nat.succ (n7 + n9)))))) → False)) → False) → False) → (n11 = n10)) → False)) → False))))))) → (n5 = (n8 * n6))))))))))))))))) → False)) → False) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, (((n1 + n6) = n0) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n2) → False)) → False) → ((∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n6) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n6) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = n6)))) → False)) → False) → (((∀ n7 : Nat, ((((n6 * n6) * n7) = n2) → False)) → False) → False))) → (((n3 * n4) = n2) → ((∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n6) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n6) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = n6)))) → False)) → False) → (((((∀ n7 : Nat, (((n6 * n7) = n2) → False)) → False) → ((∀ n7 : Nat, (((n6 + n7) = (n0 + n1)) → False)) → False)) → ((((∀ n7 : Nat, (((n6 + n7) = (n0 + n1)) → False)) → False) → ((∀ n7 : Nat, (((n6 * n7) = n2) → False)) → False)) → False)) → False))) → ((∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n6) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n6) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = n6)))) → False)) → False) → (((((∀ n7 : Nat, (((n6 * n7) = n3) → False)) → False) → ((∀ n7 : Nat, (((n6 + n7) = n0) → False)) → False)) → ((((∀ n7 : Nat, (((n6 + n7) = n0) → False)) → False) → ((∀ n7 : Nat, (((n6 * n7) = n3) → False)) → False)) → False)) → False))) → ((((((∀ n6 : Nat, ((((Nat.succ (n0 + n1)) + n6) = n0) → False)) → False) → (n5 = 0)) → ((((∀ n6 : Nat, (((n0 + n6) = (n0 + n1)) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((((n0 + n6) = (n0 + n1)) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (n0 + n1)) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ (n0 + n1)) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ (n0 + n1)) * n11))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n0) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n0) * n11))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n6) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n8 * n9) * n5) = n7) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n6 : Nat, (((n2 * n6) = (n3 * n5)) → False)) → False)))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, (((n1 + n6) = n0) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n2) → False)) → False) → ((∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n6) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n6) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = n6)))) → False)) → False) → (((∀ n7 : Nat, ((((n6 * n6) * n7) = n2) → False)) → False) → False))) → (((n3 * n4) = n2) → ((∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n6) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n6) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = n6)))) → False)) → False) → (((((∀ n7 : Nat, (((n6 * n7) = n2) → False)) → False) → ((∀ n7 : Nat, (((n6 + n7) = (n0 + n1)) → False)) → False)) → ((((∀ n7 : Nat, (((n6 + n7) = (n0 + n1)) → False)) → False) → ((∀ n7 : Nat, (((n6 * n7) = n2) → False)) → False)) → False)) → False))) → ((∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n6) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n6) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = n6)))) → False)) → False) → (((((∀ n7 : Nat, (((n6 * n7) = n3) → False)) → False) → ((∀ n7 : Nat, (((n6 + n7) = n0) → False)) → False)) → ((((∀ n7 : Nat, (((n6 + n7) = n0) → False)) → False) → ((∀ n7 : Nat, (((n6 * n7) = n3) → False)) → False)) → False)) → False))) → ((((((∀ n6 : Nat, ((((Nat.succ (n0 + n1)) + n6) = n0) → False)) → False) → (n5 = 0)) → ((((∀ n6 : Nat, (((n0 + n6) = (n0 + n1)) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((((n0 + n6) = (n0 + n1)) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (n0 + n1)) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ (n0 + n1)) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ (n0 + n1)) * n11))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n0) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n0) * n11))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n6) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n8 * n9) * n5) = n7) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n3) → False)) → False) → ((∀ n6 : Nat, (((n2 + n6) = (n3 * n5)) → False)) → False))))))))))))))) → False)) → False) → False)) → False) → False)) → False) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n3 : Nat, ((n0 = ((n3 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) → False)) → False) → (((∀ n3 : Nat, ((n0 = ((n3 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ (Nat.succ 0))) + n3) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n1))) → False)) → False) → (((∀ n3 : Nat, ((n0 = ((n3 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n1))) + (Nat.succ (Nat.succ 0)))) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n3) + n6) = n2) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (((∀ n6 : Nat, ((n3 = (((Nat.succ (Nat.succ 0)) * n6) + (Nat.succ 0))) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n4) + n6) = (Nat.succ ((Nat.succ n3) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ n3) * n1))) + n4)) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n1))) + n5)) → False)) → False) → False)) → False) → (n5 = n4))))))))) → ((∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((n3 + n4) + n8) = n2) → False)) → False) → (((∀ n8 : Nat, (((n4 + n8) = n3) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n3) * n1))) + n5)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ (n3 + n4)) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ (n3 + n4)) * n1))) + n6)) → False)) → False) → False)) → False) → ((((((∀ n8 : Nat, ((((Nat.succ (n3 + n4)) + n8) = n3) → False)) → False) → (n7 = 0)) → ((((∀ n8 : Nat, (((n3 + n8) = (n3 + n4)) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((((n3 + n8) = (n3 + n4)) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (n3 + n4)) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ (n3 + n4)) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ (n3 + n4)) * n13))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n3) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n3) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n3) * n13))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n8) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n8) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n8) * n13))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n10 * n11) * n7) = n9) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n8 : Nat, (((n6 + n8) = (n5 * n7)) → False)) → False))))))))))) → (∀ n3 : Nat, (((∀ n4 : Nat, (((n3 + n4) = n2) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n3) → False)) → False) → (∀ n4 : Nat, (∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ n4) + n6) = (Nat.succ ((Nat.succ n3) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ n3) * n1))) + n4)) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n3) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n5) → False)) → False)))))))))))))))) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n4 : Nat, (n0 = ((n4 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))))) → (((∃ n4 : Nat, (((Nat.succ n3) + n4) = (Nat.succ ((Nat.succ n2) * n1)))) ∧ (∃ n4 : Nat, (n0 = ((n4 * (Nat.succ ((Nat.succ n2) * n1))) + n3)))) → ((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n4) + n7) = n2)) → (((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n5)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n1))) + n6)))) → ((((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ n4))) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = (Nat.succ n4))) → (((n7 = (Nat.succ 0)) → False) → (n7 = (Nat.succ n4)))))) → (n6 = (n5 * (Nat.succ n4)))) ∧ ((((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ n4))) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = (Nat.succ n4))) → (((n7 = (Nat.succ 0)) → False) → (n7 = (Nat.succ n4)))))) → False) → (n6 = n5))))))))) → (∃ n4 : Nat, (((Nat.succ 0) + n4) = n3))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ n4) * n1))) + n5)))) → (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ n2) * n1))) + n3)))) → ((∃ n6 : Nat, ((n4 + n6) = n2)) → ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n6) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n1))) + n8)))) → ((((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ n6))) ∧ (∀ n9 : Nat, ((∃ n10 : Nat, ((n9 * n10) = (Nat.succ n6))) → (((n9 = (Nat.succ 0)) → False) → (n9 = (Nat.succ n6)))))) → (n8 = (n7 * (Nat.succ n6)))) ∧ ((((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ n6))) ∧ (∀ n9 : Nat, ((∃ n10 : Nat, ((n9 * n10) = (Nat.succ n6))) → (((n9 = (Nat.succ 0)) → False) → (n9 = (Nat.succ n6)))))) → False) → (n8 = n7))))))))) → (∃ n6 : Nat, ((n5 * n6) = n3)))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n4)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n4)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n4))))) → (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n5 : Nat, (n0 = ((n5 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))))) → (((∃ n5 : Nat, (((Nat.succ n3) + n5) = (Nat.succ ((Nat.succ n2) * n1)))) ∧ (∃ n5 : Nat, (n0 = ((n5 * (Nat.succ ((Nat.succ n2) * n1))) + n3)))) → ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n5) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n5) * n1))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) + n7)))) → ((((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ n5))) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = (Nat.succ n5))) → (((n8 = (Nat.succ 0)) → False) → (n8 = (Nat.succ n5)))))) → (n7 = (n6 * (Nat.succ n5)))) ∧ ((((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ n5))) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = (Nat.succ n5))) → (((n8 = (Nat.succ 0)) → False) → (n8 = (Nat.succ n5)))))) → False) → (n7 = n6))))))))) → (((∃ n5 : Nat, ((n4 * n5) = n3)) → (∃ n5 : Nat, ((n4 + n5) = n2))) ∧ ((∃ n5 : Nat, ((n4 + n5) = n2)) → (∃ n5 : Nat, ((n4 * n5) = n3))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 = (Nat.succ 0)) → False) → ((∃ n3 : Nat, (n0 = (((Nat.succ (Nat.succ 0)) * n3) + (Nat.succ 0)))) → (((((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ n0))) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = (Nat.succ n0))) → (((n3 = (Nat.succ 0)) → False) → (n3 = (Nat.succ n0)))))) → (n2 = (n1 * (Nat.succ n0)))) ∧ ((((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ n0))) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = (Nat.succ n0))) → (((n3 = (Nat.succ 0)) → False) → (n3 = (Nat.succ n0)))))) → False) → (n2 = n1))) → (n2 = n1))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ (Nat.succ 0))) + n2) = n0)) → ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n1)) → ((∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n2)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2))))) → (((∃ n3 : Nat, ((n2 * n3) = n1)) → (∃ n3 : Nat, ((n2 + n3) = n0))) ∧ ((∃ n3 : Nat, ((n2 + n3) = n0)) → (∃ n3 : Nat, ((n2 * n3) = n1)))))) → (∃ n2 : Nat, (((Nat.succ n0) + n2) = n1)))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n4 : Nat, (n0 = ((n4 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))))) → (((∃ n4 : Nat, (((Nat.succ n3) + n4) = (Nat.succ ((Nat.succ n2) * n1)))) ∧ (∃ n4 : Nat, (n0 = ((n4 * (Nat.succ ((Nat.succ n2) * n1))) + n3)))) → ((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n4) + n7) = n2)) → (((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n5)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n1))) + n6)))) → ((((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ n4))) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = (Nat.succ n4))) → (((n7 = (Nat.succ 0)) → False) → (n7 = (Nat.succ n4)))))) → (n6 = (n5 * (Nat.succ n4)))) ∧ ((((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ n4))) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = (Nat.succ n4))) → (((n7 = (Nat.succ 0)) → False) → (n7 = (Nat.succ n4)))))) → False) → (n6 = n5))))))))) → (∀ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n4)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n4)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n4))))) → ((∃ n5 : Nat, (((n4 * n4) * n5) = n3)) → False)))))))))) ∧ ((∀ n0 : Nat, (((∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1))))) → ((∃ n2 : Nat, (((n1 * n1) * n2) = n0)) → False))) → (∀ n1 : Nat, ((∃ n2 : Nat, (((n1 * n1) * n2) = n0)) → (n1 = (Nat.succ 0))))) ∧ ((∀ n1 : Nat, ((∃ n2 : Nat, (((n1 * n1) * n2) = n0)) → (n1 = (Nat.succ 0)))) → (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1))))) → ((∃ n2 : Nat, (((n1 * n1) * n2) = n0)) → False)))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n2)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2))))) → ((∃ n3 : Nat, ((n2 + n3) = n0)) → (∃ n3 : Nat, ((n2 * n3) = n1))))) → (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n2)) → ((∃ n3 : Nat, ((n2 + n3) = n0)) → ((∀ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n3)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n3)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n3))))) → ((∃ n4 : Nat, (((n3 * n3) * n4) = n2)) → False))) → (∃ n3 : Nat, ((n2 * n3) = n1)))))))))))) ∧ (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ 0) * n1))) + n8)))) → (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) → (((∃ n9 : Nat, (((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ n4) * n1))) + n5)))) → (((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ n4) * n3))) + n6)))) → ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n9) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ n9) * n1))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n1))) + n11)))) → ((((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ (n7 + n9)))) ∧ (∀ n12 : Nat, ((∃ n13 : Nat, ((n12 * n13) = (Nat.succ (n7 + n9)))) → (((n12 = (Nat.succ 0)) → False) → (n12 = (Nat.succ (n7 + n9))))))) → (n11 = (n10 * (Nat.succ (n7 + n9))))) ∧ ((((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ (n7 + n9)))) ∧ (∀ n12 : Nat, ((∃ n13 : Nat, ((n12 * n13) = (Nat.succ (n7 + n9)))) → (((n12 = (Nat.succ 0)) → False) → (n12 = (Nat.succ (n7 + n9))))))) → False) → (n11 = n10))))))))) → ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n9) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ n9) * n3))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n3))) + n11)))) → ((((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ (n7 + n9)))) ∧ (∀ n12 : Nat, ((∃ n13 : Nat, ((n12 * n13) = (Nat.succ (n7 + n9)))) → (((n12 = (Nat.succ 0)) → False) → (n12 = (Nat.succ (n7 + n9))))))) → (n11 = (n10 * (Nat.succ (n7 + n9))))) ∧ ((((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ (n7 + n9)))) ∧ (∀ n12 : Nat, ((∃ n13 : Nat, ((n12 * n13) = (Nat.succ (n7 + n9)))) → (((n12 = (Nat.succ 0)) → False) → (n12 = (Nat.succ (n7 + n9))))))) → False) → (n11 = n10))))))))) → (n5 = (n8 * n6)))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, ((n1 + n6) = n0)) → ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n2)) → ((∀ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n6)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n6)) → (((n7 = (Nat.succ 0)) → False) → (n7 = n6))))) → ((∃ n7 : Nat, (((n6 * n6) * n7) = n2)) → False))) → (((n3 * n4) = n2) → ((∀ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n6)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n6)) → (((n7 = (Nat.succ 0)) → False) → (n7 = n6))))) → (((∃ n7 : Nat, ((n6 * n7) = n2)) → (∃ n7 : Nat, ((n6 + n7) = (n0 + n1)))) ∧ ((∃ n7 : Nat, ((n6 + n7) = (n0 + n1))) → (∃ n7 : Nat, ((n6 * n7) = n2)))))) → ((∀ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n6)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n6)) → (((n7 = (Nat.succ 0)) → False) → (n7 = n6))))) → (((∃ n7 : Nat, ((n6 * n7) = n3)) → (∃ n7 : Nat, ((n6 + n7) = n0))) ∧ ((∃ n7 : Nat, ((n6 + n7) = n0)) → (∃ n7 : Nat, ((n6 * n7) = n3)))))) → ((((∃ n6 : Nat, (((Nat.succ (n0 + n1)) + n6) = n0)) → (n5 = 0)) ∧ ((∃ n6 : Nat, ((n0 + n6) = (n0 + n1))) → (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (((n0 + n6) = (n0 + n1)) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = (n0 + n1))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ (n0 + n1)) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ (n0 + n1)) * n11))) + n7)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n0)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n0) * n11))) + n8)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n6)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)))))))) ∧ (((n8 * n9) * n5) = n7))))))))))) → (∃ n6 : Nat, ((n2 * n6) = (n3 * n5)))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, ((n1 + n6) = n0)) → ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n2)) → ((∀ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n6)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n6)) → (((n7 = (Nat.succ 0)) → False) → (n7 = n6))))) → ((∃ n7 : Nat, (((n6 * n6) * n7) = n2)) → False))) → (((n3 * n4) = n2) → ((∀ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n6)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n6)) → (((n7 = (Nat.succ 0)) → False) → (n7 = n6))))) → (((∃ n7 : Nat, ((n6 * n7) = n2)) → (∃ n7 : Nat, ((n6 + n7) = (n0 + n1)))) ∧ ((∃ n7 : Nat, ((n6 + n7) = (n0 + n1))) → (∃ n7 : Nat, ((n6 * n7) = n2)))))) → ((∀ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n6)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n6)) → (((n7 = (Nat.succ 0)) → False) → (n7 = n6))))) → (((∃ n7 : Nat, ((n6 * n7) = n3)) → (∃ n7 : Nat, ((n6 + n7) = n0))) ∧ ((∃ n7 : Nat, ((n6 + n7) = n0)) → (∃ n7 : Nat, ((n6 * n7) = n3)))))) → ((((∃ n6 : Nat, (((Nat.succ (n0 + n1)) + n6) = n0)) → (n5 = 0)) ∧ ((∃ n6 : Nat, ((n0 + n6) = (n0 + n1))) → (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (((n0 + n6) = (n0 + n1)) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = (n0 + n1))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ (n0 + n1)) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ (n0 + n1)) * n11))) + n7)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n0)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n0) * n11))) + n8)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n6)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)))))))) ∧ (((n8 * n9) * n5) = n7))))))))))) → ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n3)) → (∃ n6 : Nat, ((n2 + n6) = (n3 * n5)))))))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n3 : Nat, (n0 = ((n3 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))))) → (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n1)))) ∧ (∃ n3 : Nat, (n0 = ((n3 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) + (Nat.succ 0))))) → (((∃ n3 : Nat, (((Nat.succ (Nat.succ (Nat.succ 0))) + n3) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n1)))) ∧ (∃ n3 : Nat, (n0 = ((n3 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n1))) + (Nat.succ (Nat.succ 0)))))) → ((∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n3) + n6) = n2)) → (((n3 = (Nat.succ 0)) → False) → ((∃ n6 : Nat, (n3 = (((Nat.succ (Nat.succ 0)) * n6) + (Nat.succ 0)))) → (((∃ n6 : Nat, (((Nat.succ n4) + n6) = (Nat.succ ((Nat.succ n3) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ n3) * n1))) + n4)))) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n1))) + n5)))) → (n5 = n4))))))))) → ((∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((n3 + n4) + n8) = n2)) → ((∃ n8 : Nat, ((n4 + n8) = n3)) → (((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n3) * n1))) + n5)))) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ (n3 + n4)) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ (n3 + n4)) * n1))) + n6)))) → ((((∃ n8 : Nat, (((Nat.succ (n3 + n4)) + n8) = n3)) → (n7 = 0)) ∧ ((∃ n8 : Nat, ((n3 + n8) = (n3 + n4))) → (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (((n3 + n8) = (n3 + n4)) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = (n3 + n4))) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ (n3 + n4)) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ (n3 + n4)) * n13))) + n9)))))))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n3)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n3) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n3) * n13))) + n10)))))))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n8)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n8) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n8) * n13))) + n11)))))))) ∧ (((n10 * n11) * n7) = n9))))))))))) → (∃ n8 : Nat, ((n6 + n8) = (n5 * n7))))))))))))) → (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 + n4) = n2)) → ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n3)) → (∀ n4 : Nat, (∀ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n4) + n6) = (Nat.succ ((Nat.succ n3) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ n3) * n1))) + n4)))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n3)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)))))))) → (∃ n6 : Nat, (((Nat.succ n4) + n6) = n5)))))))))))))))))) :=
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
