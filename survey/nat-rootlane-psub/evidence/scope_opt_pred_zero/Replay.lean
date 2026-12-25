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
  peanis_table% "z
s 0
v n0
+ 1 2
= 3 0
bot
imp 4 5
all 6
imp 7 5
v n1
= 9 1
imp 10 6
imp 11 5
imp 8 12
= 3 1
imp 14 5
all 15
imp 16 5
= 9 0
= 2 0
imp 19 5
imp 18 20
imp 21 5
imp 17 22
imp 23 5
imp 13 24
imp 25 5
imp 26 22
all 27
all 28"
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
= 2 5
bot
imp 76 77
all 78
imp 79 77
all 80
= 25 5
imp 82 77
all 83
imp 84 77
s 17
+ 86 1
= 87 6
imp 88 77
all 89
imp 90 77
imp 85 91
all 92
all 93
+ 39 1
= 95 6
imp 96 77
all 97
imp 98 77
all 99
= 95 39
imp 101 77
all 102
imp 103 77
= 95 0
imp 105 77
all 106
imp 107 77
= 5 39
imp 109 106
imp 110 77
imp 108 111
= 5 0
= 1 0
imp 114 77
imp 113 115
imp 116 77
imp 104 117
imp 118 77
imp 112 119
hyp
mp 118 121 121
intro 122
intro 123
mp 120 121 124
intro 125
dne 126
spec 99 0 121
mp 104 127 128
intro 129
gen 130
gen 131
intro 132
imp 80 99
spec 93 0 121
spec 134 1 135
spec 80 1 121
mp 80 136 137
gen 138
mp 100 133 139
intro 140
v n3
s 142
+ 143 1
= 144 86
imp 145 77
all 146
imp 147 77
spec 146 1 121
+ 143 5
s 1
= 150 151
= 1 17
+ 142 5
= 1 154
refl 25
law 156
subst 155 25 5 121 157
refl 5
law 159
subst 153 5 25 158 160
= 150 1
+ 1 17
+ 39 163
s 25
s 154
= 1 166
= 166 1
+ 163 39
+ 5 142
+ 170 39
= 171 1
+ 39 17
+ 1 173
+ 5 95
+ 39 8
= 175 176
spec 34 1 121
spec 33 39 178
spec 177 17 179
+ 17 39
+ 1 181
+ 142 39
+ 5 183
= 184 8
+ 142 1
+ 1 142
= 186 187
spec 15 17 121
spec 188 39 189
refl 182
law 191
subst 185 181 173 190 192
+ 170 1
+ 5 186
= 194 195
spec 23 1 121
spec 22 17 197
spec 196 39 198
subst 172 182 174 193 199
subst 172 174 164 180 200
s 163
= 1 171
+ 163 0
s 204
+ 170 0
s 206
= 207 151
add0 163
law 209
refl 205
law 211
subst 208 204 163 210 212
addS 163 0
law 214
subst 172 205 202 213 215
refl 169
law 217
subst 203 169 202 216 218
= 166 151
spec 188 1 189
refl 165
law 222
subst 220 25 163 221 223
subst 168 202 169 219 224
subst 168 169 164 201 225
subst 167 165 164 226 223
+ 173 1
+ 39 142
+ 229 5
= 230 1
+ 39 25
+ 39 154
= 233 95
refl 232
law 235
subst 234 25 163 221 236
+ 229 1
+ 39 186
= 238 239
+ 39 5
+ 241 1
= 242 176
all 243
spec 23 39 121
spec 244 17 245
spec 240 1 246
subst 231 232 164 237 247
= 150 13
= 143 1
= 1 183
= 183 1
+ 17 0
s 253
+ 142 0
s 255
= 256 151
add0 17
law 258
refl 254
law 260
subst 257 253 17 259 261
addS 17 0
law 263
subst 252 254 86 262 264
refl 181
law 266
subst 251 181 86 265 267
subst 250 181 173 190 268
refl 87
law 270
subst 249 86 173 269 271
subst 162 228 164 248 272
subst 162 164 165 227 273
subst 152 25 5 161 274
mp 88 149 275
intro 276
mp 148 121 277
intro 278
gen 279
mp 84 121 280
intro 281
dne 282
intro 283
gen 284
gen 285
mp 94 141 286
intro 287
spec 78 1 121
spec 3 1 121
mp 3 289 290
intro 291
gen 292
mp 81 288 293
intro 294
* 57 151
* 5 151
* 17 297
= 296 298
imp 72 299
all 300
* 47 0
* 1 0
* 5 303
= 302 304
ind 72
* 57 0
= 307 1
= 0 1
* 5 0
* 17 0
= 311 58
= 1 310
mul0 1
law 314
refl 303
law 316
subst 313 303 0 315 317
refl 310
law 319
subst 312 0 303 318 320
= 1 311
mul0 5
law 323
subst 322 310 0 324 320
subst 309 310 304 321 325
mul0 47
law 327
subst 308 0 304 326 328
mp 305 306 329
* 142 17
* 331 6
= 332 1
+ 70 57
* 331 5
+ 335 331
= 336 1
+ 71 57
* 142 57
+ 339 331
= 340 1
+ 47 5
* 17 342
+ 57 17
* 142 344
* 142 1
= 345 346
* 17 6
= 1 348
mulS 5 1
law 350
refl 297
law 352
subst 349 297 342 351 353
refl 343
law 355
subst 347 342 297 354 356
= 1 345
+ 57 1
* 142 359
+ 339 346
= 360 361
v n4
* 363 8
* 363 5
* 363 1
+ 365 366
= 364 367
all 368
spec 62 17 121
spec 369 47 370
spec 362 5 371
subst 358 343 338 372 356
subst 341 343 298 357 373
+ 1 331
= 336 375
refl 334
law 377
subst 376 70 71 121 378
subst 337 338 298 374 379
mulS 57 1
law 381
subst 333 334 298 380 382
intro 383
gen 384
mp 301 330 385
gen 386
gen 387
mp 75 295 388
intro 389
+ 142 17
* 391 5
= 392 1
* 1 18
* 5 391
= 395 1
* 1 17
+ 397 52
* 5 142
* 5 17
+ 399 400
= 401 1
+ 58 52
* 142 5
+ 404 400
+ 404 1
= 405 406
spec 54 1 121
spec 53 5 408
refl 403
law 410
subst 407 52 47 409 411
+ 1 400
= 401 413
spec 53 17 408
refl 398
law 416
subst 414 397 58 415 417
subst 402 403 65 412 418
* 5 186
+ 399 47
= 420 421
spec 62 1 121
spec 61 17 423
spec 422 5 424
subst 396 398 65 419 425
* 391 1
* 1 391
= 427 428
spec 54 18 121
spec 429 1 430
subst 393 394 65 426 431
gen 432
gen 433
gen 434
mp 69 390 435
intro 436
+ 5 151
* 17 438
* 17 151
+ 57 440
= 439 441
imp 60 442
all 443
+ 1 0
* 5 445
+ 47 310
= 446 447
ind 60
+ 5 0
* 17 450
= 451 1
= 57 1
+ 47 0
+ 57 0
= 455 359
refl 454
law 457
subst 456 0 310 325 458
= 1 455
add0 47
law 461
subst 460 454 47 462 458
subst 453 454 447 459 463
= 451 58
add0 1
law 466
refl 446
law 468
subst 465 445 1 467 469
subst 452 47 447 464 470
mp 448 449 471
+ 17 6
* 142 473
= 474 1
* 17 9
s 18
* 142 477
= 478 1
+ 56 17
* 142 18
+ 481 142
= 482 1
+ 59 17
+ 331 404
+ 485 142
= 486 1
+ 58 17
+ 57 488
+ 404 142
+ 331 490
+ 331 1
= 491 492
* 142 6
= 1 494
mulS 17 1
law 496
refl 440
law 498
subst 495 440 488 497 499
refl 489
law 501
subst 493 488 440 500 502
+ 485 1
+ 331 406
= 504 505
* 363 142
+ 507 5
+ 508 1
+ 507 8
= 509 510
all 511
spec 23 57 121
spec 512 58 513
spec 506 17 514
subst 487 489 441 503 515
= 482 187
refl 480
law 518
subst 517 56 59 121 519
subst 483 484 441 516 520
mulS 17 8
law 522
subst 479 480 441 521 523
= 474 346
addS 5 1
law 526
refl 439
law 528
subst 525 438 9 527 529
subst 475 476 441 524 530
intro 531
gen 532
mp 444 472 533
gen 534
gen 535
mp 63 437 536
intro 537
* 151 5
= 297 539
imp 53 540
all 541
= 303 36
ind 53
= 310 1
* 0 5
= 1 546
spec 37 1 121
refl 36
law 549
subst 547 36 0 548 550
subst 545 0 36 551 315
mp 543 544 552
= 348 1
= 344 1
+ 52 5
* 6 17
= 1 557
spec 50 1 121
spec 49 5 559
refl 539
law 561
subst 558 539 556 560 562
= 344 163
refl 342
law 565
subst 564 47 52 121 566
subst 555 556 539 563 567
subst 554 342 539 568 351
intro 569
gen 570
mp 542 553 571
gen 572
mp 55 538 573
intro 574
* 6 151
+ 297 151
= 576 577
imp 49 578
all 579
* 151 0
+ 303 0
= 581 582
ind 49
* 6 0
= 585 1
+ 310 0
= 1 587
add0 303
law 589
refl 582
law 591
subst 588 582 303 590 592
subst 309 303 582 593 318
mul0 151
law 595
subst 586 0 582 594 596
mp 583 584 597
* 86 6
= 599 1
+ 46 6
* 86 5
+ 602 86
= 603 1
+ 48 6
+ 57 5
+ 606 86
= 607 1
+ 48 5
s 609
+ 606 17
s 611
= 612 1
+ 342 1
s 614
+ 344 5
s 616
= 617 1
+ 342 151
+ 344 6
+ 1 6
= 620 621
refl 619
law 623
subst 622 342 297 354 624
= 1 620
addS 342 1
law 627
subst 626 619 615 628 624
subst 618 619 577 625 629
= 612 151
+ 606 1
+ 359 5
= 632 633
+ 331 5
+ 635 1
+ 492 5
= 636 637
all 638
spec 29 47 121
spec 639 1 640
spec 634 5 641
refl 610
law 643
subst 631 609 614 642 644
subst 613 615 577 630 645
addS 48 5
law 647
subst 608 610 577 646 648
+ 1 86
= 603 650
refl 601
law 652
subst 651 46 48 121 653
subst 604 605 577 649 654
mulS 6 1
law 656
subst 600 601 577 655 657
intro 658
gen 659
mp 580 598 660
gen 661
mp 51 575 662
intro 663
* 39 151
= 665 151
imp 44 666
all 667
* 39 0
= 669 0
ind 44
mul0 39
law 672
mp 670 671 673
* 39 6
= 675 1
+ 43 39
* 39 5
+ 678 39
= 679 1
+ 43 0
s 681
+ 678 0
s 683
= 684 1
s 43
s 678
= 687 151
refl 686
law 689
subst 688 43 1 121 690
= 684 151
add0 43
law 693
refl 682
law 695
subst 692 681 43 694 696
subst 685 686 151 691 697
addS 43 0
law 699
subst 680 682 151 698 700
mulS 39 1
law 702
subst 676 677 151 701 703
intro 704
gen 705
mp 668 674 706
mp 45 664 707
intro 708
* 5 39
= 710 1
+ 303 1
+ 310 5
= 713 1
= 713 13
refl 712
law 716
subst 715 303 0 315 717
subst 714 2 1 290 718
mulS 1 0
law 720
subst 711 712 1 719 721
gen 722
mp 42 709 723
intro 724
* 0 151
= 726 0
imp 37 727
all 728
* 0 0
= 730 0
ind 37
mul0 0
law 733
mp 731 732 734
* 0 6
= 736 1
+ 36 0
+ 546 0
= 739 1
add0 36
law 741
subst 740 36 0 121 742
mulS 0 1
law 744
subst 737 738 0 743 745
intro 746
gen 747
mp 729 735 748
mp 38 725 749
intro 750
+ 142 18
= 752 1
+ 391 5
= 754 1
+ 5 17
+ 756 1
+ 17 142
+ 758 1
+ 17 186
= 759 760
+ 154 1
+ 142 8
= 762 763
all 764
spec 23 5 121
spec 765 17 766
spec 761 1 767
= 754 13
spec 188 5 189
refl 19
law 771
subst 769 18 756 770 772
subst 755 757 31 768 773
= 1 754
+ 391 1
+ 142 25
= 776 777
+ 363 5
+ 779 1
+ 363 8
= 780 781
all 782
spec 23 17 121
spec 783 5 784
spec 778 1 785
subst 775 19 20 786 772
subst 753 19 31 774 787
gen 788
gen 789
gen 790
mp 35 751 791
intro 792
+ 17 13
+ 154 17
= 1 795
spec 783 1 784
spec 764 5 797
refl 26
law 799
subst 796 26 794 798 800
= 752 186
= 25 163
spec 15 5 121
spec 803 1 804
refl 20
law 806
subst 802 8 13 805 807
subst 753 794 26 801 808
subst 755 20 26 809 786
gen 810
gen 811
gen 812
mp 30 793 813
intro 814
+ 18 151
+ 17 438
= 816 817
imp 21 818
all 819
+ 8 0
+ 5 445
= 821 822
ind 21
+ 18 0
= 825 1
= 18 25
= 1 450
refl 445
law 829
subst 828 445 1 467 830
refl 8
law 832
subst 827 1 445 831 833
add0 8
law 835
subst 826 8 822 834 836
mp 823 824 837
+ 391 6
= 839 1
s 19
s 754
= 842 1
s 20
s 752
= 845 1
+ 17 9
+ 142 477
= 848 186
= 1 473
refl 438
law 851
subst 850 438 9 527 852
refl 847
law 854
subst 849 9 438 853 855
= 1 848
addS 17 8
law 858
subst 857 847 844 859 855
subst 846 847 817 856 860
= 842 151
refl 841
law 863
subst 862 19 20 121 864
subst 843 844 817 861 865
addS 18 1
law 867
subst 840 841 817 866 868
intro 869
gen 870
mp 820 838 871
gen 872
gen 873
mp 24 815 874
intro 875
+ 151 5
= 438 877
imp 14 878
all 879
= 445 2
ind 14
= 450 1
+ 0 5
= 1 884
refl 2
law 886
subst 885 2 1 290 887
subst 883 1 2 888 467
mp 881 882 889
= 473 1
= 477 1
s 13
+ 6 17
= 1 894
spec 11 1 121
spec 10 5 896
refl 877
law 898
subst 895 877 893 897 899
= 477 151
refl 9
law 902
subst 901 8 13 121 903
subst 892 893 877 900 904
subst 891 9 877 905 527
intro 906
gen 907
mp 880 890 908
gen 909
mp 16 876 910
intro 911
+ 6 151
s 438
= 913 914
imp 10 915
all 916
+ 151 0
s 445
= 918 919
ind 10
+ 6 0
= 922 1
= 6 151
refl 151
law 925
subst 924 1 445 831 926
add0 151
law 928
subst 923 151 919 927 929
mp 920 921 930
+ 86 6
= 932 1
s 7
+ 86 5
s 935
= 936 1
s 9
s 477
= 939 151
refl 938
law 941
subst 940 9 438 853 942
= 936 151
refl 934
law 945
subst 944 7 9 121 946
subst 937 938 914 943 947
addS 6 1
law 949
subst 933 934 914 948 950
intro 951
gen 952
mp 917 931 953
gen 954
mp 12 912 955
intro 956
+ 0 151
= 958 151
imp 3 959
all 960
+ 0 0
= 962 0
ind 3
add0 0
law 965
mp 963 964 966
+ 0 6
= 968 1
s 2
s 884
= 971 151
refl 970
law 973
subst 972 2 1 121 974
addS 0 1
law 976
subst 969 970 151 975 977
intro 978
gen 979
mp 961 967 980
mp 4 957 981"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, ((((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = 0) → False)) → False) → (((n0 = (Nat.succ 0)) → ((((Nat.succ 0) + n1) = 0) → False)) → False)) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = (Nat.succ 0)) → False)) → False) → (((n0 = 0) → ((n1 = 0) → False)) → False)) → False)) → False) → (((n0 = 0) → ((n1 = 0) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((((∃ n2 : Nat, (((Nat.succ 0) + n2) = 0)) → ((n0 = (Nat.succ 0)) ∧ (((Nat.succ 0) + n1) = 0))) ∧ ((∃ n2 : Nat, (((Nat.succ 0) + n2) = (Nat.succ 0))) → ((n0 = 0) ∧ (n1 = 0)))) → ((n0 = 0) ∧ (n1 = 0))))) :=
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
