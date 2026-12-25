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
v n0
+ 0 1
v n5
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n2
z
s 10
= 9 11
v n3
v n1
+ 13 14
= 15 0
imp 16 5
imp 12 17
imp 18 5
imp 8 19
s 3
+ 21 1
= 22 0
imp 23 5
all 24
imp 25 5
= 9 10
= 14 10
imp 28 5
imp 27 29
imp 30 5
imp 26 31
imp 32 5
imp 20 33
imp 34 5
+ 13 1
= 36 0
imp 8 37
+ 3 1
= 39 0
imp 40 5
all 41
imp 42 5
= 1 10
imp 43 44
imp 45 5
imp 38 46
imp 47 5
= 14 1
imp 49 5
imp 12 50
imp 51 5
imp 8 52
imp 48 53
imp 35 54
all 55
all 56
all 57
all 58
all 59"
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
= 2 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 8 6
imp 94 89
all 95
imp 96 89
all 97
= 5 1
= 25 5
imp 100 89
all 101
imp 102 89
imp 99 103
all 104
all 105
v n3
+ 107 1
= 108 17
imp 109 89
all 110
imp 111 89
= 108 5
imp 113 89
all 114
imp 115 89
imp 103 116
imp 112 117
all 118
all 119
all 120
s 17
+ 122 1
= 123 6
imp 124 89
all 125
imp 126 89
imp 103 127
all 128
all 129
= 1 0
imp 131 89
s 1
= 5 133
imp 134 89
all 135
imp 136 89
imp 132 137
all 138
imp 103 89
= 8 17
imp 141 89
all 142
imp 143 89
imp 140 144
all 145
all 146
imp 99 89
= 123 5
imp 149 89
all 150
imp 151 89
imp 148 152
imp 103 153
all 154
all 155
= 7 17
imp 157 89
all 158
imp 159 89
imp 140 160
all 161
all 162
v n4
+ 164 1
v n5
= 165 166
imp 167 89
all 168
imp 169 89
= 17 51
+ 107 5
= 172 164
imp 173 89
imp 171 174
imp 175 89
imp 170 176
s 166
+ 178 1
= 179 164
imp 180 89
all 181
imp 182 89
= 17 0
= 5 0
imp 185 89
imp 184 186
imp 187 89
imp 183 188
imp 189 89
imp 177 190
imp 191 89
= 108 164
imp 170 193
+ 166 1
= 195 164
imp 196 89
all 197
imp 198 89
imp 199 131
imp 200 89
imp 194 201
imp 202 89
imp 203 99
imp 192 204
all 205
all 206
all 207
all 208
all 209
hyp
mp 177 211 211
intro 212
intro 213
mp 191 211 214
intro 215
dne 216
mp 170 217 211
mp 171 211 211
intro 219
intro 220
mp 175 218 221
intro 222
dne 223
mp 171 211 224
v n6
= 195 226
imp 227 89
all 228
imp 229 89
= 107 51
+ 164 17
= 232 166
imp 233 89
imp 231 234
imp 235 89
imp 230 236
s 226
+ 238 1
= 239 166
imp 240 89
all 241
imp 242 89
= 107 0
imp 184 89
imp 244 245
imp 246 89
imp 243 247
imp 248 89
imp 237 249
imp 250 89
imp 230 167
+ 226 1
= 253 166
imp 254 89
all 255
imp 256 89
imp 257 131
imp 258 89
imp 252 259
imp 260 89
= 17 1
imp 261 262
imp 251 263
v n7
= 253 265
imp 266 89
all 267
imp 268 89
= 164 51
+ 166 5
= 271 226
imp 272 89
imp 270 273
imp 274 89
imp 269 275
s 265
+ 277 1
= 278 226
imp 279 89
all 280
imp 281 89
= 164 0
imp 283 186
imp 284 89
imp 282 285
imp 286 89
imp 276 287
imp 288 89
imp 269 227
+ 265 1
= 291 226
imp 292 89
all 293
imp 294 89
imp 295 131
imp 296 89
imp 290 297
imp 298 89
imp 299 99
imp 289 300
all 301
v n8
= 291 303
imp 304 89
all 305
imp 306 89
+ 226 5
= 308 265
imp 309 89
imp 171 310
imp 311 89
imp 307 312
s 303
+ 314 1
= 315 265
imp 316 89
all 317
imp 318 89
imp 319 188
imp 320 89
imp 313 321
imp 322 89
imp 307 266
+ 303 1
= 325 265
imp 326 89
all 327
imp 328 89
imp 329 131
imp 330 89
imp 324 331
imp 332 89
imp 333 99
imp 323 334
all 335
all 336
v n9
= 165 338
imp 339 89
all 340
imp 341 89
= 172 303
imp 343 89
imp 171 344
imp 345 89
imp 342 346
s 338
+ 348 1
= 349 164
imp 350 89
all 351
imp 352 89
imp 353 188
imp 354 89
imp 347 355
imp 356 89
= 108 303
imp 342 358
+ 338 1
= 360 164
imp 361 89
all 362
imp 363 89
imp 364 131
imp 365 89
imp 359 366
imp 367 89
imp 368 99
imp 357 369
all 370
all 371
all 372
spec 209 164 211
spec 373 107 374
spec 337 17 375
spec 302 5 376
spec 264 1 377
mp 192 378 211
mp 203 379 211
mp 99 225 380
intro 381
intro 382
intro 383
intro 384
gen 385
gen 386
gen 387
gen 388
gen 389
intro 390
imp 170 89
= 1 5
mp 200 211 211
intro 394
intro 395
mp 202 211 396
intro 397
dne 398
= 195 178
imp 400 89
all 401
imp 402 89
= 253 238
imp 404 89
all 405
imp 406 89
= 239 5
imp 408 89
all 409
imp 410 89
= 253 5
imp 412 89
all 413
imp 414 89
imp 411 415
imp 407 416
= 291 17
imp 418 89
all 419
imp 420 89
= 291 5
imp 422 89
all 423
imp 424 89
imp 103 425
imp 421 426
all 427
s 164
spec 120 164 211
spec 428 429 430
spec 417 107 431
spec 97 164 211
mp 403 432 433
mp 183 434 211
mp 199 399 435
refl 1
law 437
subst 393 1 0 436 438
mp 189 211 211
intro 440
intro 441
mp 191 211 442
intro 443
dne 444
mp 183 445 211
mp 185 211 211
intro 447
intro 448
mp 187 446 449
intro 450
dne 451
subst 262 0 1 439 452
intro 453
= 195 5
imp 455 89
all 456
imp 457 89
imp 458 89
= 7 166
imp 460 89
all 461
imp 462 89
imp 459 463
spec 162 107 211
spec 464 164 465
mp 392 466 211
mp 183 454 467
mp 99 211 468
intro 469
= 172 108
+ 1 107
= 472 13
= 107 5
imp 473 474
all 475
spec 46 5 211
spec 476 1 477
spec 44 107 478
= 232 1
+ 164 5
= 1 481
mp 194 211 211
intro 483
intro 484
mp 202 211 485
intro 486
dne 487
mp 170 488 211
refl 108
law 490
subst 482 108 164 489 491
mp 173 211 211
intro 493
intro 494
mp 175 218 495
intro 496
dne 497
subst 480 164 108 492 498
mp 471 479 499
mp 99 211 500
intro 501
mp 392 470 502
intro 503
dne 504
intro 505
intro 506
gen 507
gen 508
gen 509
gen 510
gen 511
mp 210 391 512
intro 513
imp 393 89
spec 155 1 211
spec 154 5 516
imp 116 89
= 8 107
imp 519 89
all 520
imp 521 89
imp 518 522
spec 146 5 211
spec 523 1 524
mp 140 525 211
mp 144 517 526
imp 262 116
spec 105 5 211
spec 528 1 529
subst 393 1 5 211 438
mp 99 530 531
mp 103 211 532
intro 533
mp 515 527 534
intro 535
gen 536
gen 537
mp 163 514 538
intro 539
s 107
+ 541 1
= 542 17
imp 543 89
all 544
imp 545 89
spec 138 1 211
mp 132 547 211
+ 429 1
= 549 107
imp 550 89
all 551
imp 552 89
spec 551 1 211
+ 429 5
= 555 1
= 1 107
= 1 232
refl 172
law 559
subst 558 172 17 211 560
refl 17
law 562
subst 557 17 172 561 563
= 555 165
= 1 17
refl 5
law 567
subst 566 5 133 211 568
+ 51 472
+ 107 133
+ 164 6
= 1 572
= 572 1
+ 51 1
+ 107 575
+ 51 5
+ 164 577
= 578 1
+ 51 108
+ 51 481
= 581 575
+ 1 164
= 165 583
spec 15 107 211
spec 584 1 585
refl 580
law 587
subst 582 108 472 586 588
+ 164 575
+ 51 165
= 590 591
+ 166 8
+ 5 195
= 593 594
all 595
spec 34 107 211
spec 596 51 597
spec 592 1 598
subst 579 580 570 589 599
= 572 165
= 6 1
+ 1 51
spec 15 1 211
spec 14 51 604
+ 5 51
= 1 606
= 606 1
+ 1 0
s 609
+ 5 0
s 611
= 612 133
add0 1
law 614
refl 610
law 616
subst 613 609 1 615 617
addS 1 0
law 619
subst 608 610 133 618 620
refl 603
law 622
subst 607 603 133 621 623
subst 602 603 575 605 624
refl 571
law 626
subst 601 133 575 625 627
subst 574 576 570 600 628
subst 573 571 570 629 627
+ 51 107
+ 631 1
+ 51 164
+ 633 5
= 634 1
+ 633 1
= 636 591
+ 577 1
+ 51 8
= 638 639
all 640
spec 23 51 211
spec 641 107 642
spec 637 1 643
subst 635 580 570 589 644
= 555 13
= 429 1
+ 107 51
spec 584 51 585
+ 164 51
= 1 650
= 650 1
+ 107 0
s 653
+ 164 0
s 655
= 656 133
add0 107
law 658
refl 654
law 660
subst 657 653 107 659 661
addS 107 0
law 663
subst 652 654 541 662 664
refl 648
law 666
subst 651 648 541 665 667
subst 647 648 631 649 668
refl 542
law 670
subst 646 541 631 669 671
subst 556 632 570 645 672
subst 556 570 571 630 673
subst 565 133 5 569 674
subst 556 172 17 564 675
mp 543 554 676
intro 677
mp 553 211 678
intro 679
gen 680
mp 136 548 681
intro 682
dne 683
mp 546 211 684
intro 685
= 107 1
= 107 108
subst 393 1 0 211 438
= 1 653
+ 17 0
add0 17
law 692
refl 691
law 694
subst 690 691 17 693 695
subst 688 0 1 689 696
subst 687 25 5 211 697
mp 37 211 698
intro 699
dne 700
mp 546 211 701
intro 702
mp 132 686 703
intro 704
dne 705
mp 546 211 706
intro 707
gen 708
mp 102 211 709
intro 710
dne 711
intro 712
intro 713
gen 714
gen 715
mp 156 540 716
intro 717
imp 152 89
= 8 122
imp 720 89
all 721
imp 722 89
imp 719 723
all 724
imp 146 725
all 726
imp 92 89
= 8 0
imp 729 89
all 730
imp 731 89
imp 728 732
all 733
ind 146
spec 92 1 211
mp 92 211 736
intro 737
dne 738
intro 739
gen 740
mp 734 735 741
= 25 541
imp 743 89
all 744
imp 745 89
= 8 429
imp 747 89
all 748
imp 749 89
spec 129 1 211
spec 128 17 751
= 165 5
imp 753 89
all 754
imp 755 89
imp 756 89
= 8 164
imp 758 89
all 759
imp 760 89
imp 757 761
spec 762 1 211
= 549 5
imp 764 89
all 765
imp 766 89
= 549 6
imp 768 89
all 769
imp 770 89
imp 756 771
spec 129 17 211
spec 772 1 773
mp 116 774 211
subst 767 133 5 569 775
mp 546 211 776
intro 777
mp 518 763 778
mp 522 752 779
subst 750 133 5 569 780
mp 746 211 781
intro 782
gen 783
mp 136 548 784
intro 785
dne 786
mp 723 211 787
intro 788
= 8 541
imp 790 89
all 791
imp 792 89
spec 92 6 211
subst 793 0 1 689 794
mp 723 211 795
intro 796
mp 132 789 797
intro 798
dne 799
intro 800
gen 801
intro 802
gen 803
mp 727 742 804
mp 147 718 805
intro 806
= 133 0
imp 808 89
= 6 133
imp 810 89
all 811
imp 812 89
imp 809 813
imp 138 814
all 815
= 0 0
imp 817 89
= 0 133
imp 819 89
all 820
imp 821 89
imp 818 822
ind 138
refl 0
law 825
mp 817 211 826
intro 827
dne 828
intro 829
mp 823 824 830
= 133 133
spec 811 1 211
refl 133
law 834
mp 832 833 835
intro 836
intro 837
intro 838
gen 839
mp 816 831 840
mp 139 807 841
intro 842
= 542 122
imp 844 89
all 845
imp 846 89
spec 845 1 211
+ 541 5
= 849 133
= 1 172
refl 25
law 852
subst 851 25 5 211 853
subst 566 5 25 854 568
= 849 1
+ 51 42
s 25
s 172
= 1 859
= 859 1
+ 42 51
+ 5 107
+ 863 51
= 864 1
+ 51 17
+ 1 866
+ 5 575
= 868 639
spec 34 1 211
spec 33 51 870
spec 869 17 871
+ 17 51
+ 1 873
+ 5 648
= 875 8
= 108 472
spec 15 17 211
spec 877 51 878
refl 874
law 880
subst 876 873 866 879 881
+ 863 1
+ 5 108
= 883 884
spec 23 1 211
spec 22 17 886
spec 885 51 887
subst 865 874 867 882 888
subst 865 867 857 872 889
s 42
= 1 864
+ 42 0
s 893
+ 863 0
s 895
= 896 133
add0 42
law 898
refl 894
law 900
subst 897 893 42 899 901
addS 42 0
law 903
subst 865 894 891 902 904
refl 862
law 906
subst 892 862 891 905 907
= 859 133
spec 877 1 878
refl 858
law 911
subst 909 25 42 910 912
subst 861 891 862 908 913
subst 861 862 857 890 914
subst 860 858 857 915 912
+ 866 1
+ 631 5
= 918 1
+ 51 25
+ 51 172
= 921 575
refl 920
law 923
subst 922 25 42 910 924
= 632 580
spec 641 17 642
spec 926 1 927
subst 919 920 857 925 928
= 849 13
= 541 1
= 1 648
= 648 1
s 691
= 654 133
refl 934
law 936
subst 935 691 17 693 937
addS 17 0
law 939
subst 933 934 122 938 940
refl 873
law 942
subst 932 873 122 941 943
subst 931 873 866 879 944
refl 123
law 946
subst 930 122 866 945 947
subst 856 917 857 929 948
subst 856 857 858 916 949
subst 850 25 5 855 950
mp 124 848 951
intro 952
mp 847 211 953
intro 954
gen 955
mp 102 211 956
intro 957
dne 958
intro 959
gen 960
gen 961
mp 130 843 962
intro 963
= 165 17
imp 965 89
all 966
imp 967 89
= 195 107
imp 969 89
all 970
imp 971 89
+ 164 8
= 973 17
spec 970 8 211
+ 166 18
= 976 1
subst 482 108 17 211 491
subst 557 17 108 978 563
= 976 13
= 1 164
+ 166 17
= 1 982
refl 481
law 984
subst 983 481 107 211 985
refl 107
law 987
subst 981 107 481 986 988
+ 5 164
+ 1 990
+ 481 1
+ 982 5
= 1 993
= 993 1
+ 990 1
+ 17 166
+ 997 5
= 998 1
+ 5 583
+ 107 8
= 1001 884
all 1002
spec 34 5 211
spec 1003 1 1004
spec 32 164 1005
+ 5 165
+ 17 271
= 1008 25
+ 1 166
= 195 1010
spec 15 164 211
spec 1011 1 1012
refl 1007
law 1014
subst 1009 165 583 1013 1015
+ 997 1
+ 17 195
= 1017 1018
+ 172 1
= 1020 1001
all 1021
spec 23 5 211
spec 1022 164 1023
spec 1019 1 1024
subst 999 1007 1000 1016 1025
subst 999 1000 991 1006 1026
= 993 13
spec 1011 5 1012
refl 992
law 1030
subst 1028 481 990 1029 1031
subst 995 996 991 1027 1032
subst 994 992 991 1033 1031
+ 164 13
+ 5 17
+ 166 1036
= 1037 1
+ 1 481
+ 5 982
= 1040 8
refl 1039
law 1042
subst 1041 481 990 1029 1043
+ 226 8
+ 5 253
= 1045 1046
all 1047
spec 34 164 211
spec 1048 1 1049
spec 595 5 1050
subst 1038 1039 991 1044 1051
= 976 195
= 25 42
spec 15 5 211
spec 1054 1 1055
refl 973
law 1057
subst 1053 8 13 1056 1058
subst 977 1035 991 1052 1059
subst 977 991 992 1034 1060
subst 980 481 107 989 1061
subst 977 108 17 979 1062
mp 974 975 1063
intro 1064
mp 972 211 1065
intro 1066
gen 1067
mp 111 211 1068
intro 1069
dne 1070
mp 968 211 1071
intro 1072
gen 1073
mp 111 211 1074
intro 1075
dne 1076
intro 1077
intro 1078
gen 1079
gen 1080
gen 1081
mp 121 964 1082
intro 1083
= 611 1
spec 101 0 211
= 691 1
add0 5
law 1088
subst 1087 5 1 211 1089
mp 1085 1086 1090
intro 1091
intro 1092
gen 1093
gen 1094
mp 106 1084 1095
intro 1096
= 603 133
spec 95 51 211
= 1 6
subst 1100 133 575 625 835
subst 608 575 133 1101 605
mp 1098 1099 1102
intro 1103
gen 1104
mp 98 1097 1105
intro 1106
spec 90 1 211
spec 3 1 211
mp 3 1108 1109
intro 1110
gen 1111
mp 93 1107 1112
intro 1113
* 69 133
* 5 133
* 17 1116
= 1115 1117
imp 84 1118
all 1119
* 59 0
* 1 0
* 5 1122
= 1121 1123
ind 84
* 69 0
= 1126 1
= 0 1
* 5 0
* 17 0
= 1130 70
= 1 1129
mul0 1
law 1133
refl 1122
law 1135
subst 1132 1122 0 1134 1136
refl 1129
law 1138
subst 1131 0 1122 1137 1139
= 1 1130
mul0 5
law 1142
subst 1141 1129 0 1143 1139
subst 1128 1129 1123 1140 1144
mul0 59
law 1146
subst 1127 0 1123 1145 1147
mp 1124 1125 1148
* 107 17
* 1150 6
= 1151 1
+ 82 69
* 1150 5
+ 1154 1150
= 1155 1
+ 83 69
* 107 69
+ 1158 1150
= 1159 1
+ 59 5
* 17 1161
+ 69 17
* 107 1163
* 107 1
= 1164 1165
* 17 6
= 1 1167
mulS 5 1
law 1169
refl 1116
law 1171
subst 1168 1116 1161 1170 1172
refl 1162
law 1174
subst 1166 1161 1116 1173 1175
= 1 1164
+ 69 1
* 107 1178
+ 1158 1165
= 1179 1180
* 164 8
* 164 5
* 164 1
+ 1183 1184
= 1182 1185
all 1186
spec 74 17 211
spec 1187 59 1188
spec 1181 5 1189
subst 1177 1162 1157 1190 1175
subst 1160 1162 1117 1176 1191
+ 1 1150
= 1155 1193
refl 1153
law 1195
subst 1194 82 83 211 1196
subst 1156 1157 1117 1192 1197
mulS 69 1
law 1199
subst 1152 1153 1117 1198 1200
intro 1201
gen 1202
mp 1120 1149 1203
gen 1204
gen 1205
mp 87 1114 1206
intro 1207
+ 107 17
* 1209 5
= 1210 1
* 1 18
* 5 1209
= 1213 1
* 1 17
+ 1215 64
* 5 107
* 5 17
+ 1217 1218
= 1219 1
+ 70 64
* 107 5
+ 1222 1218
+ 1222 1
= 1223 1224
spec 66 1 211
spec 65 5 1226
refl 1221
law 1228
subst 1225 64 59 1227 1229
+ 1 1218
= 1219 1231
spec 65 17 1226
refl 1216
law 1234
subst 1232 1215 70 1233 1235
subst 1220 1221 77 1230 1236
* 5 108
+ 1217 59
= 1238 1239
spec 74 1 211
spec 73 17 1241
spec 1240 5 1242
subst 1214 1216 77 1237 1243
* 1209 1
* 1 1209
= 1245 1246
spec 66 18 211
spec 1247 1 1248
subst 1211 1212 77 1244 1249
gen 1250
gen 1251
gen 1252
mp 81 1208 1253
intro 1254
+ 5 133
* 17 1256
* 17 133
+ 69 1258
= 1257 1259
imp 72 1260
all 1261
* 5 609
+ 59 1129
= 1263 1264
ind 72
* 17 611
= 1267 1
= 69 1
+ 59 0
+ 69 0
= 1271 1178
refl 1270
law 1273
subst 1272 0 1129 1144 1274
= 1 1271
add0 59
law 1277
subst 1276 1270 59 1278 1274
subst 1269 1270 1264 1275 1279
= 1267 70
refl 1263
law 1282
subst 1281 609 1 615 1283
subst 1268 59 1264 1280 1284
mp 1265 1266 1285
+ 17 6
* 107 1287
= 1288 1
* 17 9
s 18
* 107 1291
= 1292 1
+ 68 17
* 107 18
+ 1295 107
= 1296 1
+ 71 17
+ 1150 1222
+ 1299 107
= 1300 1
+ 70 17
+ 69 1302
+ 1222 107
+ 1150 1304
+ 1150 1
= 1305 1306
* 107 6
= 1 1308
mulS 17 1
law 1310
refl 1258
law 1312
subst 1309 1258 1302 1311 1313
refl 1303
law 1315
subst 1307 1302 1258 1314 1316
+ 1299 1
+ 1150 1224
= 1318 1319
* 164 107
+ 1321 5
+ 1322 1
+ 1321 8
= 1323 1324
all 1325
spec 23 69 211
spec 1326 70 1327
spec 1320 17 1328
subst 1301 1303 1259 1317 1329
= 1296 472
refl 1294
law 1332
subst 1331 68 71 211 1333
subst 1297 1298 1259 1330 1334
mulS 17 8
law 1336
subst 1293 1294 1259 1335 1337
= 1288 1165
addS 5 1
law 1340
refl 1257
law 1342
subst 1339 1256 9 1341 1343
subst 1289 1290 1259 1338 1344
intro 1345
gen 1346
mp 1262 1286 1347
gen 1348
gen 1349
mp 75 1255 1350
intro 1351
* 133 5
= 1116 1353
imp 65 1354
all 1355
= 1122 48
ind 65
= 1129 1
* 0 5
= 1 1360
spec 49 1 211
refl 48
law 1363
subst 1361 48 0 1362 1364
subst 1359 0 48 1365 1134
mp 1357 1358 1366
= 1167 1
= 1163 1
+ 64 5
* 6 17
= 1 1371
spec 62 1 211
spec 61 5 1373
refl 1353
law 1375
subst 1372 1353 1370 1374 1376
= 1163 42
refl 1161
law 1379
subst 1378 59 64 211 1380
subst 1369 1370 1353 1377 1381
subst 1368 1161 1353 1382 1170
intro 1383
gen 1384
mp 1356 1367 1385
gen 1386
mp 67 1352 1387
intro 1388
* 6 133
+ 1116 133
= 1390 1391
imp 61 1392
all 1393
* 133 0
+ 1122 0
= 1395 1396
ind 61
* 6 0
= 1399 1
+ 1129 0
= 1 1401
add0 1122
law 1403
refl 1396
law 1405
subst 1402 1396 1122 1404 1406
subst 1128 1122 1396 1407 1137
mul0 133
law 1409
subst 1400 0 1396 1408 1410
mp 1397 1398 1411
* 122 6
= 1413 1
+ 58 6
* 122 5
+ 1416 122
= 1417 1
+ 60 6
+ 69 5
+ 1420 122
= 1421 1
+ 60 5
s 1423
+ 1420 17
s 1425
= 1426 1
+ 1161 1
s 1428
+ 1163 5
s 1430
= 1431 1
+ 1161 133
+ 1163 6
+ 1 6
= 1434 1435
refl 1433
law 1437
subst 1436 1161 1116 1173 1438
= 1 1434
addS 1161 1
law 1441
subst 1440 1433 1429 1442 1438
subst 1432 1433 1391 1439 1443
= 1426 133
+ 1420 1
+ 1178 5
= 1446 1447
+ 1150 5
+ 1449 1
+ 1306 5
= 1450 1451
all 1452
spec 29 59 211
spec 1453 1 1454
spec 1448 5 1455
refl 1424
law 1457
subst 1445 1423 1428 1456 1458
subst 1427 1429 1391 1444 1459
addS 60 5
law 1461
subst 1422 1424 1391 1460 1462
+ 1 122
= 1417 1464
refl 1415
law 1466
subst 1465 58 60 211 1467
subst 1418 1419 1391 1463 1468
mulS 6 1
law 1470
subst 1414 1415 1391 1469 1471
intro 1472
gen 1473
mp 1394 1412 1474
gen 1475
mp 63 1389 1476
intro 1477
* 51 133
= 1479 133
imp 56 1480
all 1481
* 51 0
= 1483 0
ind 56
mul0 51
law 1486
mp 1484 1485 1487
* 51 6
= 1489 1
+ 55 51
* 51 5
+ 1492 51
= 1493 1
+ 55 0
s 1495
+ 1492 0
s 1497
= 1498 1
s 55
s 1492
= 1501 133
refl 1500
law 1503
subst 1502 55 1 211 1504
= 1498 133
add0 55
law 1507
refl 1496
law 1509
subst 1506 1495 55 1508 1510
subst 1499 1500 133 1505 1511
addS 55 0
law 1513
subst 1494 1496 133 1512 1514
mulS 51 1
law 1516
subst 1490 1491 133 1515 1517
intro 1518
gen 1519
mp 1482 1488 1520
mp 57 1478 1521
intro 1522
* 5 51
= 1524 1
+ 1122 1
+ 1129 5
= 1527 1
= 1527 13
refl 1526
law 1530
subst 1529 1122 0 1134 1531
subst 1528 2 1 1109 1532
mulS 1 0
law 1534
subst 1525 1526 1 1533 1535
gen 1536
mp 54 1523 1537
intro 1538
* 0 133
= 1540 0
imp 49 1541
all 1542
* 0 0
= 1544 0
ind 49
mul0 0
law 1547
mp 1545 1546 1548
* 0 6
= 1550 1
+ 48 0
+ 1360 0
= 1553 1
add0 48
law 1555
subst 1554 48 0 211 1556
mulS 0 1
law 1558
subst 1551 1552 0 1557 1559
intro 1560
gen 1561
mp 1543 1549 1562
mp 50 1539 1563
intro 1564
= 108 25
= 107 17
imp 1566 1567
= 165 8
= 164 5
imp 1569 1570
all 1571
spec 40 17 211
spec 1572 5 1573
spec 1568 1 1574
= 172 1
= 863 1
spec 14 5 604
subst 1577 13 8 1578 211
subst 1576 42 8 1579 910
mp 36 1575 1580
intro 1581
gen 1582
gen 1583
gen 1584
mp 47 1565 1585
intro 1586
+ 17 133
= 1588 1256
imp 1589 37
imp 38 1590
all 1591
= 611 609
imp 1593 99
ind 38
subst 1087 609 1 615 211
= 1 691
refl 611
law 1598
subst 1597 611 5 1089 1599
subst 262 611 1 1596 1600
intro 1601
mp 1594 1595 1602
= 858 9
inj 25 8
law 1605
+ 107 6
= 1607 1
subst 1608 1256 9 1341 211
= 1 1607
addS 17 1
law 1611
refl 1588
law 1613
subst 1610 1588 858 1612 1614
subst 861 1588 9 1609 1615
mp 1604 1606 1616
mp 36 211 1617
intro 1618
intro 1619
gen 1620
mp 1592 1603 1621
gen 1622
gen 1623
mp 41 1587 1624
intro 1625
+ 107 18
= 1627 1
+ 1209 5
= 1629 1
+ 1036 1
+ 17 107
+ 1632 1
+ 17 108
= 1633 1634
spec 1022 17 1023
spec 1635 1 1636
= 1629 13
spec 877 5 878
refl 19
law 1640
subst 1638 18 1036 1639 1641
subst 1630 1631 31 1637 1642
= 1 1629
+ 1209 1
+ 107 25
= 1645 1646
= 992 973
all 1648
spec 23 17 211
spec 1649 5 1650
spec 1647 1 1651
subst 1644 19 20 1652 1641
subst 1628 19 31 1643 1653
gen 1654
gen 1655
gen 1656
mp 35 1626 1657
intro 1658
+ 17 13
+ 172 17
= 1 1661
spec 1649 1 1650
spec 1021 5 1663
refl 26
law 1665
subst 1662 26 1660 1664 1666
= 1627 108
refl 20
law 1669
subst 1668 8 13 1056 1670
subst 1628 1660 26 1667 1671
subst 1630 20 26 1672 1652
gen 1673
gen 1674
gen 1675
mp 30 1659 1676
intro 1677
+ 18 133
+ 17 1256
= 1679 1680
imp 21 1681
all 1682
+ 8 0
+ 5 609
= 1684 1685
ind 21
+ 18 0
= 1688 1
= 18 25
= 1 611
refl 609
law 1692
subst 1691 609 1 615 1693
refl 8
law 1695
subst 1690 1 609 1694 1696
add0 8
law 1698
subst 1689 8 1685 1697 1699
mp 1686 1687 1700
+ 1209 6
= 1702 1
s 19
s 1629
= 1705 1
s 20
s 1627
= 1708 1
+ 17 9
+ 107 1291
= 1711 108
= 1 1287
refl 1256
law 1714
subst 1713 1256 9 1341 1715
refl 1710
law 1717
subst 1712 9 1256 1716 1718
= 1 1711
addS 17 8
law 1721
subst 1720 1710 1707 1722 1718
subst 1709 1710 1680 1719 1723
= 1705 133
refl 1704
law 1726
subst 1725 19 20 211 1727
subst 1706 1707 1680 1724 1728
addS 18 1
law 1730
subst 1703 1704 1680 1729 1731
intro 1732
gen 1733
mp 1683 1701 1734
gen 1735
gen 1736
mp 24 1678 1737
intro 1738
+ 133 5
= 1256 1740
imp 14 1741
all 1742
= 609 2
ind 14
+ 0 5
= 1 1746
refl 2
law 1748
subst 1747 2 1 1109 1749
subst 1085 1 2 1750 615
mp 1744 1745 1751
= 1287 1
= 1291 1
s 13
+ 6 17
= 1 1756
spec 11 1 211
spec 10 5 1758
refl 1740
law 1760
subst 1757 1740 1755 1759 1761
= 1291 133
refl 9
law 1764
subst 1763 8 13 211 1765
subst 1754 1755 1740 1762 1766
subst 1753 9 1740 1767 1341
intro 1768
gen 1769
mp 1743 1752 1770
gen 1771
mp 16 1739 1772
intro 1773
+ 6 133
s 1256
= 1775 1776
imp 10 1777
all 1778
+ 133 0
= 1780 610
ind 10
+ 6 0
= 1783 1
subst 810 1 609 1694 835
add0 133
law 1786
subst 1784 133 610 1785 1787
mp 1781 1782 1788
+ 122 6
= 1790 1
s 7
+ 122 5
s 1793
= 1794 1
s 9
s 1291
= 1797 133
refl 1796
law 1799
subst 1798 9 1256 1716 1800
= 1794 133
refl 1792
law 1803
subst 1802 7 9 211 1804
subst 1795 1796 1776 1801 1805
addS 6 1
law 1807
subst 1791 1792 1776 1806 1808
intro 1809
gen 1810
mp 1779 1789 1811
gen 1812
mp 12 1774 1813
intro 1814
+ 0 133
= 1816 133
imp 3 1817
all 1818
+ 0 0
= 1820 0
ind 3
add0 0
law 1823
mp 1821 1822 1824
+ 0 6
= 1826 1
s 2
s 1746
= 1829 133
refl 1828
law 1831
subst 1830 2 1 211 1832
addS 0 1
law 1834
subst 1827 1828 133 1833 1835
intro 1836
gen 1837
mp 1819 1825 1838
mp 4 1815 1839"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 2
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 2 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((((∀ n5 : Nat, (((n1 + n5) = n0) → False)) → False) → (((n2 = (Nat.succ 0)) → (((n1 + n3) = n0) → False)) → False)) → ((((∀ n5 : Nat, ((((Nat.succ n0) + n5) = n1) → False)) → False) → (((n2 = 0) → ((n3 = 0) → False)) → False)) → False)) → False) → ((((((∀ n5 : Nat, (((n1 + n5) = n0) → False)) → False) → ((n1 + n4) = n0)) → ((((∀ n5 : Nat, (((n0 + n5) = n1) → False)) → False) → (n4 = 0)) → False)) → False) → (((∀ n5 : Nat, (((n1 + n5) = n0) → False)) → False) → (((n2 = (Nat.succ 0)) → ((n3 = n4) → False)) → False))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((∃ n5 : Nat, ((n1 + n5) = n0)) → ((n2 = (Nat.succ 0)) ∧ ((n1 + n3) = n0))) ∧ ((∃ n5 : Nat, (((Nat.succ n0) + n5) = n1)) → ((n2 = 0) ∧ (n3 = 0)))) → ((((∃ n5 : Nat, ((n1 + n5) = n0)) → ((n1 + n4) = n0)) ∧ ((∃ n5 : Nat, ((n0 + n5) = n1)) → (n4 = 0))) → ((∃ n5 : Nat, ((n1 + n5) = n0)) → ((n2 = (Nat.succ 0)) ∧ (n3 = n4)))))))))) :=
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
