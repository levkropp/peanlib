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
v n0
+ 0 1
v n4
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n1
z
s 10
= 9 11
v n2
+ 13 1
= 14 0
imp 15 5
imp 12 16
imp 17 5
imp 8 18
s 3
+ 20 1
= 21 0
imp 22 5
all 23
imp 24 5
= 9 10
= 1 10
imp 27 5
imp 26 28
imp 29 5
imp 25 30
imp 31 5
imp 19 32
imp 33 5
imp 26 25
imp 25 26
imp 36 5
imp 35 37
imp 38 5
imp 34 39
all 40
all 41
all 42
all 43"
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
= 5 1
= 25 5
imp 95 89
all 96
imp 97 89
imp 94 98
all 99
all 100
v n3
+ 102 1
= 103 17
imp 104 89
all 105
imp 106 89
= 103 5
imp 108 89
all 109
imp 110 89
imp 98 111
imp 107 112
all 113
all 114
all 115
s 17
+ 117 1
= 118 6
imp 119 89
all 120
imp 121 89
imp 98 122
all 123
all 124
= 7 5
imp 126 89
all 127
imp 128 89
imp 129 89
all 130
= 118 5
imp 132 89
all 133
imp 134 89
imp 94 89
imp 135 136
all 137
all 138
= 1 0
imp 140 89
s 1
= 5 142
imp 143 89
all 144
imp 145 89
imp 141 146
all 147
imp 98 89
= 8 17
imp 150 89
all 151
imp 152 89
imp 149 153
all 154
all 155
imp 136 135
imp 98 157
all 158
all 159
+ 51 1
= 161 6
imp 162 89
all 163
imp 164 89
all 165
= 7 17
imp 167 89
all 168
imp 169 89
imp 149 170
all 171
all 172
imp 135 89
imp 174 153
all 175
all 176
v n4
s 178
+ 179 1
= 180 102
imp 181 89
all 182
imp 183 89
= 5 0
imp 184 185
imp 185 184
hyp
imp 184 89
= 0 51
= 161 51
imp 191 89
all 192
imp 193 89
= 161 5
imp 195 89
all 196
imp 197 89
= 0 1
imp 199 89
imp 198 200
spec 138 0 188
spec 201 51 202
spec 165 0 188
mp 194 203 204
= 5 51
= 25 102
imp 207 89
imp 206 208
= 103 178
imp 210 89
all 211
imp 212 89
imp 209 89
imp 213 214
imp 185 141
imp 216 89
imp 184 217
imp 218 89
imp 215 219
mp 215 188 188
intro 221
intro 222
mp 220 188 223
intro 224
dne 225
v n5
s 227
+ 228 1
= 229 5
imp 230 89
all 231
imp 232 89
imp 233 89
= 8 227
imp 235 89
all 236
imp 237 89
imp 234 238
spec 176 102 188
spec 239 17 240
mp 189 241 188
mp 213 226 242
mp 206 188 188
intro 244
intro 245
mp 209 243 246
intro 247
dne 248
= 1 17
refl 5
law 251
subst 250 5 0 188 252
subst 199 5 51 249 253
mp 190 205 254
intro 255
dne 256
mp 184 188 257
intro 258
mp 184 188 188
intro 260
mp 189 259 261
intro 262
dne 263
intro 264
mp 187 188 265
mp 218 188 188
intro 267
intro 268
mp 220 188 269
intro 270
dne 271
mp 184 272 188
mp 185 188 188
intro 274
intro 275
mp 216 273 276
intro 277
dne 278
intro 279
mp 186 266 280
intro 281
intro 282
gen 283
gen 284
gen 285
gen 286
intro 287
imp 153 89
spec 172 1 188
spec 171 5 290
mp 289 291 188
mp 135 188 292
intro 293
dne 294
intro 295
gen 296
gen 297
mp 177 288 298
intro 299
= 1 5
imp 301 89
spec 159 1 188
spec 158 5 303
imp 111 89
= 8 102
imp 306 89
all 307
imp 308 89
imp 305 309
spec 155 5 188
spec 310 1 311
mp 149 312 188
mp 153 304 313
= 17 1
imp 315 111
spec 100 5 188
spec 316 1 317
refl 1
law 319
subst 301 1 5 188 320
mp 94 318 321
mp 98 188 322
intro 323
mp 302 314 324
intro 325
gen 326
gen 327
mp 173 300 328
intro 329
imp 92 165
spec 124 0 188
spec 331 1 332
spec 92 1 188
mp 92 333 334
gen 335
mp 166 330 336
intro 337
s 102
+ 339 1
= 340 17
imp 341 89
all 342
imp 343 89
spec 147 1 188
mp 141 345 188
spec 182 1 188
+ 179 5
= 348 1
+ 102 5
= 1 102
+ 178 17
= 1 352
refl 350
law 354
subst 353 350 17 188 355
refl 17
law 357
subst 351 17 350 356 358
+ 178 1
= 348 360
subst 250 5 142 188 252
+ 1 102
+ 51 363
+ 102 142
+ 178 6
= 1 366
= 366 1
+ 102 161
+ 51 5
+ 178 370
= 371 1
+ 51 103
+ 178 5
+ 51 374
= 375 161
+ 1 178
= 360 377
spec 15 102 188
spec 378 1 379
refl 373
law 381
subst 376 103 363 380 382
+ 178 161
+ 51 360
= 384 385
+ 227 8
+ 227 1
+ 5 388
= 387 389
all 390
spec 34 102 188
spec 391 51 392
spec 386 1 393
subst 372 373 364 383 394
= 366 360
= 6 1
+ 1 51
spec 15 1 188
spec 14 51 399
+ 5 51
= 1 401
= 401 1
+ 1 0
s 404
+ 5 0
s 406
= 407 142
add0 1
law 409
refl 405
law 411
subst 408 404 1 410 412
addS 1 0
law 414
subst 403 405 142 413 415
refl 398
law 417
subst 402 398 142 416 418
subst 397 398 161 400 419
refl 365
law 421
subst 396 142 161 420 422
subst 368 369 364 395 423
subst 367 365 364 424 422
+ 51 102
+ 426 1
+ 51 178
+ 428 5
= 429 1
+ 428 1
= 431 385
+ 370 1
+ 51 8
= 433 434
all 435
spec 23 51 188
spec 436 102 437
spec 432 1 438
subst 430 373 364 383 439
= 348 13
= 179 1
+ 102 51
spec 378 51 379
+ 178 51
= 1 445
= 445 1
+ 102 0
s 448
+ 178 0
s 450
= 451 142
add0 102
law 453
refl 449
law 455
subst 452 448 102 454 456
addS 102 0
law 458
subst 447 449 339 457 459
refl 443
law 461
subst 446 443 339 460 462
subst 442 443 426 444 463
refl 340
law 465
subst 441 339 426 464 466
subst 349 427 364 440 467
subst 349 364 365 425 468
subst 361 142 5 362 469
subst 349 350 17 359 470
mp 341 347 471
intro 472
mp 184 188 473
intro 474
gen 475
mp 145 346 476
intro 477
dne 478
mp 344 188 479
intro 480
= 102 1
= 102 103
subst 301 1 0 188 320
= 1 448
+ 17 0
add0 17
law 487
refl 486
law 489
subst 485 486 17 488 490
subst 483 0 1 484 491
subst 482 25 5 188 492
mp 37 188 493
intro 494
dne 495
mp 344 188 496
intro 497
mp 141 481 498
intro 499
dne 500
mp 344 188 501
intro 502
gen 503
mp 97 188 504
intro 505
dne 506
intro 507
intro 508
gen 509
gen 510
mp 160 338 511
intro 512
= 8 117
imp 514 89
all 515
imp 516 89
imp 174 517
all 518
imp 155 519
all 520
imp 92 89
= 8 0
imp 523 89
all 524
imp 525 89
imp 522 526
all 527
ind 155
mp 92 188 334
intro 530
dne 531
intro 532
gen 533
mp 528 529 534
= 25 339
imp 536 89
all 537
imp 538 89
= 8 179
imp 540 89
all 541
imp 542 89
spec 124 1 188
spec 123 17 544
= 360 5
imp 546 89
all 547
imp 548 89
imp 549 89
= 8 178
imp 551 89
all 552
imp 553 89
imp 550 554
spec 555 1 188
= 180 5
imp 557 89
all 558
imp 559 89
= 180 6
imp 561 89
all 562
imp 563 89
imp 549 564
spec 124 17 188
spec 565 1 566
mp 111 567 188
subst 560 142 5 362 568
mp 344 188 569
intro 570
mp 305 556 571
mp 309 545 572
subst 543 142 5 362 573
mp 539 188 574
intro 575
gen 576
mp 145 346 577
intro 578
dne 579
mp 517 188 580
intro 581
= 8 339
imp 583 89
all 584
imp 585 89
spec 92 6 188
subst 586 0 1 484 587
mp 517 188 588
intro 589
mp 141 582 590
intro 591
dne 592
intro 593
gen 594
intro 595
gen 596
mp 521 535 597
mp 156 513 598
intro 599
= 142 0
imp 601 89
= 6 142
imp 603 89
all 604
imp 605 89
imp 602 606
imp 147 607
all 608
= 0 0
imp 610 89
= 0 142
imp 612 89
all 613
imp 614 89
imp 611 615
ind 147
refl 0
law 618
mp 610 188 619
intro 620
dne 621
intro 622
mp 616 617 623
= 142 142
spec 604 1 188
refl 142
law 627
mp 625 626 628
intro 629
intro 630
intro 631
gen 632
mp 609 624 633
mp 148 600 634
intro 635
= 118 17
imp 637 89
all 638
imp 639 89
spec 130 5 188
= 340 5
imp 642 89
all 643
imp 644 89
imp 98 645
imp 344 646
= 180 17
imp 648 89
all 649
imp 650 89
imp 98 560
imp 651 652
all 653
spec 115 6 188
spec 654 1 655
spec 647 5 656
mp 135 657 188
spec 100 1 188
spec 99 5 659
subst 250 5 1 188 252
mp 301 660 661
mp 153 658 662
mp 640 641 663
intro 664
intro 665
gen 666
gen 667
mp 139 636 668
intro 669
nz 1
law 671
+ 5 142
= 673 406
+ 1 6
= 675 404
= 6 0
imp 676 677
+ 1 117
= 679 13
= 117 5
imp 680 681
all 682
spec 46 142 188
spec 683 0 684
spec 678 5 685
+ 17 6
= 687 1
+ 117 5
= 689 1
= 1 486
add0 5
law 692
refl 406
law 694
subst 691 406 5 693 695
subst 690 5 406 696 188
+ 51 13
= 1 689
+ 51 17
+ 700 5
= 701 1
+ 51 18
= 703 161
= 25 42
spec 15 5 188
spec 705 1 706
refl 434
law 708
subst 704 8 13 707 709
+ 700 1
+ 51 25
= 711 712
spec 436 5 437
spec 713 1 714
subst 702 434 698 710 715
= 689 13
= 117 1
spec 705 51 706
+ 17 51
= 1 720
= 720 1
s 486
= 723 142
refl 407
law 725
subst 724 406 5 693 726
addS 5 0
law 728
subst 722 407 6 727 729
refl 401
law 731
subst 721 401 6 730 732
subst 718 401 370 719 733
refl 7
law 735
subst 717 6 370 734 736
subst 690 433 698 716 737
subst 699 7 698 738 736
+ 5 161
+ 17 370
= 741 1
+ 17 161
= 743 712
+ 102 8
+ 5 103
= 745 746
all 747
spec 34 5 188
spec 748 51 749
spec 744 1 750
subst 742 434 698 710 751
= 687 25
refl 673
law 754
subst 753 142 161 420 755
subst 688 740 698 752 756
subst 688 698 7 739 757
subst 688 7 406 697 758
mp 674 686 759
mp 601 672 760
mp 89 188 761
intro 762
gen 763
mp 128 188 764
intro 765
dne 766
intro 767
gen 768
mp 131 670 769
intro 770
= 340 117
imp 772 89
all 773
imp 774 89
spec 773 1 188
+ 339 5
= 777 142
= 1 350
refl 25
law 780
subst 779 25 5 188 781
subst 250 5 25 782 252
= 777 1
+ 51 42
s 25
s 350
= 1 787
= 787 1
+ 42 51
+ 5 102
+ 791 51
= 792 1
+ 1 700
= 740 434
spec 34 1 188
spec 33 51 796
spec 795 17 797
+ 1 720
+ 5 443
= 800 8
= 103 363
spec 15 17 188
spec 802 51 803
refl 799
law 805
subst 801 720 700 804 806
+ 791 1
= 808 746
spec 23 1 188
spec 22 17 810
spec 809 51 811
subst 793 799 794 807 812
subst 793 794 785 798 813
s 42
= 1 792
+ 42 0
s 817
+ 791 0
s 819
= 820 142
add0 42
law 822
refl 818
law 824
subst 821 817 42 823 825
addS 42 0
law 827
subst 793 818 815 826 828
refl 790
law 830
subst 816 790 815 829 831
= 787 142
spec 802 1 803
refl 786
law 835
subst 833 25 42 834 836
subst 789 815 790 832 837
subst 789 790 785 814 838
subst 788 786 785 839 836
+ 426 5
= 841 1
+ 51 350
= 843 161
refl 712
law 845
subst 844 25 42 834 846
= 427 373
spec 436 17 437
spec 848 1 849
subst 842 712 785 847 850
= 777 13
= 339 1
= 1 443
= 443 1
= 449 142
refl 723
law 857
subst 856 486 17 488 858
addS 17 0
law 860
subst 855 723 117 859 861
refl 720
law 863
subst 854 720 117 862 864
subst 853 720 700 804 865
refl 118
law 867
subst 852 117 700 866 868
subst 784 711 785 851 869
subst 784 785 786 840 870
subst 778 25 5 783 871
mp 119 776 872
intro 873
mp 775 188 874
intro 875
gen 876
mp 97 188 877
intro 878
dne 879
intro 880
gen 881
gen 882
mp 125 771 883
intro 884
= 360 17
imp 886 89
all 887
imp 888 89
= 388 102
imp 890 89
all 891
imp 892 89
+ 178 8
= 894 17
spec 891 8 188
+ 227 18
= 897 1
= 1 374
refl 103
law 900
subst 899 103 17 188 901
subst 351 17 103 902 358
= 897 13
= 1 178
+ 227 17
= 1 906
refl 374
law 908
subst 907 374 102 188 909
refl 102
law 911
subst 905 102 374 910 912
+ 5 178
+ 1 914
+ 374 1
+ 906 5
= 1 917
= 917 1
+ 914 1
+ 17 227
+ 921 5
= 922 1
+ 5 377
spec 748 1 749
spec 32 178 925
+ 5 360
+ 227 5
+ 17 928
= 929 25
+ 1 227
= 388 931
spec 15 178 188
spec 932 1 933
refl 927
law 935
subst 930 360 377 934 936
+ 921 1
+ 17 388
= 938 939
+ 350 1
= 941 745
all 942
spec 23 5 188
spec 943 178 944
spec 940 1 945
subst 923 927 924 937 946
subst 923 924 915 926 947
= 917 13
spec 932 5 933
refl 916
law 951
subst 949 374 914 950 952
subst 919 920 915 948 953
subst 918 916 915 954 952
+ 178 13
+ 5 17
+ 227 957
= 958 1
+ 1 374
+ 5 906
= 961 8
refl 960
law 963
subst 962 374 914 950 964
v n6
+ 966 8
+ 966 1
+ 5 968
= 967 969
all 970
spec 34 178 188
spec 971 1 972
spec 390 5 973
subst 959 960 915 965 974
= 897 388
refl 894
law 977
subst 976 8 13 707 978
subst 898 956 915 975 979
subst 898 915 916 955 980
subst 904 374 102 913 981
subst 898 103 17 903 982
mp 895 896 983
intro 984
mp 893 188 985
intro 986
gen 987
mp 106 188 988
intro 989
dne 990
mp 889 188 991
intro 992
gen 993
mp 106 188 994
intro 995
dne 996
intro 997
intro 998
gen 999
gen 1000
gen 1001
mp 116 885 1002
intro 1003
= 406 1
spec 96 0 188
= 486 1
subst 1007 5 1 188 693
mp 1005 1006 1008
intro 1009
intro 1010
gen 1011
gen 1012
mp 101 1004 1013
intro 1014
spec 90 1 188
spec 3 1 188
mp 3 1016 1017
intro 1018
gen 1019
mp 93 1015 1020
intro 1021
* 69 142
* 5 142
* 17 1024
= 1023 1025
imp 84 1026
all 1027
* 59 0
* 1 0
* 5 1030
= 1029 1031
ind 84
* 69 0
= 1034 1
* 5 0
* 17 0
= 1037 70
= 1 1036
mul0 1
law 1040
refl 1030
law 1042
subst 1039 1030 0 1041 1043
refl 1036
law 1045
subst 1038 0 1030 1044 1046
= 1 1037
mul0 5
law 1049
subst 1048 1036 0 1050 1046
subst 199 1036 1031 1047 1051
mul0 59
law 1053
subst 1035 0 1031 1052 1054
mp 1032 1033 1055
* 102 17
* 1057 6
= 1058 1
+ 82 69
* 1057 5
+ 1061 1057
= 1062 1
+ 83 69
* 102 69
+ 1065 1057
= 1066 1
+ 59 5
* 17 1068
+ 69 17
* 102 1070
* 102 1
= 1071 1072
* 17 6
= 1 1074
mulS 5 1
law 1076
refl 1024
law 1078
subst 1075 1024 1068 1077 1079
refl 1069
law 1081
subst 1073 1068 1024 1080 1082
= 1 1071
+ 69 1
* 102 1085
+ 1065 1072
= 1086 1087
* 178 8
* 178 5
* 178 1
+ 1090 1091
= 1089 1092
all 1093
spec 74 17 188
spec 1094 59 1095
spec 1088 5 1096
subst 1084 1069 1064 1097 1082
subst 1067 1069 1025 1083 1098
+ 1 1057
= 1062 1100
refl 1060
law 1102
subst 1101 82 83 188 1103
subst 1063 1064 1025 1099 1104
mulS 69 1
law 1106
subst 1059 1060 1025 1105 1107
intro 1108
gen 1109
mp 1028 1056 1110
gen 1111
gen 1112
mp 87 1022 1113
intro 1114
+ 102 17
* 1116 5
= 1117 1
* 1 18
* 5 1116
= 1120 1
* 1 17
+ 1122 64
* 5 102
* 5 17
+ 1124 1125
= 1126 1
+ 70 64
* 102 5
+ 1129 1125
+ 1129 1
= 1130 1131
spec 66 1 188
spec 65 5 1133
refl 1128
law 1135
subst 1132 64 59 1134 1136
+ 1 1125
= 1126 1138
spec 65 17 1133
refl 1123
law 1141
subst 1139 1122 70 1140 1142
subst 1127 1128 77 1137 1143
* 5 103
+ 1124 59
= 1145 1146
spec 74 1 188
spec 73 17 1148
spec 1147 5 1149
subst 1121 1123 77 1144 1150
* 1116 1
* 1 1116
= 1152 1153
spec 66 18 188
spec 1154 1 1155
subst 1118 1119 77 1151 1156
gen 1157
gen 1158
gen 1159
mp 81 1115 1160
intro 1161
* 17 673
* 17 142
+ 69 1164
= 1163 1165
imp 72 1166
all 1167
* 5 404
+ 59 1036
= 1169 1170
ind 72
* 17 406
= 1173 1
= 69 1
+ 59 0
+ 69 0
= 1177 1085
refl 1176
law 1179
subst 1178 0 1036 1051 1180
= 1 1177
add0 59
law 1183
subst 1182 1176 59 1184 1180
subst 1175 1176 1170 1181 1185
= 1173 70
refl 1169
law 1188
subst 1187 404 1 410 1189
subst 1174 59 1170 1186 1190
mp 1171 1172 1191
* 102 687
= 1193 1
* 17 9
s 18
* 102 1196
= 1197 1
+ 68 17
* 102 18
+ 1200 102
= 1201 1
+ 71 17
+ 1057 1129
+ 1204 102
= 1205 1
+ 70 17
+ 69 1207
+ 1129 102
+ 1057 1209
+ 1057 1
= 1210 1211
* 102 6
= 1 1213
mulS 17 1
law 1215
refl 1164
law 1217
subst 1214 1164 1207 1216 1218
refl 1208
law 1220
subst 1212 1207 1164 1219 1221
+ 1204 1
+ 1057 1131
= 1223 1224
* 178 102
+ 1226 5
+ 1227 1
+ 1226 8
= 1228 1229
all 1230
spec 23 69 188
spec 1231 70 1232
spec 1225 17 1233
subst 1206 1208 1165 1222 1234
= 1201 363
refl 1199
law 1237
subst 1236 68 71 188 1238
subst 1202 1203 1165 1235 1239
mulS 17 8
law 1241
subst 1198 1199 1165 1240 1242
= 1193 1072
addS 5 1
law 1245
refl 1163
law 1247
subst 1244 673 9 1246 1248
subst 1194 1195 1165 1243 1249
intro 1250
gen 1251
mp 1168 1192 1252
gen 1253
gen 1254
mp 75 1162 1255
intro 1256
* 142 5
= 1024 1258
imp 65 1259
all 1260
= 1030 48
ind 65
= 1036 1
* 0 5
= 1 1265
spec 49 1 188
refl 48
law 1268
subst 1266 48 0 1267 1269
subst 1264 0 48 1270 1041
mp 1262 1263 1271
= 1074 1
= 1070 1
+ 64 5
* 6 17
= 1 1276
spec 62 1 188
spec 61 5 1278
refl 1258
law 1280
subst 1277 1258 1275 1279 1281
= 1070 42
refl 1068
law 1284
subst 1283 59 64 188 1285
subst 1274 1275 1258 1282 1286
subst 1273 1068 1258 1287 1077
intro 1288
gen 1289
mp 1261 1272 1290
gen 1291
mp 67 1257 1292
intro 1293
* 6 142
+ 1024 142
= 1295 1296
imp 61 1297
all 1298
* 142 0
+ 1030 0
= 1300 1301
ind 61
* 6 0
= 1304 1
+ 1036 0
= 1 1306
add0 1030
law 1308
refl 1301
law 1310
subst 1307 1301 1030 1309 1311
subst 199 1030 1301 1312 1044
mul0 142
law 1314
subst 1305 0 1301 1313 1315
mp 1302 1303 1316
* 117 6
= 1318 1
+ 58 6
* 117 5
+ 1321 117
= 1322 1
+ 60 6
+ 69 5
+ 1325 117
= 1326 1
+ 60 5
s 1328
+ 1325 17
s 1330
= 1331 1
+ 1068 1
s 1333
+ 1070 5
s 1335
= 1336 1
+ 1068 142
+ 1070 6
= 1339 675
refl 1338
law 1341
subst 1340 1068 1024 1080 1342
= 1 1339
addS 1068 1
law 1345
subst 1344 1338 1334 1346 1342
subst 1337 1338 1296 1343 1347
= 1331 142
+ 1325 1
+ 1085 5
= 1350 1351
+ 1057 5
+ 1353 1
+ 1211 5
= 1354 1355
all 1356
spec 29 59 188
spec 1357 1 1358
spec 1352 5 1359
refl 1329
law 1361
subst 1349 1328 1333 1360 1362
subst 1332 1334 1296 1348 1363
addS 60 5
law 1365
subst 1327 1329 1296 1364 1366
= 1322 679
refl 1320
law 1369
subst 1368 58 60 188 1370
subst 1323 1324 1296 1367 1371
mulS 6 1
law 1373
subst 1319 1320 1296 1372 1374
intro 1375
gen 1376
mp 1299 1317 1377
gen 1378
mp 63 1294 1379
intro 1380
* 51 142
= 1382 142
imp 56 1383
all 1384
* 51 0
= 1386 0
ind 56
mul0 51
law 1389
mp 1387 1388 1390
* 51 6
= 1392 1
+ 55 51
* 51 5
+ 1395 51
= 1396 1
+ 55 0
s 1398
+ 1395 0
s 1400
= 1401 1
s 55
s 1395
= 1404 142
refl 1403
law 1406
subst 1405 55 1 188 1407
= 1401 142
add0 55
law 1410
refl 1399
law 1412
subst 1409 1398 55 1411 1413
subst 1402 1403 142 1408 1414
addS 55 0
law 1416
subst 1397 1399 142 1415 1417
mulS 51 1
law 1419
subst 1393 1394 142 1418 1420
intro 1421
gen 1422
mp 1385 1391 1423
mp 57 1381 1424
intro 1425
* 5 51
= 1427 1
+ 1030 1
+ 1036 5
= 1430 1
= 1430 13
refl 1429
law 1433
subst 1432 1030 0 1041 1434
subst 1431 2 1 1017 1435
mulS 1 0
law 1437
subst 1428 1429 1 1436 1438
gen 1439
mp 54 1426 1440
intro 1441
* 0 142
= 1443 0
imp 49 1444
all 1445
* 0 0
= 1447 0
ind 49
mul0 0
law 1450
mp 1448 1449 1451
* 0 6
= 1453 1
+ 48 0
+ 1265 0
= 1456 1
add0 48
law 1458
subst 1457 48 0 188 1459
mulS 0 1
law 1461
subst 1454 1455 0 1460 1462
intro 1463
gen 1464
mp 1446 1452 1465
mp 50 1442 1466
intro 1467
= 103 25
= 102 17
imp 1469 1470
= 360 8
= 178 5
imp 1472 1473
all 1474
spec 40 17 188
spec 1475 5 1476
spec 1471 1 1477
= 350 1
= 791 1
spec 14 5 399
subst 1480 13 8 1481 188
subst 1479 42 8 1482 834
mp 36 1478 1483
intro 1484
gen 1485
gen 1486
gen 1487
mp 47 1468 1488
intro 1489
+ 17 142
= 1491 673
imp 1492 37
imp 38 1493
all 1494
= 406 404
imp 1496 94
ind 38
subst 1007 404 1 410 188
subst 315 406 1 1499 696
intro 1500
mp 1497 1498 1501
= 786 9
inj 25 8
law 1504
+ 102 6
= 1506 1
subst 1507 673 9 1246 188
= 1 1506
addS 17 1
law 1510
refl 1491
law 1512
subst 1509 1491 786 1511 1513
subst 789 1491 9 1508 1514
mp 1503 1505 1515
mp 36 188 1516
intro 1517
intro 1518
gen 1519
mp 1495 1502 1520
gen 1521
gen 1522
mp 41 1490 1523
intro 1524
+ 102 18
= 1526 1
+ 1116 5
= 1528 1
+ 957 1
+ 17 102
+ 1531 1
+ 17 103
= 1532 1533
spec 943 17 944
spec 1534 1 1535
= 1528 13
spec 802 5 803
refl 19
law 1539
subst 1537 18 957 1538 1540
subst 1529 1530 31 1536 1541
= 1 1528
+ 1116 1
+ 102 25
= 1544 1545
= 916 894
all 1547
spec 23 17 188
spec 1548 5 1549
spec 1546 1 1550
subst 1543 19 20 1551 1540
subst 1527 19 31 1542 1552
gen 1553
gen 1554
gen 1555
mp 35 1525 1556
intro 1557
+ 17 13
+ 350 17
= 1 1560
spec 1548 1 1549
spec 942 5 1562
refl 26
law 1564
subst 1561 26 1559 1563 1565
= 1526 103
refl 20
law 1568
subst 1567 8 13 707 1569
subst 1527 1559 26 1566 1570
subst 1529 20 26 1571 1551
gen 1572
gen 1573
gen 1574
mp 30 1558 1575
intro 1576
+ 18 142
+ 17 673
= 1578 1579
imp 21 1580
all 1581
+ 8 0
+ 5 404
= 1583 1584
ind 21
+ 18 0
= 1587 1
= 18 25
= 1 406
refl 404
law 1591
subst 1590 404 1 410 1592
refl 8
law 1594
subst 1589 1 404 1593 1595
add0 8
law 1597
subst 1588 8 1584 1596 1598
mp 1585 1586 1599
+ 1116 6
= 1601 1
s 19
s 1528
= 1604 1
s 20
s 1526
= 1607 1
+ 17 9
+ 102 1196
= 1610 103
= 1 687
subst 1612 673 9 1246 755
refl 1609
law 1614
subst 1611 9 673 1613 1615
= 1 1610
addS 17 8
law 1618
subst 1617 1609 1606 1619 1615
subst 1608 1609 1579 1616 1620
= 1604 142
refl 1603
law 1623
subst 1622 19 20 188 1624
subst 1605 1606 1579 1621 1625
addS 18 1
law 1627
subst 1602 1603 1579 1626 1628
intro 1629
gen 1630
mp 1582 1600 1631
gen 1632
gen 1633
mp 24 1577 1634
intro 1635
+ 142 5
= 673 1637
imp 14 1638
all 1639
= 404 2
ind 14
+ 0 5
= 1 1643
refl 2
law 1645
subst 1644 2 1 1017 1646
subst 1005 1 2 1647 410
mp 1641 1642 1648
= 1196 1
s 13
+ 6 17
= 1 1652
spec 11 1 188
spec 10 5 1654
refl 1637
law 1656
subst 1653 1637 1651 1655 1657
= 1196 142
refl 9
law 1660
subst 1659 8 13 188 1661
subst 1650 1651 1637 1658 1662
subst 688 9 1637 1663 1246
intro 1664
gen 1665
mp 1640 1649 1666
gen 1667
mp 16 1636 1668
intro 1669
+ 6 142
s 673
= 1671 1672
imp 10 1673
all 1674
+ 142 0
= 1676 405
ind 10
+ 6 0
= 1679 1
subst 603 1 404 1593 628
add0 142
law 1682
subst 1680 142 405 1681 1683
mp 1677 1678 1684
+ 117 6
= 1686 1
s 7
s 689
= 1689 1
s 9
s 1196
= 1692 142
refl 1691
law 1694
subst 1693 9 673 1613 1695
= 1689 142
refl 1688
law 1698
subst 1697 7 9 188 1699
subst 1690 1691 1672 1696 1700
addS 6 1
law 1702
subst 1687 1688 1672 1701 1703
intro 1704
gen 1705
mp 1675 1685 1706
gen 1707
mp 12 1670 1708
intro 1709
+ 0 142
= 1711 142
imp 3 1712
all 1713
+ 0 0
= 1715 0
ind 3
add0 0
law 1718
mp 1716 1717 1719
+ 0 6
= 1721 1
s 2
s 1643
= 1724 142
refl 1723
law 1726
subst 1725 2 1 188 1727
addS 0 1
law 1729
subst 1722 1723 142 1728 1730
intro 1731
gen 1732
mp 1714 1720 1733
mp 4 1710 1734"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 4
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 4 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((((∀ n4 : Nat, (((n1 + n4) = n0) → False)) → False) → (((n2 = (Nat.succ 0)) → (((n1 + n3) = n0) → False)) → False)) → ((((∀ n4 : Nat, ((((Nat.succ n0) + n4) = n1) → False)) → False) → (((n2 = 0) → ((n3 = 0) → False)) → False)) → False)) → False) → ((((n2 = 0) → ((∀ n4 : Nat, ((((Nat.succ n0) + n4) = n1) → False)) → False)) → ((((∀ n4 : Nat, ((((Nat.succ n0) + n4) = n1) → False)) → False) → (n2 = 0)) → False)) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((∃ n4 : Nat, ((n1 + n4) = n0)) → ((n2 = (Nat.succ 0)) ∧ ((n1 + n3) = n0))) ∧ ((∃ n4 : Nat, (((Nat.succ n0) + n4) = n1)) → ((n2 = 0) ∧ (n3 = 0)))) → (((n2 = 0) → (∃ n4 : Nat, (((Nat.succ n0) + n4) = n1))) ∧ ((∃ n4 : Nat, (((Nat.succ n0) + n4) = n1)) → (n2 = 0)))))))) :=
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
