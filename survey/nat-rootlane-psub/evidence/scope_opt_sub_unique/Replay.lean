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
  peanis_table% "v n5
v n0
+ 0 1
v n6
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n3
z
s 10
= 9 11
v n4
v n2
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
v n1
= 36 11
+ 13 1
= 38 0
imp 39 5
imp 37 40
imp 41 5
imp 8 42
= 36 10
= 1 10
imp 45 5
imp 44 46
imp 47 5
imp 26 48
imp 49 5
imp 43 50
imp 51 5
= 9 36
= 14 1
imp 54 5
imp 53 55
imp 56 5
imp 52 57
imp 35 58
all 59
all 60
all 61
all 62
all 63
all 64"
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
s 17
+ 102 1
= 103 6
imp 104 89
all 105
imp 106 89
imp 98 107
all 108
all 109
= 1 0
imp 111 89
s 1
= 5 113
imp 114 89
all 115
imp 116 89
imp 112 117
all 118
imp 98 89
= 8 17
imp 121 89
all 122
imp 123 89
imp 120 124
all 125
all 126
imp 94 89
= 103 5
imp 129 89
all 130
imp 131 89
imp 128 132
imp 98 133
all 134
all 135
= 7 17
imp 137 89
all 138
imp 139 89
imp 120 140
all 141
all 142
v n5
+ 144 1
v n6
= 145 146
imp 147 89
all 148
imp 149 89
imp 150 89
v n3
= 152 5
= 17 1
imp 154 89
imp 153 155
imp 156 89
hyp
s 146
+ 159 1
= 160 144
imp 161 89
all 162
imp 163 89
v n4
= 165 1
= 1 17
= 5 0
imp 168 112
= 5 51
+ 165 1
= 171 144
imp 172 89
imp 170 173
imp 174 89
imp 150 175
imp 169 89
imp 164 177
imp 178 89
imp 176 179
mp 178 158 158
intro 181
intro 182
mp 180 158 183
intro 184
dne 185
mp 164 186 158
mp 168 158 158
intro 188
intro 189
mp 169 187 190
intro 191
dne 192
refl 5
law 194
subst 167 5 0 193 195
= 152 0
= 17 0
imp 198 89
imp 197 199
= 152 51
+ 165 17
= 202 144
imp 203 89
imp 201 204
imp 205 89
imp 150 206
imp 200 89
imp 164 208
imp 209 89
imp 207 210
mp 209 158 158
intro 212
intro 213
mp 211 158 214
intro 215
dne 216
mp 164 217 158
mp 197 158 158
intro 219
intro 220
mp 200 218 221
intro 222
dne 223
subst 166 0 5 196 224
mp 153 158 225
= 152 1
= 1 5
mp 111 158 158
intro 229
intro 230
mp 169 187 231
intro 232
dne 233
refl 1
law 235
subst 228 1 0 234 236
mp 198 158 158
intro 238
intro 239
mp 200 218 240
intro 241
dne 242
subst 227 0 1 237 243
mp 154 226 244
intro 245
intro 246
+ 146 1
= 248 5
imp 249 89
all 250
imp 251 89
imp 252 89
= 7 146
imp 254 89
all 255
imp 256 89
imp 253 257
spec 142 165 158
spec 258 144 259
mp 151 260 158
mp 164 247 261
mp 157 158 262
intro 263
mp 176 158 158
intro 265
intro 266
mp 180 158 267
intro 268
dne 269
mp 150 270 158
mp 170 158 158
intro 272
intro 273
mp 174 271 274
intro 275
dne 276
subst 167 5 51 277 195
mp 207 158 158
intro 279
intro 280
mp 211 158 281
intro 282
dne 283
mp 150 284 158
mp 201 158 158
intro 286
intro 287
mp 205 285 288
intro 289
dne 290
subst 166 51 5 278 291
mp 153 158 292
= 202 171
+ 1 152
= 295 13
imp 296 153
+ 1 165
= 298 13
= 165 5
imp 299 300
all 301
spec 46 17 158
spec 302 1 303
spec 297 165 304
+ 144 152
= 306 1
+ 144 5
= 1 308
mp 172 158 158
intro 310
intro 311
mp 174 271 312
intro 313
dne 314
refl 171
law 316
subst 309 171 144 315 317
mp 203 158 158
intro 319
intro 320
mp 205 285 321
intro 322
dne 323
subst 307 144 171 318 324
mp 294 305 325
mp 154 293 326
intro 327
mp 157 158 328
intro 329
mp 151 264 330
intro 331
dne 332
intro 333
intro 334
gen 335
gen 336
gen 337
gen 338
gen 339
gen 340
intro 341
imp 228 89
spec 135 1 158
spec 134 5 344
+ 152 1
= 346 5
imp 347 89
all 348
imp 349 89
imp 350 89
= 8 152
imp 352 89
all 353
imp 354 89
imp 351 355
spec 126 5 158
spec 356 1 357
mp 120 358 158
mp 124 345 359
imp 154 350
spec 100 5 158
spec 361 1 362
subst 228 1 5 158 236
mp 94 363 364
mp 98 158 365
intro 366
mp 343 360 367
intro 368
gen 369
gen 370
mp 143 342 371
intro 372
s 152
+ 374 1
= 375 17
imp 376 89
all 377
imp 378 89
spec 118 1 158
mp 112 380 158
s 165
+ 382 1
= 383 152
imp 384 89
all 385
imp 386 89
spec 385 1 158
+ 382 5
= 389 1
+ 152 5
= 1 152
= 1 202
refl 391
law 394
subst 393 391 17 158 395
refl 17
law 397
subst 392 17 391 396 398
= 389 171
subst 167 5 113 158 195
+ 51 295
+ 152 113
+ 165 6
= 1 404
= 404 1
+ 51 1
+ 152 407
+ 51 5
+ 165 409
= 410 1
+ 51 346
+ 165 5
+ 51 413
= 414 407
= 171 298
spec 15 152 158
spec 416 1 417
refl 412
law 419
subst 415 346 295 418 420
+ 165 407
+ 51 171
= 422 423
+ 144 8
+ 5 145
= 425 426
all 427
spec 34 152 158
spec 428 51 429
spec 424 1 430
subst 411 412 402 421 431
= 404 171
= 6 1
+ 1 51
spec 15 1 158
spec 14 51 436
+ 5 51
= 1 438
= 438 1
+ 1 0
s 441
+ 5 0
s 443
= 444 113
add0 1
law 446
refl 442
law 448
subst 445 441 1 447 449
addS 1 0
law 451
subst 440 442 113 450 452
refl 435
law 454
subst 439 435 113 453 455
subst 434 435 407 437 456
refl 403
law 458
subst 433 113 407 457 459
subst 406 408 402 432 460
subst 405 403 402 461 459
+ 51 152
+ 463 1
+ 51 165
+ 465 5
= 466 1
+ 465 1
= 468 423
+ 409 1
+ 51 8
= 470 471
all 472
spec 23 51 158
spec 473 152 474
spec 469 1 475
subst 467 412 402 421 476
= 389 13
= 382 1
+ 152 51
spec 416 51 417
+ 165 51
= 1 482
= 482 1
+ 152 0
s 485
+ 165 0
s 487
= 488 113
add0 152
law 490
refl 486
law 492
subst 489 485 152 491 493
addS 152 0
law 495
subst 484 486 374 494 496
refl 480
law 498
subst 483 480 374 497 499
subst 479 480 463 481 500
refl 375
law 502
subst 478 374 463 501 503
subst 390 464 402 477 504
subst 390 402 403 462 505
subst 400 113 5 401 506
subst 390 391 17 399 507
mp 376 388 508
intro 509
mp 387 158 510
intro 511
gen 512
mp 116 381 513
intro 514
dne 515
mp 379 158 516
intro 517
= 152 346
subst 228 1 0 158 236
= 1 485
+ 17 0
add0 17
law 523
refl 522
law 525
subst 521 522 17 524 526
subst 519 0 1 520 527
subst 227 25 5 158 528
mp 37 158 529
intro 530
dne 531
mp 379 158 532
intro 533
mp 112 518 534
intro 535
dne 536
mp 379 158 537
intro 538
gen 539
mp 97 158 540
intro 541
dne 542
intro 543
intro 544
gen 545
gen 546
mp 136 373 547
intro 548
imp 132 89
= 8 102
imp 551 89
all 552
imp 553 89
imp 550 554
all 555
imp 126 556
all 557
imp 92 89
= 8 0
imp 560 89
all 561
imp 562 89
imp 559 563
all 564
ind 126
spec 92 1 158
mp 92 158 567
intro 568
dne 569
intro 570
gen 571
mp 565 566 572
= 25 374
imp 574 89
all 575
imp 576 89
= 8 382
imp 578 89
all 579
imp 580 89
spec 109 1 158
spec 108 17 582
= 171 5
imp 584 89
all 585
imp 586 89
imp 587 89
= 8 165
imp 589 89
all 590
imp 591 89
imp 588 592
spec 593 1 158
= 383 5
imp 595 89
all 596
imp 597 89
= 383 6
imp 599 89
all 600
imp 601 89
imp 587 602
spec 109 17 158
spec 603 1 604
mp 350 605 158
subst 598 113 5 401 606
mp 379 158 607
intro 608
mp 351 594 609
mp 355 583 610
subst 581 113 5 401 611
mp 577 158 612
intro 613
gen 614
mp 116 381 615
intro 616
dne 617
mp 554 158 618
intro 619
= 8 374
imp 621 89
all 622
imp 623 89
spec 92 6 158
subst 624 0 1 520 625
mp 554 158 626
intro 627
mp 112 620 628
intro 629
dne 630
intro 631
gen 632
intro 633
gen 634
mp 558 573 635
mp 127 549 636
intro 637
= 113 0
imp 639 89
= 6 113
imp 641 89
all 642
imp 643 89
imp 640 644
imp 118 645
all 646
= 0 0
imp 648 89
= 0 113
imp 650 89
all 651
imp 652 89
imp 649 653
ind 118
refl 0
law 656
mp 648 158 657
intro 658
dne 659
intro 660
mp 654 655 661
= 113 113
spec 642 1 158
refl 113
law 665
mp 663 664 666
intro 667
intro 668
intro 669
gen 670
mp 647 662 671
mp 119 638 672
intro 673
= 375 102
imp 675 89
all 676
imp 677 89
spec 676 1 158
+ 374 5
= 680 113
= 1 391
refl 25
law 683
subst 682 25 5 158 684
subst 167 5 25 685 195
= 680 1
+ 51 42
s 25
s 391
= 1 690
= 690 1
+ 42 51
+ 5 152
+ 694 51
= 695 1
+ 51 17
+ 1 697
+ 5 407
= 699 471
spec 34 1 158
spec 33 51 701
spec 700 17 702
+ 17 51
+ 1 704
+ 5 480
= 706 8
= 346 295
spec 15 17 158
spec 708 51 709
refl 705
law 711
subst 707 704 697 710 712
+ 694 1
+ 5 346
= 714 715
spec 23 1 158
spec 22 17 717
spec 716 51 718
subst 696 705 698 713 719
subst 696 698 688 703 720
s 42
= 1 695
+ 42 0
s 724
+ 694 0
s 726
= 727 113
add0 42
law 729
refl 725
law 731
subst 728 724 42 730 732
addS 42 0
law 734
subst 696 725 722 733 735
refl 693
law 737
subst 723 693 722 736 738
= 690 113
spec 708 1 709
refl 689
law 742
subst 740 25 42 741 743
subst 692 722 693 739 744
subst 692 693 688 721 745
subst 691 689 688 746 743
+ 697 1
+ 463 5
= 749 1
+ 51 25
+ 51 391
= 752 407
refl 751
law 754
subst 753 25 42 741 755
= 464 412
spec 473 17 474
spec 757 1 758
subst 750 751 688 756 759
= 680 13
= 374 1
= 1 480
= 480 1
s 522
= 486 113
refl 765
law 767
subst 766 522 17 524 768
addS 17 0
law 770
subst 764 765 102 769 771
refl 704
law 773
subst 763 704 102 772 774
subst 762 704 697 710 775
refl 103
law 777
subst 761 102 697 776 778
subst 687 748 688 760 779
subst 687 688 689 747 780
subst 681 25 5 686 781
mp 104 679 782
intro 783
mp 678 158 784
intro 785
gen 786
mp 97 158 787
intro 788
dne 789
intro 790
gen 791
gen 792
mp 110 674 793
intro 794
= 443 1
spec 96 0 158
= 522 1
add0 5
law 799
subst 798 5 1 158 800
mp 796 797 801
intro 802
intro 803
gen 804
gen 805
mp 101 795 806
intro 807
spec 90 1 158
spec 3 1 158
mp 3 809 810
intro 811
gen 812
mp 93 808 813
intro 814
* 69 113
* 5 113
* 17 817
= 816 818
imp 84 819
all 820
* 59 0
* 1 0
* 5 823
= 822 824
ind 84
* 69 0
= 827 1
= 0 1
* 5 0
* 17 0
= 831 70
= 1 830
mul0 1
law 834
refl 823
law 836
subst 833 823 0 835 837
refl 830
law 839
subst 832 0 823 838 840
= 1 831
mul0 5
law 843
subst 842 830 0 844 840
subst 829 830 824 841 845
mul0 59
law 847
subst 828 0 824 846 848
mp 825 826 849
* 152 17
* 851 6
= 852 1
+ 82 69
* 851 5
+ 855 851
= 856 1
+ 83 69
* 152 69
+ 859 851
= 860 1
+ 59 5
* 17 862
+ 69 17
* 152 864
* 152 1
= 865 866
* 17 6
= 1 868
mulS 5 1
law 870
refl 817
law 872
subst 869 817 862 871 873
refl 863
law 875
subst 867 862 817 874 876
= 1 865
+ 69 1
* 152 879
+ 859 866
= 880 881
* 165 8
* 165 5
* 165 1
+ 884 885
= 883 886
all 887
spec 74 17 158
spec 888 59 889
spec 882 5 890
subst 878 863 858 891 876
subst 861 863 818 877 892
+ 1 851
= 856 894
refl 854
law 896
subst 895 82 83 158 897
subst 857 858 818 893 898
mulS 69 1
law 900
subst 853 854 818 899 901
intro 902
gen 903
mp 821 850 904
gen 905
gen 906
mp 87 815 907
intro 908
+ 152 17
* 910 5
= 911 1
* 1 18
* 5 910
= 914 1
* 1 17
+ 916 64
* 5 152
* 5 17
+ 918 919
= 920 1
+ 70 64
* 152 5
+ 923 919
+ 923 1
= 924 925
spec 66 1 158
spec 65 5 927
refl 922
law 929
subst 926 64 59 928 930
+ 1 919
= 920 932
spec 65 17 927
refl 917
law 935
subst 933 916 70 934 936
subst 921 922 77 931 937
* 5 346
+ 918 59
= 939 940
spec 74 1 158
spec 73 17 942
spec 941 5 943
subst 915 917 77 938 944
* 910 1
* 1 910
= 946 947
spec 66 18 158
spec 948 1 949
subst 912 913 77 945 950
gen 951
gen 952
gen 953
mp 81 909 954
intro 955
+ 5 113
* 17 957
* 17 113
+ 69 959
= 958 960
imp 72 961
all 962
* 5 441
+ 59 830
= 964 965
ind 72
* 17 443
= 968 1
= 69 1
+ 59 0
+ 69 0
= 972 879
refl 971
law 974
subst 973 0 830 845 975
= 1 972
add0 59
law 978
subst 977 971 59 979 975
subst 970 971 965 976 980
= 968 70
refl 964
law 983
subst 982 441 1 447 984
subst 969 59 965 981 985
mp 966 967 986
+ 17 6
* 152 988
= 989 1
* 17 9
s 18
* 152 992
= 993 1
+ 68 17
* 152 18
+ 996 152
= 997 1
+ 71 17
+ 851 923
+ 1000 152
= 1001 1
+ 70 17
+ 69 1003
+ 923 152
+ 851 1005
+ 851 1
= 1006 1007
* 152 6
= 1 1009
mulS 17 1
law 1011
refl 959
law 1013
subst 1010 959 1003 1012 1014
refl 1004
law 1016
subst 1008 1003 959 1015 1017
+ 1000 1
+ 851 925
= 1019 1020
* 165 152
+ 1022 5
+ 1023 1
+ 1022 8
= 1024 1025
all 1026
spec 23 69 158
spec 1027 70 1028
spec 1021 17 1029
subst 1002 1004 960 1018 1030
= 997 295
refl 995
law 1033
subst 1032 68 71 158 1034
subst 998 999 960 1031 1035
mulS 17 8
law 1037
subst 994 995 960 1036 1038
= 989 866
addS 5 1
law 1041
refl 958
law 1043
subst 1040 957 9 1042 1044
subst 990 991 960 1039 1045
intro 1046
gen 1047
mp 963 987 1048
gen 1049
gen 1050
mp 75 956 1051
intro 1052
* 113 5
= 817 1054
imp 65 1055
all 1056
= 823 48
ind 65
= 830 1
* 0 5
= 1 1061
spec 49 1 158
refl 48
law 1064
subst 1062 48 0 1063 1065
subst 1060 0 48 1066 835
mp 1058 1059 1067
= 868 1
= 864 1
+ 64 5
* 6 17
= 1 1072
spec 62 1 158
spec 61 5 1074
refl 1054
law 1076
subst 1073 1054 1071 1075 1077
= 864 42
refl 862
law 1080
subst 1079 59 64 158 1081
subst 1070 1071 1054 1078 1082
subst 1069 862 1054 1083 871
intro 1084
gen 1085
mp 1057 1068 1086
gen 1087
mp 67 1053 1088
intro 1089
* 6 113
+ 817 113
= 1091 1092
imp 61 1093
all 1094
* 113 0
+ 823 0
= 1096 1097
ind 61
* 6 0
= 1100 1
+ 830 0
= 1 1102
add0 823
law 1104
refl 1097
law 1106
subst 1103 1097 823 1105 1107
subst 829 823 1097 1108 838
mul0 113
law 1110
subst 1101 0 1097 1109 1111
mp 1098 1099 1112
* 102 6
= 1114 1
+ 58 6
* 102 5
+ 1117 102
= 1118 1
+ 60 6
+ 69 5
+ 1121 102
= 1122 1
+ 60 5
s 1124
+ 1121 17
s 1126
= 1127 1
+ 862 1
s 1129
+ 864 5
s 1131
= 1132 1
+ 862 113
+ 864 6
+ 1 6
= 1135 1136
refl 1134
law 1138
subst 1137 862 817 874 1139
= 1 1135
addS 862 1
law 1142
subst 1141 1134 1130 1143 1139
subst 1133 1134 1092 1140 1144
= 1127 113
+ 1121 1
+ 879 5
= 1147 1148
+ 851 5
+ 1150 1
+ 1007 5
= 1151 1152
all 1153
spec 29 59 158
spec 1154 1 1155
spec 1149 5 1156
refl 1125
law 1158
subst 1146 1124 1129 1157 1159
subst 1128 1130 1092 1145 1160
addS 60 5
law 1162
subst 1123 1125 1092 1161 1163
+ 1 102
= 1118 1165
refl 1116
law 1167
subst 1166 58 60 158 1168
subst 1119 1120 1092 1164 1169
mulS 6 1
law 1171
subst 1115 1116 1092 1170 1172
intro 1173
gen 1174
mp 1095 1113 1175
gen 1176
mp 63 1090 1177
intro 1178
* 51 113
= 1180 113
imp 56 1181
all 1182
* 51 0
= 1184 0
ind 56
mul0 51
law 1187
mp 1185 1186 1188
* 51 6
= 1190 1
+ 55 51
* 51 5
+ 1193 51
= 1194 1
+ 55 0
s 1196
+ 1193 0
s 1198
= 1199 1
s 55
s 1193
= 1202 113
refl 1201
law 1204
subst 1203 55 1 158 1205
= 1199 113
add0 55
law 1208
refl 1197
law 1210
subst 1207 1196 55 1209 1211
subst 1200 1201 113 1206 1212
addS 55 0
law 1214
subst 1195 1197 113 1213 1215
mulS 51 1
law 1217
subst 1191 1192 113 1216 1218
intro 1219
gen 1220
mp 1183 1189 1221
mp 57 1179 1222
intro 1223
* 5 51
= 1225 1
+ 823 1
+ 830 5
= 1228 1
= 1228 13
refl 1227
law 1231
subst 1230 823 0 835 1232
subst 1229 2 1 810 1233
mulS 1 0
law 1235
subst 1226 1227 1 1234 1236
gen 1237
mp 54 1224 1238
intro 1239
* 0 113
= 1241 0
imp 49 1242
all 1243
* 0 0
= 1245 0
ind 49
mul0 0
law 1248
mp 1246 1247 1249
* 0 6
= 1251 1
+ 48 0
+ 1061 0
= 1254 1
add0 48
law 1256
subst 1255 48 0 158 1257
mulS 0 1
law 1259
subst 1252 1253 0 1258 1260
intro 1261
gen 1262
mp 1244 1250 1263
mp 50 1240 1264
intro 1265
= 346 25
= 152 17
imp 1267 1268
= 171 8
imp 1270 300
all 1271
spec 40 17 158
spec 1272 5 1273
spec 1269 1 1274
= 391 1
= 694 1
spec 14 5 436
subst 1277 13 8 1278 158
subst 1276 42 8 1279 741
mp 36 1275 1280
intro 1281
gen 1282
gen 1283
gen 1284
mp 47 1266 1285
intro 1286
+ 17 113
= 1288 957
imp 1289 37
imp 38 1290
all 1291
= 443 441
imp 1293 94
ind 38
subst 798 441 1 447 158
= 1 522
refl 443
law 1298
subst 1297 443 5 800 1299
subst 154 443 1 1296 1300
intro 1301
mp 1294 1295 1302
= 689 9
inj 25 8
law 1305
+ 152 6
= 1307 1
subst 1308 957 9 1042 158
= 1 1307
addS 17 1
law 1311
refl 1288
law 1313
subst 1310 1288 689 1312 1314
subst 692 1288 9 1309 1315
mp 1304 1306 1316
mp 36 158 1317
intro 1318
intro 1319
gen 1320
mp 1292 1303 1321
gen 1322
gen 1323
mp 41 1287 1324
intro 1325
+ 152 18
= 1327 1
+ 910 5
= 1329 1
+ 5 17
+ 1331 1
+ 17 152
+ 1333 1
+ 17 346
= 1334 1335
+ 391 1
+ 152 8
= 1337 1338
all 1339
spec 23 5 158
spec 1340 17 1341
spec 1336 1 1342
= 1329 13
spec 708 5 709
refl 19
law 1346
subst 1344 18 1331 1345 1347
subst 1330 1332 31 1343 1348
= 1 1329
+ 910 1
+ 152 25
= 1351 1352
+ 413 1
+ 165 8
= 1354 1355
all 1356
spec 23 17 158
spec 1357 5 1358
spec 1353 1 1359
subst 1350 19 20 1360 1347
subst 1328 19 31 1349 1361
gen 1362
gen 1363
gen 1364
mp 35 1326 1365
intro 1366
+ 17 13
+ 391 17
= 1 1369
spec 1357 1 1358
spec 1339 5 1371
refl 26
law 1373
subst 1370 26 1368 1372 1374
= 1327 346
= 25 42
spec 15 5 158
spec 1377 1 1378
refl 20
law 1380
subst 1376 8 13 1379 1381
subst 1328 1368 26 1375 1382
subst 1330 20 26 1383 1360
gen 1384
gen 1385
gen 1386
mp 30 1367 1387
intro 1388
+ 18 113
+ 17 957
= 1390 1391
imp 21 1392
all 1393
+ 8 0
+ 5 441
= 1395 1396
ind 21
+ 18 0
= 1399 1
= 18 25
= 1 443
refl 441
law 1403
subst 1402 441 1 447 1404
refl 8
law 1406
subst 1401 1 441 1405 1407
add0 8
law 1409
subst 1400 8 1396 1408 1410
mp 1397 1398 1411
+ 910 6
= 1413 1
s 19
s 1329
= 1416 1
s 20
s 1327
= 1419 1
+ 17 9
+ 152 992
= 1422 346
= 1 988
refl 957
law 1425
subst 1424 957 9 1042 1426
refl 1421
law 1428
subst 1423 9 957 1427 1429
= 1 1422
addS 17 8
law 1432
subst 1431 1421 1418 1433 1429
subst 1420 1421 1391 1430 1434
= 1416 113
refl 1415
law 1437
subst 1436 19 20 158 1438
subst 1417 1418 1391 1435 1439
addS 18 1
law 1441
subst 1414 1415 1391 1440 1442
intro 1443
gen 1444
mp 1394 1412 1445
gen 1446
gen 1447
mp 24 1389 1448
intro 1449
+ 113 5
= 957 1451
imp 14 1452
all 1453
= 441 2
ind 14
+ 0 5
= 1 1457
refl 2
law 1459
subst 1458 2 1 810 1460
subst 796 1 2 1461 447
mp 1455 1456 1462
= 988 1
= 992 1
s 13
+ 6 17
= 1 1467
spec 11 1 158
spec 10 5 1469
refl 1451
law 1471
subst 1468 1451 1466 1470 1472
= 992 113
refl 9
law 1475
subst 1474 8 13 158 1476
subst 1465 1466 1451 1473 1477
subst 1464 9 1451 1478 1042
intro 1479
gen 1480
mp 1454 1463 1481
gen 1482
mp 16 1450 1483
intro 1484
+ 6 113
s 957
= 1486 1487
imp 10 1488
all 1489
+ 113 0
= 1491 442
ind 10
+ 6 0
= 1494 1
subst 641 1 441 1405 666
add0 113
law 1497
subst 1495 113 442 1496 1498
mp 1492 1493 1499
+ 102 6
= 1501 1
s 7
+ 102 5
s 1504
= 1505 1
s 9
s 992
= 1508 113
refl 1507
law 1510
subst 1509 9 957 1427 1511
= 1505 113
refl 1503
law 1514
subst 1513 7 9 158 1515
subst 1506 1507 1487 1512 1516
addS 6 1
law 1518
subst 1502 1503 1487 1517 1519
intro 1520
gen 1521
mp 1490 1500 1522
gen 1523
mp 12 1485 1524
intro 1525
+ 0 113
= 1527 113
imp 3 1528
all 1529
+ 0 0
= 1531 0
ind 3
add0 0
law 1534
mp 1532 1533 1535
+ 0 6
= 1537 1
s 2
s 1457
= 1540 113
refl 1539
law 1542
subst 1541 2 1 158 1543
addS 0 1
law 1545
subst 1538 1539 113 1544 1546
intro 1547
gen 1548
mp 1530 1536 1549
mp 4 1526 1550"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((((∀ n6 : Nat, (((n1 + n6) = n0) → False)) → False) → (((n2 = (Nat.succ 0)) → (((n1 + n3) = n0) → False)) → False)) → ((((∀ n6 : Nat, ((((Nat.succ n0) + n6) = n1) → False)) → False) → (((n2 = 0) → ((n3 = 0) → False)) → False)) → False)) → False) → ((((((∀ n6 : Nat, (((n1 + n6) = n0) → False)) → False) → (((n4 = (Nat.succ 0)) → (((n1 + n5) = n0) → False)) → False)) → ((((∀ n6 : Nat, ((((Nat.succ n0) + n6) = n1) → False)) → False) → (((n4 = 0) → ((n5 = 0) → False)) → False)) → False)) → False) → (((n2 = n4) → ((n3 = n5) → False)) → False))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((∃ n6 : Nat, ((n1 + n6) = n0)) → ((n2 = (Nat.succ 0)) ∧ ((n1 + n3) = n0))) ∧ ((∃ n6 : Nat, (((Nat.succ n0) + n6) = n1)) → ((n2 = 0) ∧ (n3 = 0)))) → ((((∃ n6 : Nat, ((n1 + n6) = n0)) → ((n4 = (Nat.succ 0)) ∧ ((n1 + n5) = n0))) ∧ ((∃ n6 : Nat, (((Nat.succ n0) + n6) = n1)) → ((n4 = 0) ∧ (n5 = 0)))) → ((n2 = n4) ∧ (n3 = n5)))))))))) :=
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
