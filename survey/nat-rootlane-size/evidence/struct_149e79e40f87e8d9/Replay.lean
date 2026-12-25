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
  peanis_table% "v n1
z
= 0 1
v n0
= 3 1
imp 2 4
bot
imp 2 6
s 1
s 8
+ 9 3
= 10 8
imp 11 6
all 12
imp 13 6
imp 14 4
v n2
= 16 1
imp 17 4
= 10 9
imp 19 6
all 20
imp 21 6
+ 8 3
v n3
= 23 24
imp 25 6
all 26
imp 27 6
* 8 0
s 29
= 10 30
imp 31 6
all 32
imp 33 6
* 3 30
+ 35 8
= 16 36
imp 37 6
all 38
imp 39 6
imp 40 6
imp 34 41
imp 42 6
s 16
+ 44 3
v n6
= 45 46
imp 47 6
all 48
imp 49 6
s 0
+ 51 3
* 44 24
s 53
= 52 54
imp 55 6
all 56
imp 57 6
v n4
* 3 54
+ 60 0
= 59 61
imp 62 6
all 63
imp 64 6
imp 65 6
imp 58 66
imp 67 6
* 0 9
s 69
+ 70 3
s 44
* 72 24
s 73
= 71 74
imp 75 6
all 76
imp 77 6
* 3 74
+ 79 69
= 59 80
imp 81 6
all 82
imp 83 6
imp 84 6
imp 78 85
imp 86 6
imp 68 87
imp 50 88
all 89
all 90
s 24
+ 92 3
s 59
* 94 0
s 95
= 93 96
imp 97 6
all 98
imp 99 6
* 3 96
+ 101 24
= 16 102
imp 103 6
all 104
imp 105 6
imp 106 6
imp 100 107
imp 108 6
imp 109 6
imp 91 110
imp 111 6
imp 112 6
imp 43 113
imp 114 6
imp 115 6
all 116
imp 117 6
imp 118 6
all 119
imp 120 6
+ 0 3
= 122 59
imp 123 6
all 124
imp 125 6
+ 94 3
= 127 69
imp 128 6
all 129
imp 130 6
imp 131 6
imp 126 132
imp 133 6
imp 134 6
imp 121 135
imp 136 6
imp 137 6
all 138
imp 139 6
imp 28 140
imp 22 141
imp 142 6
imp 18 143
imp 144 6
imp 145 6
imp 15 146
imp 147 6
s 3
= 0 149
imp 148 150
all 151
imp 7 152
imp 153 6
imp 5 154
imp 155 6
= 23 0
imp 157 6
all 158
imp 159 6
imp 156 160
all 161
imp 162 160
imp 160 162
imp 164 6
imp 163 165
imp 166 6
all 167"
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
= 8 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 2 5
imp 94 89
all 95
imp 96 89
all 97
= 8 6
imp 99 89
all 100
imp 101 89
all 102
= 5 1
= 25 5
imp 105 89
all 106
imp 107 89
imp 104 108
all 109
all 110
v n3
+ 112 1
= 113 17
imp 114 89
all 115
imp 116 89
= 113 5
imp 118 89
all 119
imp 120 89
imp 108 121
imp 117 122
all 123
all 124
all 125
v n4
+ 127 1
= 128 112
imp 129 89
all 130
imp 131 89
+ 127 17
+ 133 1
+ 112 5
= 134 135
imp 136 89
all 137
imp 138 89
imp 108 139
imp 132 140
all 141
all 142
all 143
all 144
* 127 17
+ 146 1
* 112 5
= 147 148
imp 149 89
all 150
imp 151 89
imp 108 152
imp 132 153
all 154
all 155
all 156
all 157
+ 135 1
= 159 18
imp 160 89
all 161
imp 162 89
imp 163 117
all 164
all 165
all 166
s 17
+ 168 1
= 169 6
imp 170 89
all 171
imp 172 89
imp 108 173
all 174
all 175
= 7 5
imp 177 89
all 178
imp 179 89
imp 180 89
all 181
= 169 5
imp 183 89
all 184
imp 185 89
imp 104 89
imp 186 187
all 188
all 189
= 1 0
imp 191 89
s 1
= 5 193
imp 194 89
all 195
imp 196 89
imp 192 197
all 198
imp 108 89
= 8 17
imp 201 89
all 202
imp 203 89
imp 200 204
all 205
all 206
imp 187 186
imp 108 208
all 209
all 210
imp 204 104
imp 108 212
all 213
all 214
s 51
+ 216 1
* 51 5
s 218
= 217 219
imp 220 89
all 221
imp 222 89
* 1 219
+ 224 51
= 17 225
imp 226 89
all 227
imp 228 89
imp 229 89
imp 223 230
imp 231 89
= 169 0
imp 233 89
all 234
imp 235 89
* 168 112
s 237
= 7 238
imp 239 89
all 240
imp 241 89
* 1 238
+ 243 5
= 127 244
imp 245 89
all 246
imp 247 89
imp 248 89
imp 242 249
imp 250 89
v n5
* 5 252
s 253
+ 254 1
s 168
* 256 112
s 257
= 255 258
imp 259 89
all 260
imp 261 89
* 1 258
+ 263 253
= 127 264
imp 265 89
all 266
imp 267 89
imp 268 89
imp 262 269
imp 270 89
imp 251 271
imp 236 272
all 273
all 274
imp 232 89
imp 275 276
imp 277 89
imp 278 89
imp 232 279
imp 280 89
imp 281 89
all 282
imp 283 89
imp 284 89
all 285
imp 286 89
all 287
= 7 17
imp 289 89
all 290
imp 291 89
= 25 51
imp 293 89
all 294
imp 295 89
= 0 0
imp 296 297
imp 191 297
= 217 17
imp 300 89
all 301
imp 302 89
+ 51 1
= 304 5
imp 305 89
all 306
imp 307 89
v n7
* 5 309
s 310
+ 311 1
= 312 258
imp 313 89
all 314
imp 315 89
+ 263 310
= 127 317
imp 318 89
all 319
imp 320 89
imp 321 89
imp 316 322
imp 323 89
imp 251 324
imp 236 325
all 326
all 327
s 112
+ 329 1
= 330 219
imp 331 89
all 332
imp 333 89
+ 224 112
= 17 335
imp 336 89
all 337
imp 338 89
imp 339 89
imp 334 340
imp 341 89
imp 342 89
imp 328 343
imp 344 89
imp 345 89
imp 232 346
imp 347 89
imp 348 89
all 349
imp 350 89
imp 351 89
all 352
imp 353 89
* 5 112
= 169 355
imp 356 89
all 357
imp 358 89
imp 359 89
imp 204 360
imp 361 89
imp 362 89
imp 354 363
imp 364 89
imp 365 89
all 366
imp 367 89
imp 308 368
imp 303 369
imp 370 89
imp 299 371
imp 372 89
imp 373 89
imp 298 374
imp 375 89
imp 292 376
all 377
all 378
= 217 112
imp 380 89
all 381
imp 382 89
= 304 17
imp 384 89
all 385
imp 386 89
= 113 51
imp 388 89
all 389
imp 390 89
imp 391 191
= 5 0
imp 393 191
v n6
= 169 395
imp 396 89
all 397
imp 398 89
v n8
* 5 400
s 401
+ 402 1
= 403 258
imp 404 89
all 405
imp 406 89
+ 263 401
= 127 408
imp 409 89
all 410
imp 411 89
imp 412 89
imp 407 413
imp 414 89
imp 251 415
imp 399 416
all 417
all 418
s 127
* 420 5
s 421
= 330 422
imp 423 89
all 424
imp 425 89
* 1 422
+ 427 112
= 17 428
imp 429 89
all 430
imp 431 89
imp 432 89
imp 426 433
imp 434 89
imp 435 89
imp 419 436
imp 437 89
imp 438 89
imp 232 439
imp 440 89
imp 441 89
all 442
imp 443 89
imp 444 89
all 445
imp 446 89
= 8 112
imp 448 89
all 449
imp 450 89
* 5 127
= 330 452
imp 453 89
all 454
imp 455 89
imp 456 89
imp 451 457
imp 458 89
imp 459 89
imp 447 460
imp 461 89
imp 462 89
all 463
imp 464 89
imp 387 465
imp 383 466
imp 467 89
imp 394 468
imp 469 89
imp 470 89
imp 392 471
imp 472 89
imp 473 465
imp 387 474
imp 383 475
all 476
all 477
all 478
= 304 6
imp 480 89
all 481
imp 482 89
all 483
imp 200 292
all 485
all 486
imp 186 89
imp 488 204
all 489
all 490
= 217 127
imp 492 89
all 493
imp 494 89
= 304 112
imp 496 89
all 497
imp 498 89
= 128 51
imp 500 89
all 501
imp 502 89
imp 503 393
= 17 0
imp 505 393
= 169 309
imp 507 89
all 508
imp 509 89
v n9
* 5 511
s 512
+ 513 1
= 514 258
imp 515 89
all 516
imp 517 89
+ 263 512
= 127 519
imp 520 89
all 521
imp 522 89
imp 523 89
imp 518 524
imp 525 89
imp 251 526
imp 510 527
all 528
all 529
s 252
* 531 5
s 532
= 330 533
imp 534 89
all 535
imp 536 89
* 1 533
+ 538 112
= 17 539
imp 540 89
all 541
imp 542 89
imp 543 89
imp 537 544
imp 545 89
imp 546 89
imp 530 547
imp 548 89
imp 549 89
imp 232 550
imp 551 89
imp 552 89
all 553
imp 554 89
imp 555 89
all 556
imp 557 89
= 8 127
imp 559 89
all 560
imp 561 89
+ 420 1
= 563 253
imp 564 89
all 565
imp 566 89
imp 567 89
imp 562 568
imp 569 89
imp 570 89
imp 558 571
imp 572 89
imp 573 89
all 574
imp 575 89
imp 499 576
imp 495 577
imp 578 89
imp 506 579
imp 580 89
imp 581 89
imp 504 582
imp 583 89
imp 456 584
imp 451 585
imp 447 586
imp 499 587
imp 495 588
all 589
all 590
all 591
all 592
= 563 531
imp 594 89
all 595
imp 596 89
+ 421 112
= 598 252
* 420 1
+ 600 17
= 601 252
imp 602 204
imp 599 603
imp 597 604
all 605
all 606
all 607
all 608
all 609
all 610
= 169 329
imp 612 89
all 613
imp 614 89
* 329 1
+ 616 17
= 617 127
imp 618 89
all 619
imp 620 89
imp 621 89
imp 615 622
imp 623 89
= 7 329
imp 625 89
all 626
imp 627 89
+ 616 5
= 629 127
imp 630 89
all 631
imp 632 89
imp 633 89
imp 628 634
imp 635 89
imp 636 104
imp 624 637
all 638
all 639
all 640
all 641
* 238 1
+ 643 5
= 644 127
imp 645 89
all 646
imp 647 89
imp 648 89
imp 242 649
imp 650 89
imp 251 651
all 652
all 653
all 654
all 655
* 329 127
s 657
= 169 658
imp 659 89
all 660
imp 661 89
* 1 658
+ 663 17
= 252 664
imp 665 89
all 666
imp 667 89
imp 668 89
imp 662 669
imp 670 89
= 7 658
imp 672 89
all 673
imp 674 89
+ 663 5
= 252 676
imp 677 89
all 678
imp 679 89
imp 680 89
imp 675 681
imp 682 89
imp 683 104
imp 671 684
all 685
all 686
all 687
all 688
all 689
* 5 395
s 691
+ 692 1
= 693 258
imp 694 89
all 695
imp 696 89
+ 263 691
= 127 698
imp 699 89
all 700
imp 701 89
imp 702 89
imp 697 703
imp 704 89
imp 251 705
imp 236 706
all 707
all 708
imp 709 343
imp 710 89
imp 711 89
imp 232 712
imp 713 89
imp 714 89
all 715
imp 716 89
imp 717 89
all 718
imp 719 89
= 1 51
imp 720 721
all 722
all 723
= 629 17
imp 725 89
all 726
imp 727 89
imp 728 89
imp 628 729
imp 730 89
imp 731 89
all 732
imp 733 89
all 734
all 735
imp 651 251
all 737
all 738
all 739
all 740
imp 251 89
all 742
imp 743 89
all 744
all 745
all 746
s 395
= 169 748
imp 749 89
all 750
imp 751 89
imp 752 325
all 753
all 754
s 420
* 756 5
s 757
= 330 758
imp 759 89
all 760
imp 761 89
* 1 758
+ 763 112
= 17 764
imp 765 89
all 766
imp 767 89
imp 768 89
imp 762 769
imp 770 89
imp 771 89
imp 755 772
imp 773 89
imp 774 89
imp 232 775
imp 776 89
imp 777 89
all 778
imp 779 89
imp 780 89
all 781
imp 782 89
imp 510 416
all 784
all 785
imp 786 547
imp 787 89
imp 788 89
imp 232 789
imp 790 89
imp 791 89
all 792
imp 793 89
imp 794 89
all 795
imp 796 89
* 1 112
= 5 798
imp 799 89
imp 797 800
imp 801 89
imp 802 89
all 803
imp 804 89
imp 783 805
all 806
all 807
all 808
= 304 69
imp 810 89
all 811
imp 812 89
imp 308 813
imp 387 814
all 815
all 816
imp 399 325
all 818
all 819
imp 820 436
imp 821 89
imp 822 89
imp 232 823
imp 824 89
imp 825 89
all 826
imp 827 89
imp 828 89
all 829
imp 830 89
imp 831 308
all 832
all 833
imp 308 834
all 835
= 563 112
imp 837 89
all 838
imp 839 89
s 146
+ 841 1
= 842 148
imp 843 89
all 844
imp 845 89
imp 108 846
imp 387 847
imp 840 848
all 849
all 850
all 851
all 852
imp 391 393
imp 191 393
= 169 452
imp 856 89
all 857
imp 858 89
imp 859 89
imp 204 860
imp 861 89
imp 862 89
imp 797 863
imp 864 89
imp 865 89
all 866
imp 867 89
imp 308 868
imp 383 869
imp 870 89
imp 855 871
imp 872 89
imp 873 89
imp 854 874
imp 875 89
imp 831 876
imp 383 877
all 878
all 879
all 880
* 112 1
= 882 17
imp 883 89
all 884
imp 885 89
= 882 69
imp 887 89
all 888
imp 889 89
imp 886 890
all 891
all 892
all 893
imp 173 108
all 895
all 896
= 25 69
imp 898 89
all 899
imp 900 89
imp 308 901
all 902
all 903
= 59 17
imp 905 89
all 906
imp 907 89
imp 451 908
imp 308 909
all 910
imp 121 89
imp 911 912
imp 913 89
imp 914 89
imp 308 915
imp 916 89
imp 917 89
all 918
imp 919 89
all 920
all 921
imp 308 197
all 923
* 5 5
* 5 925
s 926
= 58 927
imp 928 89
all 929
imp 930 89
imp 308 931
all 932
* 112 17
* 934 59
* 148 70
= 935 936
all 937
all 938
all 939
all 940
= 304 127
imp 942 89
all 943
imp 944 89
= 59 252
imp 946 89
all 947
imp 948 89
imp 562 949
imp 308 950
all 951
= 25 112
imp 953 89
all 954
imp 955 89
* 168 252
s 957
* 958 5
* 329 252
s 960
* 961 1
s 962
= 959 963
imp 964 89
all 965
imp 966 89
imp 967 89
all 968
imp 969 89
imp 292 970
imp 956 971
imp 952 972
imp 945 973
all 974
all 975
all 976
all 977
s 70
* 5 979
+ 980 1
* 17 981
s 982
s 69
* 984 979
= 983 985
all 986
all 987
all 988
= 59 112
imp 990 89
all 991
imp 992 89
imp 204 993
imp 308 994
all 995
= 7 112
imp 997 89
all 998
imp 999 89
* 6 127
s 1001
* 1002 1
* 658 17
s 1004
= 1003 1005
imp 1006 89
all 1007
imp 1008 89
imp 1000 1009
all 1010
imp 1011 89
all 1012
imp 1013 89
imp 996 1014
imp 387 1015
all 1016
all 1017
s 616
+ 934 5
* 1019 1020
+ 17 1021
* 1 1020
+ 1023 17
* 1024 329
+ 1025 5
= 1022 1026
all 1027
all 1028
all 1029
all 1030
* 658 1
= 1032 5
imp 1033 89
all 1034
imp 1035 89
+ 252 5
= 1037 664
imp 1038 89
all 1039
imp 1040 89
imp 1041 89
imp 662 1042
imp 1043 89
imp 1036 1044
imp 671 1045
all 1046
all 1047
all 1048
all 1049
all 1050
= 59 127
imp 1052 89
all 1053
imp 1054 89
imp 451 1055
imp 308 1056
all 1057
= 5 664
imp 1059 89
all 1060
imp 1061 89
imp 1062 89
imp 662 1063
imp 1064 89
= 169 252
imp 1066 89
all 1067
imp 1068 89
* 168 395
s 1070
= 7 1071
imp 1072 89
all 1073
imp 1074 89
* 1 1071
+ 1076 5
= 309 1077
imp 1078 89
all 1079
imp 1080 89
imp 1081 89
imp 1075 1082
imp 1083 89
= 112 1077
imp 1085 89
all 1086
imp 1087 89
imp 1088 89
imp 1075 1089
imp 1090 89
imp 1084 1091
imp 1069 1092
all 1093
all 1094
imp 1095 89
imp 1065 1096
imp 1097 89
imp 1098 89
all 1099
imp 1100 89
imp 451 1101
imp 1058 1102
imp 499 1103
all 1104
all 1105
all 1106
all 1107
imp 251 562
all 1109
all 1110
all 1111
all 1112
= 128 5
imp 1114 89
all 1115
imp 1116 89
* 168 127
s 1118
= 7 1119
imp 1120 89
all 1121
imp 1122 89
* 1 1119
+ 1124 5
= 112 1125
imp 1126 89
all 1127
imp 1128 89
imp 1129 89
imp 1123 1130
imp 1131 89
imp 1084 1132
imp 1069 1133
all 1134
all 1135
imp 1136 89
all 1137
imp 1138 89
imp 1117 1139
imp 911 1140
imp 308 1141
all 1142
all 1143
all 1144
all 1145
* 168 309
s 1147
= 7 1148
imp 1149 89
all 1150
imp 1151 89
* 1 1148
+ 1153 5
= 400 1154
imp 1155 89
all 1156
imp 1157 89
imp 1158 89
imp 1152 1159
imp 1160 89
imp 1161 251
imp 399 1162
all 1163
all 1164
imp 1165 89
imp 435 1166
imp 1167 89
imp 1168 89
all 1169
imp 1170 89
imp 1171 89
all 1172
imp 1173 89
all 1174
all 1175
all 1176
all 1177
* 168 400
s 1179
= 7 1180
imp 1181 89
all 1182
imp 1183 89
* 1 1180
+ 1185 5
= 511 1186
imp 1187 89
all 1188
imp 1189 89
imp 1190 89
imp 1184 1191
imp 1192 89
imp 1193 1084
imp 1069 1194
all 1195
all 1196
= 169 112
imp 1198 89
all 1199
imp 1200 89
= 252 1125
imp 1202 89
all 1203
imp 1204 89
imp 1205 89
imp 1123 1206
imp 1207 89
imp 1208 1084
imp 1201 1209
imp 1197 1210
all 1211
all 1212
all 1213
all 1214
all 1215
all 1216
all 1217
* 112 252
s 1219
+ 1220 1
= 1221 758
imp 1222 89
all 1223
imp 1224 89
+ 763 1219
= 17 1226
imp 1227 89
all 1228
imp 1229 89
imp 1230 89
imp 1225 1231
imp 1232 89
imp 1233 89
imp 755 1234
imp 1235 89
imp 1236 89
imp 232 1237
imp 1238 89
imp 1239 89
all 1240
imp 1241 89
imp 1242 89
all 1243
imp 1244 89
imp 831 1245
all 1246
all 1247
all 1248
= 217 5
imp 1250 89
all 1251
imp 1252 89
= 6 0
imp 1254 191
= 304 168
imp 1256 89
all 1257
imp 1258 89
= 8 329
imp 1260 89
all 1261
imp 1262 89
s 329
+ 1264 1
= 1265 452
imp 1266 89
all 1267
imp 1268 89
imp 1269 89
imp 1263 1270
imp 1271 89
imp 1272 89
imp 447 1273
imp 1274 89
imp 1275 89
all 1276
imp 1277 89
imp 1259 1278
imp 383 1279
imp 1280 89
imp 1255 1281
imp 1282 89
imp 1283 89
imp 392 1284
imp 1285 89
imp 1286 89
all 1287
imp 1288 89
all 1289
imp 1253 1290
all 1291
= 8 51
imp 1293 89
all 1294
imp 1295 89
imp 1296 297
imp 297 297
= 304 0
imp 1299 89
all 1300
imp 1301 89
= 8 0
imp 1303 89
all 1304
imp 1305 89
* 5 17
= 304 1307
imp 1308 89
all 1309
imp 1310 89
imp 1311 89
imp 1306 1312
imp 1313 89
imp 1314 89
imp 720 1315
imp 1316 89
imp 1317 89
all 1318
imp 1319 89
imp 1302 1320
imp 1253 1321
imp 1322 89
imp 1298 1323
imp 1324 89
imp 1325 89
imp 1297 1326
imp 1327 89
all 1328
imp 296 376
all 1330
all 1331
imp 473 89
all 1333
imp 1334 89
all 1335
all 1336
= 70 5
imp 1338 89
all 1339
imp 1340 89
imp 192 108
imp 1341 1342
all 1343
all 1344
imp 831 89
all 1346
imp 1347 89
all 1348
all 1349
= 563 533
imp 1351 89
all 1352
imp 1353 89
+ 538 127
= 17 1355
imp 1356 89
all 1357
imp 1358 89
imp 1359 89
imp 1354 1360
imp 1361 89
imp 1362 89
imp 786 1363
imp 1364 89
imp 1365 89
imp 232 1366
imp 1367 89
imp 1368 89
all 1369
imp 1370 89
imp 1371 89
all 1372
imp 1373 89
imp 797 104
imp 1374 1375
all 1376
all 1377
all 1378
all 1379
imp 399 527
all 1381
all 1382
imp 1383 436
imp 1384 89
imp 1385 89
imp 232 1386
imp 1387 89
imp 1388 89
all 1389
imp 1390 89
imp 1391 89
all 1392
imp 1393 89
+ 400 395
= 169 1395
imp 1396 89
all 1397
imp 1398 89
imp 1399 527
all 1400
all 1401
* 252 112
s 1403
+ 1404 1
+ 395 127
s 1406
* 1407 5
s 1408
= 1405 1409
imp 1410 89
all 1411
imp 1412 89
* 1 1409
+ 1414 1403
= 17 1415
imp 1416 89
all 1417
imp 1418 89
imp 1419 89
imp 1413 1420
imp 1421 89
imp 1422 89
imp 1402 1423
imp 1424 89
imp 1425 89
imp 232 1426
imp 1427 89
imp 1428 89
all 1429
imp 1430 89
imp 1431 89
all 1432
imp 1433 89
imp 1394 1434
all 1435
all 1436
imp 831 1437
all 1438
all 1439
all 1440
= 169 400
imp 1442 89
all 1443
imp 1444 89
imp 1445 527
all 1446
all 1447
* 748 5
s 1449
= 563 1450
imp 1451 89
all 1452
imp 1453 89
* 1 1450
+ 1455 127
= 17 1456
imp 1457 89
all 1458
imp 1459 89
imp 1460 89
imp 1454 1461
imp 1462 89
imp 1463 89
imp 1448 1464
imp 1465 89
imp 1466 89
imp 232 1467
imp 1468 89
imp 1469 89
all 1470
imp 1471 89
imp 1472 89
all 1473
imp 1474 89
imp 558 1341
imp 1475 1476
imp 132 1477
all 1478
all 1479
all 1480
all 1481
all 1482
= 304 252
imp 1484 89
all 1485
imp 1486 89
imp 558 108
imp 1475 1488
imp 132 1489
imp 1487 1490
all 1491
all 1492
all 1493
all 1494
all 1495
= 217 252
imp 1497 89
all 1498
imp 1499 89
+ 252 1
= 1501 51
imp 1502 89
all 1503
imp 1504 89
imp 1505 505
= 112 0
imp 1507 505
v n10
* 5 1509
s 1510
+ 1511 1
= 1512 258
imp 1513 89
all 1514
imp 1515 89
+ 263 1510
= 127 1517
imp 1518 89
all 1519
imp 1520 89
imp 1521 89
imp 1516 1522
imp 1523 89
imp 251 1524
imp 1445 1525
all 1526
all 1527
= 330 1450
imp 1529 89
all 1530
imp 1531 89
+ 1455 112
= 17 1533
imp 1534 89
all 1535
imp 1536 89
imp 1537 89
imp 1532 1538
imp 1539 89
imp 1540 89
imp 1528 1541
imp 1542 89
imp 1543 89
imp 232 1544
imp 1545 89
imp 1546 89
all 1547
imp 1548 89
imp 1549 89
all 1550
imp 1551 89
= 8 252
imp 1553 89
all 1554
imp 1555 89
+ 531 1
= 1557 691
imp 1558 89
all 1559
imp 1560 89
imp 1561 89
imp 1556 1562
imp 1563 89
imp 1564 89
imp 1552 1565
imp 1566 89
imp 1567 89
all 1568
imp 1569 89
imp 945 1570
imp 1500 1571
imp 1572 89
imp 1508 1573
imp 1574 89
imp 1575 89
imp 1506 1576
imp 1577 89
= 330 17
imp 1579 89
all 1580
imp 1581 89
= 563 5
imp 1583 89
all 1584
imp 1585 89
imp 1394 1586
imp 1582 1587
imp 1578 1588
imp 945 1589
imp 1500 1590
all 1591
all 1592
all 1593
all 1594
all 1595
imp 296 191
imp 297 191
= 304 355
imp 1599 89
all 1600
imp 1601 89
imp 1602 89
imp 1306 1603
imp 1604 89
imp 1605 89
imp 831 1606
imp 1607 89
imp 1608 89
all 1609
imp 1610 89
imp 1302 1611
imp 303 1612
imp 1613 89
imp 1598 1614
imp 1615 89
imp 1616 89
imp 1597 1617
imp 1618 89
imp 1619 191
all 1620
all 1621
imp 473 191
imp 391 1623
all 1624
all 1625
all 1626
imp 503 191
imp 505 191
imp 1394 571
imp 1630 89
imp 1631 89
all 1632
imp 1633 89
imp 499 1634
imp 495 1635
imp 1636 89
imp 1629 1637
imp 1638 89
imp 1639 89
imp 1628 1640
imp 1641 89
imp 1642 104
imp 584 1643
all 1644
all 1645
all 1646
all 1647
imp 393 89
= 217 51
imp 1650 89
all 1651
imp 1652 89
imp 1653 191
= 217 216
imp 1655 89
all 1656
imp 1657 89
* 5 216
s 1659
+ 1660 1
= 1661 258
imp 1662 89
all 1663
imp 1664 89
+ 263 1659
= 127 1666
imp 1667 89
all 1668
imp 1669 89
imp 1670 89
imp 1665 1671
imp 1672 89
imp 251 1673
imp 399 1674
all 1675
all 1676
imp 1677 436
imp 1678 89
imp 1679 89
imp 232 1680
imp 1681 89
imp 1682 89
all 1683
imp 1684 89
imp 1685 89
all 1686
imp 1687 89
= 563 1659
imp 1689 89
all 1690
imp 1691 89
imp 1692 89
imp 562 1693
imp 1694 89
imp 1695 89
imp 1688 1696
imp 1697 89
imp 1698 89
all 1699
imp 1700 89
imp 499 1701
imp 1658 1702
imp 1703 89
imp 1629 1704
imp 1705 89
imp 1706 89
imp 1654 1707
imp 1708 89
imp 1709 194
all 1710
imp 1649 1711
imp 1712 89
imp 394 1713
imp 1714 89
imp 1715 89
all 1716
imp 1717 89
all 1718
imp 1715 308
all 1720
imp 308 1721
imp 1721 308
hyp
= 0 1
imp 1725 89
imp 1726 308
imp 97 1727
spec 210 0 1724
spec 1728 1 1729
spec 97 1 1724
mp 97 1730 1731
spec 1718 1 1724
spec 181 0 1724
= 2 0
imp 1735 89
all 1736
imp 1737 89
imp 97 308
imp 1302 1739
imp 108 308
imp 387 1741
all 1742
spec 125 51 1724
spec 1743 0 1744
spec 1740 0 1745
mp 394 1724 1724
intro 1747
intro 1748
mp 1714 1724 1749
intro 1750
dne 1751
mp 393 1752 1724
imp 505 89
imp 1507 191
= 1557 1659
imp 1756 89
all 1757
imp 1758 89
imp 1759 89
imp 1556 1760
imp 1761 89
imp 1762 89
imp 1688 1763
imp 1764 89
imp 1765 89
all 1766
imp 1767 89
imp 945 1768
imp 1658 1769
imp 1770 89
imp 1755 1771
imp 1772 89
imp 1773 89
imp 1654 1774
imp 1775 89
imp 1776 194
all 1777
imp 1754 1778
imp 1779 89
imp 1629 1780
imp 1781 89
imp 1782 308
spec 1783 1 1724
mp 1715 1784 1724
subst 308 1 0 1753 1785
mp 1302 1746 1786
spec 97 0 1724
mp 1738 1787 1788
mp 1302 1734 1789
mp 89 1724 1790
intro 1791
gen 1792
mp 1717 1733 1793
intro 1794
dne 1795
intro 1796
refl 0
law 1798
subst 191 0 1 1724 1799
mp 191 1797 1800
intro 1801
mp 1726 1732 1802
intro 1803
mp 1723 1724 1804
imp 1709 89
all 1806
= 330 1659
imp 1808 89
all 1809
imp 1810 89
imp 1811 89
imp 451 1812
imp 1813 89
imp 1814 89
imp 1688 1815
imp 1816 89
imp 1817 89
all 1818
imp 1819 89
imp 387 1820
imp 1658 1821
imp 1822 89
imp 394 1823
imp 1824 89
imp 1825 89
imp 1654 1826
imp 1827 89
imp 1828 89
all 1829
imp 1830 89
spec 1336 216 1724
spec 1831 5 1832
= 1 17
= 17 193
imp 1776 1835
all 1836
imp 1754 1837
imp 1838 89
imp 506 1839
mp 1838 1724 1724
intro 1841
intro 1842
mp 1840 1724 1843
intro 1844
dne 1845
= 0 17
imp 308 1726
spec 189 0 1724
spec 1848 17 1849
mp 499 1850 1724
= 1 112
refl 17
law 1853
subst 1852 17 0 1724 1854
mp 1847 1851 1855
intro 1856
mp 1754 1846 1857
spec 1836 1 1858
mp 1709 1859 1724
refl 5
law 1861
subst 1834 5 193 1860 1862
spec 483 1 1724
subst 308 193 5 1863 1864
mp 387 1724 1865
intro 1866
gen 1867
mp 1807 1833 1868
intro 1869
dne 1870
intro 1871
gen 1872
intro 1873
mp 1722 1805 1874
intro 1875
gen 1876
intro 1877
spec 1831 1 1832
imp 1782 89
all 1880
imp 1881 89
= 193 0
imp 393 1883
= 6 193
imp 1709 1885
all 1886
imp 1649 1887
imp 1888 89
imp 1884 1889
imp 1890 89
spec 1880 193 1724
mp 393 1724 1724
intro 1893
dne 1894
intro 1895
mp 1884 1724 1896
= 168 193
imp 1653 393
imp 510 1674
all 1900
all 1901
imp 1902 547
imp 1903 89
imp 1904 89
imp 232 1905
imp 1906 89
imp 1907 89
all 1908
imp 1909 89
imp 1910 89
all 1911
imp 1912 89
imp 1913 1696
imp 1914 89
imp 1915 89
all 1916
imp 1917 89
imp 499 1918
imp 1658 1919
imp 1920 89
imp 506 1921
imp 1922 89
imp 1923 89
imp 1899 1924
imp 1925 89
imp 1653 505
imp 1445 1674
all 1928
all 1929
imp 1930 1541
imp 1931 89
imp 1932 89
imp 232 1933
imp 1934 89
imp 1935 89
all 1936
imp 1937 89
imp 1938 89
all 1939
imp 1940 89
imp 1941 1763
imp 1942 89
imp 1943 89
all 1944
imp 1945 89
imp 945 1946
imp 1658 1947
imp 1948 89
imp 1508 1949
imp 1950 89
imp 1951 89
imp 1927 1952
imp 1953 89
= 17 1
imp 1776 1955
imp 1954 1956
= 127 0
imp 1958 393
= 8 395
imp 1960 89
all 1961
imp 1962 89
+ 748 1
= 1964 1659
imp 1965 89
all 1966
imp 1967 89
imp 1968 89
imp 1963 1969
imp 1970 89
imp 1971 89
imp 1913 1972
imp 1973 89
imp 1974 89
all 1975
imp 1976 89
imp 1487 1977
imp 1658 1978
imp 1979 89
imp 1959 1980
imp 1981 89
imp 1982 89
imp 1899 1983
imp 1984 89
imp 1958 191
imp 1688 1972
imp 1987 89
imp 1988 89
all 1989
imp 1990 89
imp 1487 1991
imp 1658 1992
imp 1993 89
imp 1986 1994
imp 1995 89
imp 1996 89
imp 1654 1997
imp 1998 89
imp 1999 104
imp 1985 2000
all 2001
imp 1709 104
imp 1926 2003
all 2004
all 2005
spec 1647 216 1724
spec 2006 17 2007
spec 2002 5 2008
spec 1957 1 2009
mp 1926 2010 1724
mp 1709 2011 1724
refl 6
law 2013
subst 1898 5 1 2012 2014
intro 2015
gen 2016
intro 2017
mp 1888 1897 2018
intro 2019
mp 1891 1892 2020
intro 2021
mp 1882 1724 2022
intro 2023
gen 2024
mp 1830 1879 2025
intro 2026
dne 2027
mp 1718 1724 2028
intro 2029
= 0 193
imp 1828 2031
all 2032
imp 192 2033
imp 2034 89
imp 299 2035
imp 2036 89
spec 1716 0 1724
intro 1799
mp 299 1724 2039
mp 191 1724 1724
intro 2041
dne 2042
intro 2043
mp 2034 2040 2044
intro 2045
mp 2037 2038 2046
intro 2047
mp 1718 1724 2048
intro 2049
mp 192 2030 2050
intro 2051
dne 2052
gen 2053
mp 1719 1878 2054
intro 2055
imp 503 89
imp 451 1955
imp 121 2058
spec 214 5 1724
spec 2059 1 2060
imp 292 89
spec 490 1 1724
spec 489 5 2063
imp 1505 191
imp 399 1525
all 2066
all 2067
imp 2068 436
imp 2069 89
imp 2070 89
imp 232 2071
imp 2072 89
imp 2073 89
all 2074
imp 2075 89
imp 2076 89
all 2077
imp 2078 89
imp 2079 1565
imp 2080 89
imp 2081 89
all 2082
imp 2083 89
imp 945 2084
imp 1500 2085
imp 2086 89
imp 1755 2087
imp 2088 89
imp 2089 89
imp 2065 2090
imp 2091 89
imp 2092 2084
imp 945 2093
imp 1500 2094
= 217 395
imp 2096 89
all 2097
imp 2098 89
+ 395 1
= 2100 51
imp 2101 89
all 2102
imp 2103 89
imp 2104 191
v n11
* 5 2106
s 2107
+ 2108 1
= 2109 258
imp 2110 89
all 2111
imp 2112 89
+ 263 2107
= 127 2114
imp 2115 89
all 2116
imp 2117 89
imp 2118 89
imp 2113 2119
imp 2120 89
imp 251 2121
imp 399 2122
all 2123
all 2124
imp 2125 436
imp 2126 89
imp 2127 89
imp 232 2128
imp 2129 89
imp 2130 89
all 2131
imp 2132 89
imp 2133 89
all 2134
imp 2135 89
= 330 310
imp 2137 89
all 2138
imp 2139 89
imp 2140 89
imp 451 2141
imp 2142 89
imp 2143 89
imp 2136 2144
imp 2145 89
imp 2146 89
all 2147
imp 2148 89
imp 387 2149
imp 2099 2150
imp 2151 89
imp 394 2152
imp 2153 89
imp 2154 89
imp 2105 2155
imp 2156 89
imp 2157 2149
imp 387 2158
imp 2099 2159
all 2160
spec 478 112 1724
spec 2161 17 2162
spec 2095 5 2163
mp 495 2164 1724
mp 499 2165 1724
mp 584 2166 1724
= 563 127
imp 2168 89
all 2169
imp 2170 89
spec 181 112 1724
= 1557 17
imp 2173 89
all 2174
imp 2175 89
= 1557 5
imp 2177 89
all 2178
imp 2179 89
imp 108 2180
imp 2176 2181
= 1964 17
imp 2183 89
all 2184
imp 2185 89
= 1964 5
imp 2187 89
all 2188
imp 2189 89
imp 108 2190
imp 2186 2191
all 2192
spec 125 329 1724
spec 2193 1 2194
spec 2182 112 2195
imp 1505 393
imp 1507 393
imp 510 1525
all 2199
all 2200
imp 2201 547
imp 2202 89
imp 2203 89
imp 232 2204
imp 2205 89
imp 2206 89
all 2207
imp 2208 89
imp 2209 89
all 2210
imp 2211 89
imp 2212 1565
imp 2213 89
imp 2214 89
all 2215
imp 2216 89
imp 945 2217
imp 1500 2218
imp 2219 89
imp 2198 2220
imp 2221 89
imp 2222 89
imp 2197 2223
imp 2224 89
imp 2104 505
imp 1958 505
imp 1445 2122
all 2228
all 2229
imp 2230 1541
imp 2231 89
imp 2232 89
imp 232 2233
imp 2234 89
imp 2235 89
all 2236
imp 2237 89
imp 2238 89
all 2239
imp 2240 89
= 1964 310
imp 2242 89
all 2243
imp 2244 89
imp 2245 89
imp 1963 2246
imp 2247 89
imp 2248 89
imp 2241 2249
imp 2250 89
imp 2251 89
all 2252
imp 2253 89
imp 1487 2254
imp 2099 2255
imp 2256 89
imp 2227 2257
imp 2258 89
imp 2259 89
imp 2226 2260
imp 2261 89
= 330 127
imp 2263 89
all 2264
imp 2265 89
imp 1552 2180
imp 2266 2267
imp 2262 2268
imp 1487 2269
imp 2099 2270
= 217 309
imp 2272 89
all 2273
imp 2274 89
= 304 395
imp 2276 89
all 2277
imp 2278 89
+ 309 1
= 2280 51
imp 2281 89
all 2282
imp 2283 89
imp 2284 1507
= 252 0
imp 2286 1507
= 169 511
imp 2288 89
all 2289
imp 2290 89
v n12
* 5 2292
s 2293
+ 2294 1
= 2295 258
imp 2296 89
all 2297
imp 2298 89
+ 263 2293
= 127 2300
imp 2301 89
all 2302
imp 2303 89
imp 2304 89
imp 2299 2305
imp 2306 89
imp 251 2307
imp 2291 2308
all 2309
all 2310
s 309
* 2312 5
s 2313
= 330 2314
imp 2315 89
all 2316
imp 2317 89
* 1 2314
+ 2319 112
= 17 2320
imp 2321 89
all 2322
imp 2323 89
imp 2324 89
imp 2318 2325
imp 2326 89
imp 2327 89
imp 2311 2328
imp 2329 89
imp 2330 89
imp 232 2331
imp 2332 89
imp 2333 89
all 2334
imp 2335 89
imp 2336 89
all 2337
imp 2338 89
= 8 309
imp 2340 89
all 2341
imp 2342 89
+ 2312 1
= 2344 401
imp 2345 89
all 2346
imp 2347 89
imp 2348 89
imp 2343 2349
imp 2350 89
imp 2351 89
imp 2339 2352
imp 2353 89
imp 2354 89
all 2355
imp 2356 89
imp 2279 2357
imp 2275 2358
imp 2359 89
imp 2287 2360
imp 2361 89
imp 2362 89
imp 2285 2363
imp 2364 89
= 563 17
imp 2366 89
all 2367
imp 2368 89
imp 2136 2190
imp 2369 2370
imp 2365 2371
imp 2279 2372
imp 2275 2373
all 2374
= 217 400
imp 2376 89
all 2377
imp 2378 89
= 304 309
imp 2380 89
all 2381
imp 2382 89
+ 400 1
= 2384 51
imp 2385 89
all 2386
imp 2387 89
imp 2388 505
= 395 0
imp 2390 505
v n13
* 5 2392
s 2393
+ 2394 1
= 2395 258
imp 2396 89
all 2397
imp 2398 89
+ 263 2393
= 127 2400
imp 2401 89
all 2402
imp 2403 89
imp 2404 89
imp 2399 2405
imp 2406 89
imp 251 2407
imp 1445 2408
all 2409
all 2410
imp 2411 1541
imp 2412 89
imp 2413 89
imp 232 2414
imp 2415 89
imp 2416 89
all 2417
imp 2418 89
imp 2419 89
all 2420
imp 2421 89
= 8 400
imp 2423 89
all 2424
imp 2425 89
s 400
+ 2427 1
= 2428 512
imp 2429 89
all 2430
imp 2431 89
imp 2432 89
imp 2426 2433
imp 2434 89
imp 2435 89
imp 2422 2436
imp 2437 89
imp 2438 89
all 2439
imp 2440 89
imp 2383 2441
imp 2379 2442
imp 2443 89
imp 2391 2444
imp 2445 89
imp 2446 89
imp 2389 2447
imp 2448 89
imp 399 2308
all 2450
all 2451
imp 2452 436
imp 2453 89
imp 2454 89
imp 232 2455
imp 2456 89
imp 2457 89
all 2458
imp 2459 89
imp 2460 89
all 2461
imp 2462 89
= 2344 5
imp 2464 89
all 2465
imp 2466 89
imp 2463 2467
imp 1582 2468
imp 2449 2469
imp 2383 2470
imp 2379 2471
all 2472
all 2473
= 217 511
imp 2475 89
all 2476
imp 2477 89
+ 511 1
= 2479 51
imp 2480 89
all 2481
imp 2482 89
imp 2483 505
v n14
* 5 2485
s 2486
+ 2487 1
= 2488 258
imp 2489 89
all 2490
imp 2491 89
+ 263 2486
= 127 2493
imp 2494 89
all 2495
imp 2496 89
imp 2497 89
imp 2492 2498
imp 2499 89
imp 251 2500
imp 1445 2501
all 2502
all 2503
imp 2504 1541
imp 2505 89
imp 2506 89
imp 232 2507
imp 2508 89
imp 2509 89
all 2510
imp 2511 89
imp 2512 89
all 2513
imp 2514 89
= 1557 1510
imp 2516 89
all 2517
imp 2518 89
imp 2519 89
imp 1556 2520
imp 2521 89
imp 2522 89
imp 2515 2523
imp 2524 89
imp 2525 89
all 2526
imp 2527 89
imp 945 2528
imp 2478 2529
imp 2530 89
imp 1508 2531
imp 2532 89
imp 2533 89
imp 2484 2534
imp 2535 89
imp 399 2408
all 2537
all 2538
imp 2539 436
imp 2540 89
imp 2541 89
imp 232 2542
imp 2543 89
imp 2544 89
all 2545
imp 2546 89
imp 2547 89
all 2548
imp 2549 89
imp 2550 1586
imp 1582 2551
imp 2536 2552
imp 945 2553
imp 2478 2554
all 2555
all 2556
all 2557
spec 1595 127 1724
spec 2558 112 2559
spec 2474 5 2560
spec 2375 17 2561
spec 2271 1 2562
mp 1500 2563 1724
mp 945 2564 1724
mp 2225 2565 1724
mp 1201 2566 1724
mp 558 2567 1724
mp 1586 2196 2568
mp 562 2569 1724
mp 2171 2172 2570
intro 2571
mp 567 1724 1724
intro 2573
intro 2574
mp 569 1724 2575
intro 2576
dne 2577
mp 567 2572 2578
intro 2579
mp 562 1724 1724
intro 2581
intro 2582
mp 569 1724 2583
intro 2584
dne 2585
mp 562 2580 2586
intro 2587
mp 570 1724 1724
intro 2589
intro 2590
mp 572 1724 2591
intro 2592
dne 2593
mp 570 2588 2594
intro 2595
mp 558 1724 1724
intro 2597
intro 2598
mp 572 1724 2599
intro 2600
dne 2601
mp 558 2596 2602
intro 2603
mp 573 2604 1724
mp 89 1724 2605
intro 2606
gen 2607
mp 575 2167 2608
intro 2609
dne 2610
intro 2611
mp 2062 2064 2612
mp 108 2061 2613
= 330 5
imp 2615 89
all 2616
imp 2617 89
imp 2618 89
imp 2619 451
spec 490 5 1724
spec 2620 1 2621
spec 2095 1 2163
mp 495 2623 1724
mp 499 2624 1724
mp 1642 2625 1724
imp 2104 1507
imp 1958 1507
imp 2291 2122
all 2629
all 2630
imp 2631 2328
imp 2632 89
imp 2633 89
imp 232 2634
imp 2635 89
imp 2636 89
all 2637
imp 2638 89
imp 2639 89
all 2640
imp 2641 89
imp 2642 2249
imp 2643 89
imp 2644 89
all 2645
imp 2646 89
imp 1487 2647
imp 2099 2648
imp 2649 89
imp 2628 2650
imp 2651 89
imp 2652 89
imp 2627 2653
imp 2654 89
imp 2212 2180
imp 840 2656
imp 2655 2657
imp 1487 2658
imp 2099 2659
imp 2284 1958
imp 2286 1958
= 169 1509
imp 2663 89
all 2664
imp 2665 89
imp 2666 2308
all 2667
all 2668
* 2427 5
s 2670
= 330 2671
imp 2672 89
all 2673
imp 2674 89
* 1 2671
+ 2676 112
= 17 2677
imp 2678 89
all 2679
imp 2680 89
imp 2681 89
imp 2675 2682
imp 2683 89
imp 2684 89
imp 2669 2685
imp 2686 89
imp 2687 89
imp 232 2688
imp 2689 89
imp 2690 89
all 2691
imp 2692 89
imp 2693 89
all 2694
imp 2695 89
imp 2696 2352
imp 2697 89
imp 2698 89
all 2699
imp 2700 89
imp 2279 2701
imp 2275 2702
imp 2703 89
imp 2662 2704
imp 2705 89
imp 2706 89
imp 2661 2707
imp 2708 89
imp 2176 2370
imp 2709 2710
imp 2279 2711
imp 2275 2712
all 2713
spec 2474 17 2560
spec 2714 5 2715
spec 2660 1 2716
mp 1500 2717 1724
mp 945 2718 1724
mp 1578 2719 1724
mp 1582 2720 1724
mp 1394 2721 1724
mp 1586 2196 2722
mp 562 2723 1724
mp 2171 2172 2724
intro 2725
mp 567 2726 2578
intro 2727
mp 562 2728 2586
intro 2729
mp 1630 1724 2591
intro 2731
dne 2732
mp 570 2730 2733
intro 2734
mp 1394 1724 1724
intro 2736
intro 2737
mp 1630 1724 2738
intro 2739
dne 2740
mp 1394 2735 2741
intro 2742
mp 1631 2743 1724
mp 89 1724 2744
intro 2745
gen 2746
mp 1633 2626 2747
intro 2748
dne 2749
intro 2750
mp 488 2622 2751
mp 204 2614 2752
intro 2753
imp 1847 89
= 2 112
imp 2756 89
all 2757
imp 2758 89
spec 1728 17 1729
spec 97 17 1724
mp 2759 2760 2761
subst 191 0 17 1724 1799
mp 505 1724 2763
intro 2764
mp 2755 2762 2765
mp 499 2754 2766
intro 2767
= 1501 5
imp 2769 89
all 2770
imp 2771 89
imp 2772 89
= 7 252
imp 2774 89
all 2775
imp 2776 89
imp 2773 2777
spec 486 112 1724
spec 2778 51 2779
mp 2057 2780 1724
mp 495 2768 2781
mp 104 1724 2782
intro 2783
= 1 5
= 304 253
imp 2786 89
all 2787
imp 2788 89
imp 2789 89
imp 1306 2790
imp 2791 89
imp 2792 89
imp 1394 2793
imp 2794 89
imp 2795 89
all 2796
imp 2797 89
imp 1302 2798
imp 495 2799
imp 2800 89
imp 1598 2801
imp 2802 89
imp 2803 89
imp 1628 2804
imp 2805 89
= 304 691
imp 2807 89
all 2808
imp 2809 89
imp 2810 89
imp 1306 2811
imp 2812 89
imp 2813 89
imp 2079 2814
imp 2815 89
imp 2816 89
all 2817
imp 2818 89
imp 1302 2819
imp 1500 2820
imp 2821 89
imp 1598 2822
imp 2823 89
imp 2824 89
imp 2065 2825
imp 2826 89
imp 2827 191
spec 1621 112 1724
spec 2828 1 2829
= 169 691
imp 2831 89
all 2832
imp 2833 89
imp 2834 89
imp 204 2835
imp 2836 89
imp 2837 89
imp 2212 2838
imp 2839 89
imp 2840 89
all 2841
imp 2842 89
imp 308 2843
imp 1500 2844
imp 2845 89
imp 855 2846
imp 2847 89
imp 2848 89
imp 2197 2849
imp 2850 89
subst 2851 17 0 1724 1724
mp 2806 2830 2852
refl 1
law 2854
subst 2785 1 0 2853 2855
imp 297 393
imp 558 2793
imp 2858 89
imp 2859 89
all 2860
imp 2861 89
imp 1302 2862
imp 495 2863
imp 2864 89
imp 2857 2865
imp 2866 89
imp 2867 89
imp 504 2868
imp 2869 89
spec 2828 5 2829
imp 191 505
imp 1552 2838
imp 2873 89
imp 2874 89
all 2875
imp 2876 89
imp 308 2877
imp 1500 2878
imp 2879 89
imp 2872 2880
imp 2881 89
imp 2882 89
imp 1506 2883
imp 2884 89
subst 2885 17 0 1724 1724
mp 2870 2871 2886
subst 1955 0 1 2856 2887
mp 104 1724 2888
intro 2889
mp 1754 2784 2890
intro 2891
dne 2892
mp 104 1724 2893
intro 2894
imp 2092 191
imp 1505 2896
imp 2157 191
imp 2104 2898
all 2899
spec 1626 112 1724
spec 2900 17 2901
spec 2897 1 2902
mp 503 2903 1724
mp 1642 2904 1724
subst 2785 1 0 2905 2855
spec 2897 5 2902
mp 503 2907 1724
mp 584 2908 1724
subst 1955 0 1 2906 2909
mp 104 1724 2910
intro 2911
mp 2057 2895 2912
intro 2913
dne 2914
intro 2915
intro 2916
gen 2917
gen 2918
gen 2919
gen 2920
mp 1648 2056 2921
intro 2922
mp 392 1724 1724
intro 2924
intro 2925
mp 472 1724 2926
intro 2927
dne 2928
mp 391 2929 1724
intro 2930
intro 2931
gen 2932
gen 2933
gen 2934
mp 1627 2923 2935
intro 2936
mp 1616 1724 1724
intro 2938
intro 2939
mp 1618 1724 2940
intro 2941
dne 2942
mp 1598 1724 1724
intro 2944
intro 2945
mp 1615 2943 2946
intro 2947
dne 2948
mp 297 2949 1799
intro 2950
gen 2951
gen 2952
mp 1622 2937 2953
intro 2954
imp 2136 2249
imp 2956 89
imp 2957 89
all 2958
imp 2959 89
imp 1487 2960
imp 2099 2961
imp 2962 89
imp 1986 2963
imp 2964 89
imp 2965 89
imp 2105 2966
imp 2967 89
imp 2968 2960
imp 1487 2969
imp 2099 2970
imp 2284 191
= 330 401
imp 2973 89
all 2974
imp 2975 89
imp 2976 89
imp 451 2977
imp 2978 89
imp 2979 89
imp 2463 2980
imp 2981 89
imp 2982 89
all 2983
imp 2984 89
imp 387 2985
imp 2275 2986
imp 2987 89
imp 394 2988
imp 2989 89
imp 2990 89
imp 2972 2991
imp 2992 89
imp 2993 2985
imp 387 2994
imp 2275 2995
all 2996
spec 478 127 1724
spec 2997 112 2998
spec 2971 17 2999
mp 1500 3000 1724
mp 945 3001 1724
mp 1578 3002 1724
+ 691 1
= 3004 17
imp 3005 89
all 3006
imp 3007 89
* 17 309
= 1964 3009
imp 3010 89
all 3011
imp 3012 89
+ 3009 1
= 3014 5
imp 3015 89
all 3016
imp 3017 89
imp 3018 2190
imp 3013 3019
= 2344 17
imp 3021 89
all 3022
imp 3023 89
imp 108 2467
imp 3024 3025
all 3026
* 1 252
spec 125 420 1724
spec 3027 3028 3029
spec 3020 5 3030
mp 1561 3031 1724
imp 2201 1363
imp 3033 89
imp 3034 89
imp 232 3035
imp 3036 89
imp 3037 89
all 3038
imp 3039 89
imp 3040 89
all 3041
imp 3042 89
= 169 2427
imp 3044 89
all 3045
imp 3046 89
imp 3047 1525
all 3048
all 3049
* 112 400
s 3051
+ 3052 1
s 748
* 3054 5
s 3055
= 3053 3056
imp 3057 89
all 3058
imp 3059 89
* 1 3056
+ 3061 3051
= 17 3062
imp 3063 89
all 3064
imp 3065 89
imp 3066 89
imp 3060 3067
imp 3068 89
imp 3069 89
imp 3050 3070
imp 3071 89
imp 3072 89
imp 232 3073
imp 3074 89
imp 3075 89
all 3076
imp 3077 89
imp 3078 89
all 3079
imp 3080 89
= 1557 127
imp 3082 89
all 3083
imp 3084 89
s 511
= 169 3086
imp 3087 89
all 3088
imp 3089 89
imp 3090 2122
all 3091
all 3092
* 127 511
s 3094
+ 3095 1
s 2312
* 3097 5
s 3098
= 3096 3099
imp 3100 89
all 3101
imp 3102 89
* 1 3099
+ 3104 3094
= 17 3105
imp 3106 89
all 3107
imp 3108 89
imp 3109 89
imp 3103 3110
imp 3111 89
imp 3112 89
imp 3093 3113
imp 3114 89
imp 3115 89
imp 232 3116
imp 3117 89
imp 3118 89
all 3119
imp 3120 89
imp 3121 89
all 3122
imp 3123 89
imp 2241 3018
imp 3124 3125
imp 3085 3126
imp 2383 3127
= 304 400
imp 3129 89
all 3130
imp 3131 89
= 1964 252
imp 3133 89
all 3134
imp 3135 89
s 1509
= 169 3137
imp 3138 89
all 3139
imp 3140 89
imp 3141 2308
all 3142
all 3143
s 2427
* 3145 5
s 3146
= 563 3147
imp 3148 89
all 3149
imp 3150 89
* 1 3147
+ 3152 127
= 17 3153
imp 3154 89
all 3155
imp 3156 89
imp 3157 89
imp 3151 3158
imp 3159 89
imp 3160 89
imp 3144 3161
imp 3162 89
imp 3163 89
imp 232 3164
imp 3165 89
imp 3166 89
all 3167
imp 3168 89
imp 3169 89
all 3170
imp 3171 89
imp 2339 108
imp 3172 3173
imp 3136 3174
imp 3132 3175
all 3176
= 304 511
imp 3178 89
all 3179
imp 3180 89
= 2344 112
imp 3182 89
all 3183
imp 3184 89
s 2106
= 169 3186
imp 3187 89
all 3188
imp 3189 89
imp 3190 2408
all 3191
all 3192
s 3086
* 3194 5
s 3195
= 563 3196
imp 3197 89
all 3198
imp 3199 89
* 1 3196
+ 3201 127
= 17 3202
imp 3203 89
all 3204
imp 3205 89
imp 3206 89
imp 3200 3207
imp 3208 89
imp 3209 89
imp 3193 3210
imp 3211 89
imp 3212 89
imp 232 3213
imp 3214 89
imp 3215 89
all 3216
imp 3217 89
imp 3218 89
all 3219
imp 3220 89
imp 510 2408
all 3222
all 3223
imp 3224 547
imp 3225 89
imp 3226 89
imp 232 3227
imp 3228 89
imp 3229 89
all 3230
imp 3231 89
imp 3232 89
all 3233
imp 3234 89
imp 3235 108
imp 3221 3236
imp 3185 3237
imp 3181 3238
all 3239
all 3240
= 304 1509
imp 3242 89
all 3243
imp 3244 89
imp 2504 1464
imp 3246 89
imp 3247 89
imp 232 3248
imp 3249 89
imp 3250 89
all 3251
imp 3252 89
imp 3253 89
all 3254
imp 3255 89
imp 510 2501
all 3257
all 3258
imp 3259 547
imp 3260 89
imp 3261 89
imp 232 3262
imp 3263 89
imp 3264 89
all 3265
imp 3266 89
imp 3267 89
all 3268
imp 3269 89
imp 3270 108
imp 3256 3271
imp 132 3272
imp 3245 3273
all 3274
all 3275
all 3276
spec 1495 252 1724
spec 3277 329 3278
spec 3241 17 3279
spec 3177 3028 3280
spec 3128 5 3281
= 304 216
imp 3283 89
all 3284
imp 3285 89
imp 1253 308
imp 3286 3287
spec 1743 216 1744
spec 3288 252 3289
spec 102 51 1724
mp 3286 3290 3291
mp 2099 3292 1724
mp 2279 3282 3293
mp 840 3294 1724
* 112 511
s 3296
+ 3297 1
= 3298 3099
imp 3299 89
all 3300
imp 3301 89
+ 3104 3296
= 17 3303
imp 3304 89
all 3305
imp 3306 89
imp 3307 89
imp 3302 3308
imp 3309 89
imp 3310 89
imp 3093 3311
imp 3312 89
imp 3313 89
imp 232 3314
imp 3315 89
imp 3316 89
all 3317
imp 3318 89
imp 3319 89
all 3320
imp 3321 89
imp 2642 3322
imp 752 2308
all 3324
all 3325
* 112 1509
s 3327
+ 3328 1
= 3329 758
imp 3330 89
all 3331
imp 3332 89
+ 763 3327
= 17 3334
imp 3335 89
all 3336
imp 3337 89
imp 3338 89
imp 3333 3339
imp 3340 89
imp 3341 89
imp 3326 3342
imp 3343 89
imp 3344 89
imp 232 3345
imp 3346 89
imp 3347 89
all 3348
imp 3349 89
imp 3350 89
all 3351
imp 3352 89
imp 2463 3353
all 3354
spec 1248 252 1724
spec 3355 112 3356
spec 3323 1 3357
mp 1552 3358 1724
mp 3081 3295 3359
mp 3043 3360 1724
mp 3008 3032 3361
intro 3362
mp 1561 1724 1724
intro 3364
intro 3365
mp 1563 1724 3366
intro 3367
dne 3368
mp 1561 3363 3369
intro 3370
mp 1556 1724 1724
intro 3372
intro 3373
mp 1563 1724 3374
intro 3375
dne 3376
mp 1556 3371 3377
intro 3378
mp 1564 1724 1724
intro 3380
intro 3381
mp 1566 1724 3382
intro 3383
dne 3384
mp 1564 3379 3385
intro 3386
mp 1552 1724 1724
intro 3388
intro 3389
mp 1566 1724 3390
intro 3391
dne 3392
mp 1552 3387 3393
intro 3394
mp 1567 3395 1724
mp 2176 1724 3396
intro 3397
gen 3398
mp 1569 3003 3399
intro 3400
dne 3401
intro 3402
intro 3403
intro 3404
intro 3405
intro 3406
gen 3407
gen 3408
gen 3409
gen 3410
gen 3411
mp 1596 2955 3412
intro 3413
= 882 5
imp 3415 89
all 3416
imp 3417 89
imp 192 121
imp 3418 3419
spec 1344 5 1724
spec 3420 1 3421
= 1501 127
imp 3423 89
all 3424
imp 3425 89
imp 2291 1525
all 3427
all 3428
= 1557 2314
imp 3430 89
all 3431
imp 3432 89
+ 2319 252
= 17 3434
imp 3435 89
all 3436
imp 3437 89
imp 3438 89
imp 3433 3439
imp 3440 89
imp 3441 89
imp 3429 3442
imp 3443 89
imp 3444 89
imp 232 3445
imp 3446 89
imp 3447 89
all 3448
imp 3449 89
imp 3450 89
all 3451
imp 3452 89
imp 1552 3418
imp 3453 3454
imp 3426 3455
= 2100 252
imp 3457 89
all 3458
imp 3459 89
imp 2666 2122
all 3461
all 3462
= 563 2671
imp 3464 89
all 3465
imp 3466 89
+ 2676 127
= 17 3468
imp 3469 89
all 3470
imp 3471 89
imp 3472 89
imp 3467 3473
imp 3474 89
imp 3475 89
imp 3463 3476
imp 3477 89
imp 3478 89
imp 232 3479
imp 3480 89
imp 3481 89
all 3482
imp 3483 89
imp 3484 89
all 3485
imp 3486 89
imp 2642 1341
imp 3487 3488
imp 3460 3489
all 3490
= 2280 112
imp 3492 89
all 3493
imp 3494 89
= 169 2106
imp 3496 89
all 3497
imp 3498 89
imp 3499 2308
all 3500
all 3501
* 3086 5
s 3503
= 563 3504
imp 3505 89
all 3506
imp 3507 89
* 1 3504
+ 3509 127
= 17 3510
imp 3511 89
all 3512
imp 3513 89
imp 3514 89
imp 3508 3515
imp 3516 89
imp 3517 89
imp 3502 3518
imp 3519 89
imp 3520 89
imp 232 3521
imp 3522 89
imp 3523 89
all 3524
imp 3525 89
imp 3526 89
all 3527
imp 3528 89
imp 510 2308
all 3530
all 3531
imp 3532 547
imp 3533 89
imp 3534 89
imp 232 3535
imp 3536 89
imp 3537 89
all 3538
imp 3539 89
imp 3540 89
all 3541
imp 3542 89
imp 3543 1341
imp 3529 3544
imp 3495 3545
all 3546
all 3547
imp 2411 1464
imp 3549 89
imp 3550 89
imp 232 3551
imp 3552 89
imp 3553 89
all 3554
imp 3555 89
imp 3556 89
all 3557
imp 3558 89
imp 3235 1341
imp 3559 3560
imp 132 3561
all 3562
all 3563
all 3564
spec 1482 127 1724
spec 3565 112 3566
spec 3548 17 3567
spec 3491 5 3568
spec 3456 1 3569
mp 132 3570 1724
mp 1475 3571 1724
mp 558 3572 1724
mp 1341 3422 3573
spec 1848 1 1849
imp 1552 308
imp 2136 308
all 3577
spec 835 127 1724
mp 1487 3579 1724
spec 3578 17 3580
spec 3576 1 3581
mp 558 3582 1724
mp 308 3575 3583
subst 2785 1 0 1724 2855
mp 1725 3584 3585
intro 3586
mp 192 3574 3587
intro 3588
intro 3589
intro 3590
intro 3591
gen 3592
gen 3593
gen 3594
gen 3595
gen 3596
mp 1496 3414 3597
intro 3598
imp 2136 89
all 3600
imp 2463 89
all 3602
imp 3603 89
spec 1349 252 1724
spec 3604 1 3605
* 127 1
= 3607 112
imp 3608 89
all 3609
imp 3610 89
* 252 1
= 3612 5
imp 3613 89
all 3614
imp 3615 89
imp 2631 3442
imp 3617 89
imp 3618 89
imp 232 3619
imp 3620 89
imp 3621 89
all 3622
imp 3623 89
imp 3624 89
all 3625
imp 3626 89
* 395 112
s 3628
+ 3629 1
= 3630 2314
imp 3631 89
all 3632
imp 3633 89
+ 2319 3628
= 17 3635
imp 3636 89
all 3637
imp 3638 89
imp 3639 89
imp 3634 3640
imp 3641 89
imp 3642 89
imp 2631 3643
imp 3644 89
imp 3645 89
imp 232 3646
imp 3647 89
imp 3648 89
all 3649
imp 3650 89
imp 3651 89
all 3652
imp 3653 89
* 309 127
s 3655
+ 3656 1
= 3657 2671
imp 3658 89
all 3659
imp 3660 89
+ 2676 3655
= 17 3662
imp 3663 89
all 3664
imp 3665 89
imp 3666 89
imp 3661 3667
imp 3668 89
imp 3669 89
imp 2669 3670
imp 3671 89
imp 3672 89
imp 232 3673
imp 3674 89
imp 3675 89
all 3676
imp 3677 89
imp 3678 89
all 3679
imp 3680 89
* 127 5
= 3682 1
imp 2696 3683
imp 3681 3684
imp 3499 2408
all 3686
all 3687
imp 3688 3518
imp 3689 89
imp 3690 89
imp 232 3691
imp 3692 89
imp 3693 89
all 3694
imp 3695 89
imp 3696 89
all 3697
imp 3698 89
= 330 3504
imp 3700 89
all 3701
imp 3702 89
+ 3509 112
= 17 3704
imp 3705 89
all 3706
imp 3707 89
imp 3708 89
imp 3703 3709
imp 3710 89
imp 3711 89
imp 3688 3712
imp 3713 89
imp 3714 89
imp 232 3715
imp 3716 89
imp 3717 89
all 3718
imp 3719 89
imp 3720 89
all 3721
imp 3722 89
imp 3723 104
imp 3699 3724
all 3725
imp 3259 1363
imp 3727 89
imp 3728 89
imp 232 3729
imp 3730 89
imp 3731 89
all 3732
imp 3733 89
imp 3734 89
all 3735
imp 3736 89
imp 3270 104
imp 3737 3738
all 3739
all 3740
spec 1379 395 1724
spec 3741 127 3742
spec 3726 882 3743
spec 3685 17 3744
imp 1069 2308
all 3746
all 3747
* 329 5
s 3749
= 3657 3750
imp 3751 89
all 3752
imp 3753 89
* 1 3750
+ 3755 3655
= 17 3756
imp 3757 89
all 3758
imp 3759 89
imp 3760 89
imp 3754 3761
imp 3762 89
imp 3763 89
imp 3748 3764
imp 3765 89
imp 3766 89
imp 232 3767
imp 3768 89
imp 3769 89
all 3770
imp 3771 89
imp 3772 89
all 3773
imp 3774 89
+ 2106 309
= 169 3776
imp 3777 89
all 3778
imp 3779 89
imp 3780 2308
all 3781
all 3782
* 309 112
s 3784
+ 3785 1
+ 511 252
s 3787
* 3788 5
s 3789
= 3786 3790
imp 3791 89
all 3792
imp 3793 89
* 1 3790
+ 3795 3784
= 17 3796
imp 3797 89
all 3798
imp 3799 89
imp 3800 89
imp 3794 3801
imp 3802 89
imp 3803 89
imp 3783 3804
imp 3805 89
imp 3806 89
imp 232 3807
imp 3808 89
imp 3809 89
all 3810
imp 3811 89
imp 3812 89
all 3813
imp 3814 89
imp 3543 3815
+ 2292 395
= 169 3817
imp 3818 89
all 3819
imp 3820 89
imp 3821 2408
all 3822
all 3823
* 400 112
s 3825
+ 3826 1
+ 1509 127
s 3828
* 3829 5
s 3830
= 3827 3831
imp 3832 89
all 3833
imp 3834 89
* 1 3831
+ 3836 3825
= 17 3837
imp 3838 89
all 3839
imp 3840 89
imp 3841 89
imp 3835 3842
imp 3843 89
imp 3844 89
imp 3824 3845
imp 3846 89
imp 3847 89
imp 232 3848
imp 3849 89
imp 3850 89
all 3851
imp 3852 89
imp 3853 89
all 3854
imp 3855 89
imp 2550 3856
all 3857
= 1964 2671
imp 3859 89
all 3860
imp 3861 89
+ 2676 395
= 17 3863
imp 3864 89
all 3865
imp 3866 89
imp 3867 89
imp 3862 3868
imp 3869 89
imp 3870 89
imp 3463 3871
imp 3872 89
imp 3873 89
imp 232 3874
imp 3875 89
imp 3876 89
all 3877
imp 3878 89
imp 3879 89
all 3880
imp 3881 89
imp 3502 3712
imp 3883 89
imp 3884 89
imp 232 3885
imp 3886 89
imp 3887 89
all 3888
imp 3889 89
imp 3890 89
all 3891
imp 3892 89
imp 399 2501
all 3894
all 3895
imp 3896 436
imp 3897 89
imp 3898 89
imp 232 3899
imp 3900 89
imp 3901 89
all 3902
imp 3903 89
imp 3904 89
all 3905
imp 3906 89
+ 2392 395
= 169 3908
imp 3909 89
all 3910
imp 3911 89
imp 3912 2501
all 3913
all 3914
+ 2106 127
s 3916
* 3917 5
s 3918
= 1405 3919
imp 3920 89
all 3921
imp 3922 89
* 1 3919
+ 3924 1403
= 17 3925
imp 3926 89
all 3927
imp 3928 89
imp 3929 89
imp 3923 3930
imp 3931 89
imp 3932 89
imp 3915 3933
imp 3934 89
imp 3935 89
imp 232 3936
imp 3937 89
imp 3938 89
all 3939
imp 3940 89
imp 3941 89
all 3942
imp 3943 89
imp 3907 3944
all 3945
all 3946
imp 3893 3947
v n15
* 5 3949
s 3950
+ 3951 1
= 3952 258
imp 3953 89
all 3954
imp 3955 89
+ 263 3950
= 127 3957
imp 3958 89
all 3959
imp 3960 89
imp 3961 89
imp 3956 3962
imp 3963 89
imp 251 3964
imp 399 3965
all 3966
all 3967
imp 3968 436
imp 3969 89
imp 3970 89
imp 232 3971
imp 3972 89
imp 3973 89
all 3974
imp 3975 89
imp 3976 89
all 3977
imp 3978 89
imp 1399 3965
all 3980
all 3981
imp 3982 1423
imp 3983 89
imp 3984 89
imp 232 3985
imp 3986 89
imp 3987 89
all 3988
imp 3989 89
imp 3990 89
all 3991
imp 3992 89
imp 3979 3993
all 3994
all 3995
imp 2550 3996
all 3997
spec 1440 395 1724
spec 3998 252 3999
spec 3948 112 4000
mp 3882 4001 1724
spec 3858 5 4002
spec 3816 1 4003
mp 2136 4004 1724
subst 3775 1037 127 1724 4005
mp 3654 3745 4006
mp 3627 4007 1724
= 882 882
= 3607 3682
imp 4010 89
spec 4011 1 1724
refl 882
law 4013
mp 4009 4012 4014
intro 4015
subst 3616 882 17 4008 4016
mp 3611 1724 4017
intro 4018
gen 4019
mp 3601 3606 4020
intro 4021
dne 4022
mp 886 1724 4023
intro 4024
gen 4025
mp 131 1724 4026
intro 4027
dne 4028
intro 4029
intro 4030
intro 4031
gen 4032
gen 4033
gen 4034
gen 4035
gen 4036
mp 1483 3599 4037
intro 4038
imp 752 527
all 4040
all 4041
imp 4042 772
imp 4043 89
imp 4044 89
imp 232 4045
imp 4046 89
imp 4047 89
all 4048
imp 4049 89
imp 4050 89
all 4051
imp 4052 89
+ 400 748
= 169 4054
imp 4055 89
all 4056
imp 4057 89
imp 4058 527
all 4059
all 4060
+ 395 420
s 4062
* 4063 5
s 4064
= 1405 4065
imp 4066 89
all 4067
imp 4068 89
* 1 4065
+ 4070 1403
= 17 4071
imp 4072 89
all 4073
imp 4074 89
imp 4075 89
imp 4069 4076
imp 4077 89
imp 4078 89
imp 4061 4079
imp 4080 89
imp 4081 89
imp 232 4082
imp 4083 89
imp 4084 89
all 4085
imp 4086 89
imp 4087 89
all 4088
imp 4089 89
imp 4053 4090
all 4091
imp 1436 4092
all 4093
imp 236 416
all 4095
all 4096
imp 4097 343
imp 4098 89
imp 4099 89
imp 232 4100
imp 4101 89
imp 4102 89
all 4103
imp 4104 89
imp 4105 89
all 4106
imp 4107 89
+ 309 0
= 169 4109
imp 4110 89
all 4111
imp 4112 89
imp 4113 416
all 4114
all 4115
* 127 112
s 4117
+ 4118 1
+ 252 0
s 4120
* 4121 5
s 4122
= 4119 4123
imp 4124 89
all 4125
imp 4126 89
* 1 4123
+ 4128 4117
= 17 4129
imp 4130 89
all 4131
imp 4132 89
imp 4133 89
imp 4127 4134
imp 4135 89
imp 4136 89
imp 4116 4137
imp 4138 89
imp 4139 89
imp 232 4140
imp 4141 89
imp 4142 89
all 4143
imp 4144 89
imp 4145 89
all 4146
imp 4147 89
imp 4108 4148
all 4149
ind 1436
+ 400 0
= 169 4152
imp 4153 89
all 4154
imp 4155 89
imp 4156 527
all 4157
all 4158
+ 395 0
s 4160
* 4161 5
s 4162
= 330 4163
imp 4164 89
all 4165
imp 4166 89
* 1 4163
+ 4168 112
= 17 4169
imp 4170 89
all 4171
imp 4172 89
imp 4173 89
imp 4167 4174
imp 4175 89
imp 4176 89
imp 4159 4177
imp 4178 89
imp 4179 89
imp 232 4180
imp 4181 89
imp 4182 89
all 4183
imp 4184 89
imp 4185 89
all 4186
imp 4187 89
= 1 69
= 70 17
imp 236 527
all 4191
all 4192
imp 4193 343
imp 4194 89
imp 4195 89
imp 232 4196
imp 4197 89
imp 4198 89
all 4199
imp 4200 89
imp 4201 89
all 4202
imp 4203 89
imp 4204 721
spec 723 112 1724
spec 4205 1 4206
mp 4108 4207 1724
subst 2785 1 51 4208 2855
spec 53 5 1724
subst 4190 51 1 4209 4210
refl 59
law 4212
subst 4189 59 5 4211 4213
imp 1069 527
all 4215
all 4216
= 1557 3750
imp 4218 89
all 4219
imp 4220 89
+ 3755 252
= 17 4222
imp 4223 89
all 4224
imp 4225 89
imp 4226 89
imp 4221 4227
imp 4228 89
imp 4229 89
imp 4217 4230
imp 4231 89
imp 4232 89
imp 232 4233
imp 4234 89
imp 4235 89
all 4236
imp 4237 89
imp 4238 89
all 4239
imp 4240 89
+ 17 0
+ 112 0
= 1 4243
add0 17
law 4245
refl 4242
law 4247
subst 4244 4242 17 4246 4248
subst 4241 17 4242 4249 1724
subst 4188 5 59 4214 4250
intro 4251
gen 4252
mp 4150 4151 4253
= 5 3028
imp 4255 89
imp 2212 4256
imp 4257 89
imp 4258 89
all 4259
= 169 2312
imp 4261 89
all 4262
imp 4263 89
imp 4264 1525
all 4265
all 4266
s 531
* 4268 5
s 4269
= 330 4270
imp 4271 89
all 4272
imp 4273 89
* 1 4270
+ 4275 112
= 17 4276
imp 4277 89
all 4278
imp 4279 89
imp 4280 89
imp 4274 4281
imp 4282 89
imp 4283 89
imp 4267 4284
imp 4285 89
imp 4286 89
imp 232 4287
imp 4288 89
imp 4289 89
all 4290
imp 4291 89
imp 4292 89
all 4293
imp 4294 89
* 1 395
= 5 4296
imp 4297 89
imp 2241 4298
imp 4299 89
imp 4300 89
all 4301
imp 4302 89
imp 4295 4303
imp 752 2122
all 4305
all 4306
imp 4307 772
imp 4308 89
imp 4309 89
imp 232 4310
imp 4311 89
imp 4312 89
all 4313
imp 4314 89
imp 4315 89
all 4316
imp 4317 89
* 1 309
= 5 4319
imp 4320 89
imp 3543 4321
imp 4322 89
imp 4323 89
all 4324
imp 4325 89
imp 4318 4326
all 4327
spec 808 127 1724
spec 4328 5 4329
spec 4304 1 4330
mp 4053 4331 1724
+ 511 2312
= 169 4333
imp 4334 89
all 4335
imp 4336 89
imp 4337 1525
all 4338
all 4339
* 395 127
s 4341
+ 4342 1
+ 309 531
s 4344
* 4345 5
s 4346
= 4343 4347
imp 4348 89
all 4349
imp 4350 89
* 1 4347
+ 4352 4341
= 17 4353
imp 4354 89
all 4355
imp 4356 89
imp 4357 89
imp 4351 4358
imp 4359 89
imp 4360 89
imp 4340 4361
imp 4362 89
imp 4363 89
imp 232 4364
imp 4365 89
imp 4366 89
all 4367
imp 4368 89
imp 4369 89
all 4370
imp 4371 89
+ 1509 2427
= 169 4373
imp 4374 89
all 4375
imp 4376 89
imp 4377 2122
all 4378
all 4379
s 4054
* 4381 5
s 4382
= 330 4383
imp 4384 89
all 4385
imp 4386 89
* 1 4383
+ 4388 112
= 17 4389
imp 4390 89
all 4391
imp 4392 89
imp 4393 89
imp 4387 4394
imp 4395 89
imp 4396 89
imp 4380 4397
imp 4398 89
imp 4399 89
imp 232 4400
imp 4401 89
imp 4402 89
all 4403
imp 4404 89
imp 4405 89
all 4406
imp 4407 89
* 882 252
* 3682 395
= 4410 1
* 112 3028
* 127 691
= 4413 3607
subst 1834 5 3028 1724 1862
refl 4412
law 4416
subst 4414 3028 5 4415 4417
* 1 1219
= 1 4413
= 4413 1
* 798 252
* 452 1
* 5 3607
= 4423 4424
spec 86 1 1724
spec 85 112 4426
spec 4425 252 4427
= 4410 4296
* 1 127
= 3607 4430
spec 66 112 1724
spec 4431 1 4432
refl 4409
law 4434
subst 4429 882 798 4433 4435
= 1 4410
* 3682 1
* 127 59
= 4438 4439
* 252 5
* 4441 1
* 252 59
= 4442 4443
all 4444
spec 86 112 1724
spec 4445 1 4446
spec 4440 252 4447
subst 4437 4409 4412 4448 4435
subst 4421 4409 4422 4436 4449
subst 4421 4422 4419 4428 4450
subst 4420 4412 4419 4451 4417
subst 4411 4422 4419 4428 4436
subst 4411 4419 4412 4452 4453
subst 4411 4412 148 4418 4454
imp 1069 2122
all 4456
all 4457
* 3655 511
s 4459
+ 4460 1
= 4461 3750
imp 4462 89
all 4463
imp 4464 89
+ 3755 4459
= 17 4466
imp 4467 89
all 4468
imp 4469 89
imp 4470 89
imp 4465 4471
imp 4472 89
imp 4473 89
imp 4458 4474
imp 4475 89
imp 4476 89
imp 232 4477
imp 4478 89
imp 4479 89
all 4480
imp 4481 89
imp 4482 89
all 4483
imp 4484 89
s 133
+ 127 168
+ 252 112
s 4488
= 4489 1
+ 17 127
+ 51 4491
+ 252 329
= 1 4493
= 4493 1
+ 51 17
+ 127 4496
+ 51 112
+ 252 4498
= 4499 1
+ 51 133
+ 51 4488
= 4502 304
+ 1 252
= 1501 4504
spec 15 127 1724
spec 4505 17 4506
refl 4501
law 4508
subst 4503 133 4491 4507 4509
+ 252 304
+ 51 1501
= 4511 4512
+ 395 8
+ 5 2100
= 4514 4515
all 4516
spec 34 127 1724
spec 4517 51 4518
spec 4513 17 4519
subst 4500 4501 4492 4510 4520
= 4493 1501
= 329 1
+ 17 51
+ 1 112
= 113 4525
spec 15 17 1724
spec 4526 51 4527
+ 112 51
= 1 4529
= 4529 1
s 4242
s 4243
= 4533 193
refl 4532
law 4535
subst 4534 4242 17 4246 4536
addS 17 0
law 4538
subst 4531 4532 168 4537 4539
refl 4524
law 4541
subst 4530 4524 168 4540 4542
subst 4523 4524 4496 4528 4543
refl 4487
law 4545
subst 4522 168 4496 4544 4546
subst 4495 4497 4492 4521 4547
subst 4494 4487 4492 4548 4546
+ 4491 51
+ 112 252
+ 4551 51
= 4552 1
+ 51 127
+ 17 4554
+ 112 304
+ 51 113
= 4556 4557
+ 127 8
+ 5 128
= 4559 4560
all 4561
spec 34 17 1724
spec 4562 51 4563
spec 4558 127 4564
+ 127 51
+ 17 4566
+ 252 51
+ 112 4568
= 4569 113
spec 4505 51 4506
refl 4567
law 4572
subst 4570 4566 4554 4571 4573
+ 4551 1
+ 112 1501
= 4575 4576
+ 127 5
+ 4578 1
= 4579 4559
all 4580
spec 23 17 1724
spec 4581 127 4582
spec 4577 51 4583
subst 4553 4567 4555 4574 4584
subst 4553 4555 4492 4565 4585
s 4491
= 1 4552
+ 4491 0
s 4589
+ 4551 0
s 4591
= 4592 193
add0 4491
law 4594
refl 4590
law 4596
subst 4593 4589 4491 4595 4597
addS 4491 0
law 4599
subst 4553 4590 4587 4598 4600
refl 4550
law 4602
subst 4588 4550 4587 4601 4603
= 4489 193
refl 4486
law 4606
subst 4605 133 4491 4507 4607
subst 4490 4587 4550 4604 4608
subst 4490 4550 4492 4586 4609
subst 4490 4492 4487 4549 4610
+ 511 309
= 169 4612
imp 4613 89
all 4614
imp 4615 89
imp 4616 1525
all 4617
all 4618
+ 309 252
s 4620
* 4621 5
s 4622
= 3630 4623
imp 4624 89
all 4625
imp 4626 89
* 1 4623
+ 4628 3628
= 17 4629
imp 4630 89
all 4631
imp 4632 89
imp 4633 89
imp 4627 4634
imp 4635 89
imp 4636 89
imp 4619 4637
imp 4638 89
imp 4639 89
imp 232 4640
imp 4641 89
imp 4642 89
all 4643
imp 4644 89
imp 4645 89
all 4646
imp 4647 89
+ 1509 400
= 169 4649
imp 4650 89
all 4651
imp 4652 89
imp 4653 2122
all 4654
all 4655
s 1395
* 4657 5
s 4658
= 330 4659
imp 4660 89
all 4661
imp 4662 89
* 1 4659
+ 4664 112
= 17 4665
imp 4666 89
all 4667
imp 4668 89
imp 4669 89
imp 4663 4670
imp 4671 89
imp 4672 89
imp 4656 4673
imp 4674 89
imp 4675 89
imp 232 4676
imp 4677 89
imp 4678 89
all 4679
imp 4680 89
imp 4681 89
all 4682
imp 4683 89
s 4649
= 169 4685
imp 4686 89
all 4687
imp 4688 89
imp 4689 2122
all 4690
all 4691
s 4657
* 4693 5
s 4694
= 3298 4695
imp 4696 89
all 4697
imp 4698 89
* 1 4695
+ 4700 3296
= 17 4701
imp 4702 89
all 4703
imp 4704 89
imp 4705 89
imp 4699 4706
imp 4707 89
imp 4708 89
imp 4692 4709
imp 4710 89
imp 4711 89
imp 232 4712
imp 4713 89
imp 4714 89
all 4715
imp 4716 89
imp 4717 89
all 4718
imp 4719 89
imp 4684 4720
spec 3355 133 3356
spec 4721 882 4722
= 3786 4659
imp 4724 89
all 4725
imp 4726 89
+ 4664 3784
= 17 4728
imp 4729 89
all 4730
imp 4731 89
imp 4732 89
imp 4727 4733
imp 4734 89
imp 4735 89
imp 4656 4736
imp 4737 89
imp 4738 89
imp 232 4739
imp 4740 89
imp 4741 89
all 4742
imp 4743 89
imp 4744 89
all 4745
imp 4746 89
imp 2241 4747
spec 4748 1 1724
mp 2212 4749 1724
mp 4648 4723 4750
subst 4485 4486 4487 4611 4751
subst 4408 4409 148 4455 4752
intro 4753
mp 4255 1724 1724
intro 4755
intro 4756
mp 4257 1724 4757
intro 4758
dne 4759
mp 4255 4754 4760
intro 4761
mp 2212 1724 1724
intro 4763
intro 4764
mp 4257 1724 4765
intro 4766
dne 4767
mp 2212 4762 4768
intro 4769
mp 4258 4770 1724
mp 4372 1724 4771
intro 4772
gen 4773
mp 4260 4332 4774
intro 4775
dne 4776
intro 4777
gen 4778
intro 4779
gen 4780
mp 4094 4254 4781
intro 4782
gen 4783
gen 4784
gen 4785
mp 1441 4039 4786
intro 4787
imp 4264 416
all 4789
all 4790
= 563 4270
imp 4792 89
all 4793
imp 4794 89
+ 4275 127
= 17 4796
imp 4797 89
all 4798
imp 4799 89
imp 4800 89
imp 4795 4801
imp 4802 89
imp 4803 89
imp 4791 4804
imp 4805 89
imp 4806 89
imp 232 4807
imp 4808 89
imp 4809 89
all 4810
imp 4811 89
imp 4812 89
all 4813
imp 4814 89
imp 4791 4284
imp 4816 89
imp 4817 89
imp 232 4818
imp 4819 89
imp 4820 89
all 4821
imp 4822 89
imp 4823 89
all 4824
imp 4825 89
imp 4826 104
imp 4815 4827
all 4828
all 4829
imp 1378 4830
all 4831
= 563 219
imp 4833 89
all 4834
imp 4835 89
+ 224 127
= 17 4837
imp 4838 89
all 4839
imp 4840 89
imp 4841 89
imp 4836 4842
imp 4843 89
imp 4844 89
imp 328 4845
imp 4846 89
imp 4847 89
imp 232 4848
imp 4849 89
imp 4850 89
all 4851
imp 4852 89
imp 4853 89
all 4854
imp 4855 89
imp 354 104
imp 4856 4857
all 4858
all 4859
ind 1378
imp 4108 721
spec 723 17 1724
spec 4862 1 4863
mp 354 4864 1724
subst 2785 1 51 4865 2855
spec 4862 5 4863
mp 4856 4867 1724
subst 1955 51 1 4866 4868
intro 4869
intro 4870
gen 4871
gen 4872
mp 4860 4861 4873
imp 1448 1541
imp 4875 89
imp 4876 89
imp 232 4877
imp 4878 89
imp 4879 89
all 4880
imp 4881 89
imp 4882 89
all 4883
imp 4884 89
= 17 4430
imp 4886 89
imp 4885 4887
imp 4888 89
imp 4889 89
all 4890
imp 3047 527
all 4892
all 4893
= 330 3056
imp 4895 89
all 4896
imp 4897 89
+ 3061 112
= 17 4899
imp 4900 89
all 4901
imp 4902 89
imp 4903 89
imp 4898 4904
imp 4905 89
imp 4906 89
imp 4894 4907
imp 4908 89
imp 4909 89
imp 232 4910
imp 4911 89
imp 4912 89
all 4913
imp 4914 89
imp 4915 89
all 4916
imp 4917 89
imp 3429 2328
imp 4919 89
imp 4920 89
imp 232 4921
imp 4922 89
imp 4923 89
all 4924
imp 4925 89
imp 4926 89
all 4927
imp 4928 89
imp 4929 4256
imp 4930 89
imp 4931 89
all 4932
imp 4933 89
imp 4918 4934
imp 752 1525
all 4936
all 4937
imp 4938 772
imp 4939 89
imp 4940 89
imp 232 4941
imp 4942 89
imp 4943 89
all 4944
imp 4945 89
imp 4946 89
all 4947
imp 4948 89
imp 510 2122
all 4950
all 4951
imp 4952 547
imp 4953 89
imp 4954 89
imp 232 4955
imp 4956 89
imp 4957 89
all 4958
imp 4959 89
imp 4960 89
all 4961
imp 4962 89
imp 4963 4298
imp 4964 89
imp 4965 89
all 4966
imp 4967 89
imp 4949 4968
all 4969
spec 808 112 1724
spec 4970 17 4971
spec 4935 5 4972
mp 4815 4973 1724
= 17 3028
imp 4975 89
imp 4929 4976
imp 4977 89
imp 4978 89
all 4979
= 563 3056
imp 4981 89
all 4982
imp 4983 89
+ 3061 127
= 17 4985
imp 4986 89
all 4987
imp 4988 89
imp 4989 89
imp 4984 4990
imp 4991 89
imp 4992 89
imp 4894 4993
imp 4994 89
imp 4995 89
imp 232 4996
imp 4997 89
imp 4998 89
all 4999
imp 5000 89
imp 5001 89
all 5002
imp 5003 89
imp 3090 1525
all 5005
all 5006
= 330 3099
imp 5008 89
all 5009
imp 5010 89
+ 3104 112
= 17 5012
imp 5013 89
all 5014
imp 5015 89
imp 5016 89
imp 5011 5017
imp 5018 89
imp 5019 89
imp 5007 5020
imp 5021 89
imp 5022 89
imp 232 5023
imp 5024 89
imp 5025 89
all 5026
imp 5027 89
imp 5028 89
all 5029
imp 5030 89
imp 3463 2685
imp 5032 89
imp 5033 89
imp 232 5034
imp 5035 89
imp 5036 89
all 5037
imp 5038 89
imp 5039 89
all 5040
imp 5041 89
imp 5042 4298
imp 5043 89
imp 5044 89
all 5045
imp 5046 89
imp 5031 5047
spec 4328 112 4329
spec 5048 5 5049
mp 5004 5050 1724
= 112 17
= 127 1
* 17 395
= 5054 1
mp 4975 1724 1724
intro 5056
intro 5057
mp 4977 1724 5058
intro 5059
dne 5060
subst 1852 17 3028 5061 1854
= 5054 4296
= 563 2314
imp 5064 89
all 5065
imp 5066 89
+ 2319 127
= 17 5068
imp 5069 89
all 5070
imp 5071 89
imp 5072 89
imp 5067 5073
imp 5074 89
imp 5075 89
imp 3429 5076
imp 5077 89
imp 5078 89
imp 232 5079
imp 5080 89
imp 5081 89
all 5082
imp 5083 89
imp 5084 89
all 5085
imp 5086 89
= 1557 2671
imp 5088 89
all 5089
imp 5090 89
+ 2676 252
= 17 5092
imp 5093 89
all 5094
imp 5095 89
imp 5096 89
imp 5091 5097
imp 5098 89
imp 5099 89
imp 3463 5100
imp 5101 89
imp 5102 89
imp 232 5103
imp 5104 89
imp 5105 89
all 5106
imp 5107 89
imp 5108 89
all 5109
imp 5110 89
imp 5042 1955
imp 5111 5112
imp 3893 104
imp 3529 5114
all 5115
spec 5116 5 1724
spec 5113 1 5117
= 112 253
imp 5119 89
imp 5087 5120
mp 5087 1724 1724
intro 5122
intro 5123
mp 5121 1724 5124
intro 5125
dne 5126
mp 5087 5118 5127
mp 4929 1724 1724
intro 5129
intro 5130
mp 4977 1724 5131
intro 5132
dne 5133
mp 4929 5128 5134
refl 253
law 5136
subst 5063 5 1 5135 5137
subst 5055 3028 17 5062 5138
mp 5119 1724 1724
intro 5140
intro 5141
mp 5121 1724 5142
intro 5143
dne 5144
subst 5053 253 17 5139 5145
mp 5052 1724 5146
intro 5147
gen 5148
mp 4980 5051 5149
intro 5150
dne 5151
mp 37 1724 5152
intro 5153
gen 5154
mp 4891 4974 5155
intro 5156
dne 5157
intro 5158
intro 5159
gen 5160
gen 5161
intro 5162
gen 5163
mp 4832 4874 5164
gen 5165
mp 1380 4788 5166
intro 5167
imp 783 89
all 5169
imp 5170 89
imp 1348 5171
all 5172
imp 720 89
all 5174
imp 5175 89
ind 1348
spec 5174 51 1724
spec 287 1 1724
mp 287 5178 5179
intro 5180
mp 5176 5177 5181
imp 4826 89
all 5183
imp 5184 89
* 1 17
spec 5183 5186 1724
* 112 395
s 5188
+ 5189 1
= 5190 4270
imp 5191 89
all 5192
imp 5193 89
+ 4275 5188
= 17 5195
imp 5196 89
all 5197
imp 5198 89
imp 5199 89
imp 5194 5200
imp 5201 89
imp 5202 89
imp 4791 5203
imp 5204 89
imp 5205 89
imp 232 5206
imp 5207 89
imp 5208 89
all 5209
imp 5210 89
imp 5211 89
all 5212
imp 5213 89
imp 797 5214
* 112 309
s 5216
+ 5217 1
= 5218 758
imp 5219 89
all 5220
imp 5221 89
+ 763 5216
= 17 5223
imp 5224 89
all 5225
imp 5226 89
imp 5227 89
imp 5222 5228
imp 5229 89
imp 5230 89
imp 4042 5231
imp 5232 89
imp 5233 89
imp 232 5234
imp 5235 89
imp 5236 89
all 5237
imp 5238 89
imp 5239 89
all 5240
imp 5241 89
imp 1394 5242
all 5243
spec 1248 17 1724
spec 5244 5 5245
spec 5215 1 5246
mp 831 5247 1724
mp 1245 5187 5248
intro 5249
mp 5185 1724 5250
intro 5251
gen 5252
mp 1347 1724 5253
intro 5254
dne 5255
intro 5256
gen 5257
mp 5173 5182 5258
gen 5259
mp 1350 5168 5260
intro 5261
+ 148 1
= 5263 17
imp 5264 89
all 5265
imp 5266 89
= 113 148
imp 5268 89
all 5269
imp 5270 89
= 128 146
imp 5272 89
all 5273
imp 5274 89
= 147 5
imp 5276 89
all 5277
imp 5278 89
imp 5279 1117
imp 5275 5280
= 1501 17
imp 5282 89
all 5283
imp 5284 89
imp 108 2772
imp 5285 5286
all 5287
spec 125 17 1724
spec 5288 70 5289
spec 5281 5 5290
= 128 3682
imp 5292 89
all 5293
imp 5294 89
imp 308 5295
spec 903 17 1724
spec 5296 1 5297
mp 191 1724 1800
intro 5299
mp 1726 1732 5300
mp 308 5298 5301
mp 5271 5291 5302
= 148 1
imp 5304 5279
spec 110 70 1724
spec 5305 5 5306
mp 1338 5307 1724
mp 5267 5303 5308
intro 5309
* 17 0
mul0 17
law 5312
= 148 882
refl 70
law 5315
subst 5314 1 0 1724 5316
subst 5304 5311 0 5313 5317
= 1 148
subst 5319 70 5 1724 5316
subst 1955 70 0 5318 5320
mp 393 1724 5321
intro 5322
mp 192 5310 5323
mp 117 1724 5324
intro 5325
gen 5326
mp 1340 1724 5327
intro 5328
dne 5329
intro 5330
intro 5331
gen 5332
gen 5333
mp 1345 5262 5334
intro 5335
imp 296 89
spec 198 1 1724
mp 192 5338 1724
imp 1642 89
all 5340
imp 5341 89
= 330 691
imp 5343 89
all 5344
imp 5345 89
imp 5346 89
imp 451 5347
imp 5348 89
imp 5349 89
imp 2079 5350
imp 5351 89
imp 5352 89
all 5353
imp 5354 89
imp 387 5355
imp 1500 5356
imp 5357 89
imp 394 5358
imp 5359 89
imp 5360 89
imp 2065 5361
imp 5362 89
imp 5363 89
all 5364
imp 5365 89
subst 1834 5 193 1724 1862
= 1265 691
imp 5368 89
all 5369
imp 5370 89
imp 5371 89
imp 1263 5372
imp 5373 89
imp 5374 89
imp 2079 5375
imp 5376 89
imp 5377 89
all 5378
imp 5379 89
imp 1259 5380
imp 1500 5381
imp 5382 89
imp 1255 5383
imp 5384 89
imp 5385 89
imp 2065 5386
imp 5387 89
imp 5388 89
all 5389
imp 5390 89
spec 1291 17 1724
imp 391 89
imp 1117 89
= 7 127
imp 5395 89
all 5396
imp 5397 89
imp 5394 5398
spec 486 17 1724
spec 5399 51 5400
mp 5393 5401 1724
mp 383 5392 5402
spec 5391 1 5403
subst 5366 193 5 5367 5404
mp 5342 1724 5405
intro 5406
gen 5407
mp 196 5339 5408
intro 5409
dne 5410
mp 1335 1724 5411
intro 5412
spec 1333 0 1724
imp 391 297
imp 4108 863
imp 5416 89
imp 5417 89
all 5418
imp 5419 89
imp 308 5420
imp 383 5421
imp 5422 89
imp 299 5423
imp 5424 89
imp 5425 89
imp 5415 5426
imp 5427 89
spec 1328 5 1724
subst 5428 0 1 3585 5429
mp 376 5414 5430
intro 5431
mp 1335 1724 5432
intro 5433
mp 192 5413 5434
intro 5435
dne 5436
mp 1335 1724 5437
intro 5438
imp 391 5428
spec 1331 5 1724
spec 5440 1 5441
mp 296 5442 1724
mp 376 5414 5443
intro 5444
mp 1335 1724 5445
intro 5446
mp 5337 5439 5447
intro 5448
dne 5449
gen 5450
gen 5451
mp 1337 5336 5452
intro 5453
mp 298 1724 2039
spec 181 51 1724
imp 121 1253
imp 383 5457
imp 108 1253
imp 303 5459
all 5460
spec 125 216 1724
spec 5461 5 5462
spec 5458 51 5463
mp 303 5464 1724
mp 296 5465 1724
mp 1653 5456 5466
intro 5467
dne 5468
intro 5469
intro 5470
mp 370 2040 5471
intro 5472
mp 373 5455 5473
intro 5474
intro 5475
gen 5476
gen 5477
mp 1332 5454 5478
intro 5479
mp 1297 1724 2039
mp 1298 1724 2039
mp 1302 1746 1724
spec 92 0 1724
mp 1738 5483 5484
mp 1302 1734 5485
intro 5486
dne 5487
intro 5488
intro 5489
mp 1322 5482 5490
intro 5491
mp 1325 5481 5492
intro 5493
gen 5494
mp 1329 5480 5495
intro 5496
s 6
= 5498 0
imp 5499 191
= 304 256
imp 5501 89
all 5502
imp 5503 89
= 8 1264
imp 5505 89
all 5506
imp 5507 89
s 1264
+ 5509 1
= 5510 452
imp 5511 89
all 5512
imp 5513 89
imp 5514 89
imp 5508 5515
imp 5516 89
imp 5517 89
imp 447 5518
imp 5519 89
imp 5520 89
all 5521
imp 5522 89
imp 5504 5523
imp 383 5524
imp 5525 89
imp 5500 5526
imp 5527 89
imp 5528 89
imp 392 5529
imp 5530 89
imp 5531 89
all 5532
imp 5533 89
imp 1289 5534
all 5535
= 51 0
imp 5537 191
= 304 51
imp 5539 89
all 5540
imp 5541 89
= 217 355
imp 5543 89
all 5544
imp 5545 89
imp 5546 89
imp 1296 5547
imp 5548 89
imp 5549 89
imp 831 5550
imp 5551 89
imp 5552 89
all 5553
imp 5554 89
imp 5542 5555
imp 303 5556
imp 5557 89
imp 5538 5558
imp 5559 89
imp 5560 89
imp 1597 5561
imp 5562 89
imp 5563 89
all 5564
imp 5565 89
ind 1289
imp 5537 297
= 217 1307
imp 5569 89
all 5570
imp 5571 89
imp 5572 89
imp 1296 5573
imp 5574 89
imp 5575 89
imp 720 5576
imp 5577 89
imp 5578 89
all 5579
imp 5580 89
imp 5542 5581
imp 1253 5582
imp 5583 89
imp 5568 5584
imp 5585 89
imp 5586 89
imp 1297 5587
imp 5588 89
spec 5564 0 1724
spec 378 1 1724
spec 377 51 5591
mp 1253 5592 1724
mp 5589 5590 5593
intro 5594
mp 5566 5567 5595
= 256 0
imp 5597 191
= 304 1264
imp 5599 89
all 5600
imp 5601 89
= 8 756
imp 5603 89
all 5604
imp 5605 89
s 756
+ 5607 1
= 5608 253
imp 5609 89
all 5610
imp 5611 89
imp 5612 89
imp 5606 5613
imp 5614 89
imp 5615 89
imp 1394 5616
imp 5617 89
imp 5618 89
all 5619
imp 5620 89
imp 5602 5621
imp 495 5622
imp 5623 89
imp 5598 5624
imp 5625 89
imp 5626 89
imp 1628 5627
imp 5628 89
imp 5629 89
all 5630
imp 5631 89
= 304 329
imp 5633 89
all 5634
imp 5635 89
= 168 0
imp 5637 191
= 8 420
imp 5639 89
all 5640
imp 5641 89
+ 756 1
= 5643 253
imp 5644 89
all 5645
imp 5646 89
imp 5647 89
imp 5642 5648
imp 5649 89
imp 5650 89
imp 1394 5651
imp 5652 89
imp 5653 89
all 5654
imp 5655 89
imp 5636 5656
imp 495 5657
imp 5658 89
imp 5638 5659
imp 5660 89
imp 5661 89
imp 1628 5662
imp 5663 89
imp 5664 5656
imp 5636 5665
imp 495 5666
imp 5363 5355
imp 387 5668
imp 1500 5669
all 5670
spec 478 17 1724
spec 5671 6 5672
spec 5667 1 5673
mp 383 5674 1724
spec 483 5 1724
mp 1259 5675 5676
mp 1286 5677 1724
= 1264 0
imp 5679 191
= 304 756
imp 5681 89
all 5682
imp 5683 89
= 8 4268
imp 5685 89
all 5686
imp 5687 89
s 4268
+ 5689 1
= 5690 691
imp 5691 89
all 5692
imp 5693 89
imp 5694 89
imp 5688 5695
imp 5696 89
imp 5697 89
imp 2079 5698
imp 5699 89
imp 5700 89
all 5701
imp 5702 89
imp 5684 5703
imp 1500 5704
imp 5705 89
imp 5680 5706
imp 5707 89
imp 5708 89
imp 2065 5709
imp 5710 89
imp 5711 89
all 5712
imp 5713 89
imp 503 1254
imp 5597 1254
imp 4264 527
all 5717
all 5718
imp 5719 4284
imp 5720 89
imp 5721 89
imp 232 5722
imp 5723 89
imp 5724 89
all 5725
imp 5726 89
imp 5727 89
all 5728
imp 5729 89
imp 5730 5616
imp 5731 89
imp 5732 89
all 5733
imp 5734 89
imp 5602 5735
imp 495 5736
imp 5737 89
imp 5716 5738
imp 5739 89
imp 5740 89
imp 5715 5741
imp 5742 89
spec 5712 6 1724
imp 1505 5637
imp 191 5637
imp 3050 4907
imp 5747 89
imp 5748 89
imp 232 5749
imp 5750 89
imp 5751 89
all 5752
imp 5753 89
imp 5754 89
all 5755
imp 5756 89
imp 5757 2838
imp 5758 89
imp 5759 89
all 5760
imp 5761 89
imp 308 5762
imp 1500 5763
imp 5764 89
imp 5746 5765
imp 5766 89
imp 5767 89
imp 5745 5768
imp 5769 89
+ 452 1
= 5771 1264
imp 5772 89
all 5773
imp 5774 89
* 17 252
+ 5776 1
= 5777 5
imp 5778 89
all 5779
imp 5780 89
= 8 5776
imp 5782 89
all 5783
imp 5784 89
= 452 1
imp 5785 5786
imp 5781 5787
spec 214 798 1724
spec 5788 256 5789
= 5608 5
imp 5791 89
all 5792
imp 5793 89
imp 5794 89
imp 5795 5606
spec 490 256 1724
spec 5796 798 5797
mp 5515 5798 1724
mp 5775 5790 5799
mp 1269 5800 1724
imp 752 416
all 5802
all 5803
= 5190 758
imp 5805 89
all 5806
imp 5807 89
+ 763 5188
= 17 5809
imp 5810 89
all 5811
imp 5812 89
imp 5813 89
imp 5808 5814
imp 5815 89
imp 5816 89
imp 5804 5817
imp 5818 89
imp 5819 89
imp 232 5820
imp 5821 89
imp 5822 89
all 5823
imp 5824 89
imp 5825 89
all 5826
imp 5827 89
imp 5730 5770
imp 1500 5829
imp 2104 393
= 169 310
imp 5832 89
all 5833
imp 5834 89
imp 5835 89
imp 204 5836
imp 5837 89
imp 5838 89
imp 4963 5839
imp 5840 89
imp 5841 89
all 5842
imp 5843 89
imp 308 5844
imp 2099 5845
imp 5846 89
imp 855 5847
imp 5848 89
imp 5849 89
imp 5831 5850
imp 5851 89
imp 2079 5852
imp 2099 5853
all 5854
spec 880 112 1724
spec 5855 6 5856
spec 5830 798 5857
mp 495 5858 1724
= 5218 4270
imp 5860 89
all 5861
imp 5862 89
+ 4275 5216
= 17 5864
imp 5865 89
all 5866
imp 5867 89
imp 5868 89
imp 5863 5869
imp 5870 89
imp 5871 89
imp 5719 5872
imp 5873 89
imp 5874 89
imp 232 5875
imp 5876 89
imp 5877 89
all 5878
imp 5879 89
imp 5880 89
all 5881
imp 5882 89
imp 558 5883
= 3053 758
imp 5885 89
all 5886
imp 5887 89
+ 763 3051
= 17 5889
imp 5890 89
all 5891
imp 5892 89
imp 5893 89
imp 5888 5894
imp 5895 89
imp 5896 89
imp 4938 5897
imp 5898 89
imp 5899 89
imp 232 5900
imp 5901 89
imp 5902 89
all 5903
imp 5904 89
imp 5905 89
all 5906
imp 5907 89
imp 2079 5908
all 5909
spec 1248 112 1724
spec 5910 5 5911
spec 5884 1 5912
mp 447 5913 1724
mp 5828 5859 5914
subst 5770 798 256 5801 5915
mp 5743 5744 5916
intro 5917
mp 5714 1724 5918
intro 5919
imp 5597 393
imp 558 5616
imp 5922 89
imp 5923 89
all 5924
imp 5925 89
imp 5602 5926
imp 495 5927
imp 5928 89
imp 5921 5929
imp 5930 89
imp 5931 89
imp 504 5932
imp 5933 89
spec 5712 5 1724
imp 5679 505
imp 1552 5698
imp 5937 89
imp 5938 89
all 5939
imp 5940 89
imp 5684 5941
imp 1500 5942
imp 5943 89
imp 5936 5944
imp 5945 89
imp 5946 89
imp 1506 5947
imp 5948 89
imp 5612 5949
imp 5606 5950
imp 558 5951
imp 5684 5952
imp 1500 5953
= 304 4268
imp 5955 89
all 5956
imp 5957 89
= 756 0
imp 5959 393
= 8 3054
imp 5961 89
all 5962
imp 5963 89
s 3054
+ 5965 1
= 5966 310
imp 5967 89
all 5968
imp 5969 89
imp 5970 89
imp 5964 5971
imp 5972 89
imp 5973 89
imp 4963 5974
imp 5975 89
imp 5976 89
all 5977
imp 5978 89
imp 5958 5979
imp 2099 5980
imp 5981 89
imp 5960 5982
imp 5983 89
imp 5984 89
imp 5831 5985
imp 5986 89
imp 5694 5987
imp 5688 5988
imp 2079 5989
imp 5958 5990
imp 2099 5991
all 5992
imp 2284 393
= 563 401
imp 5995 89
all 5996
imp 5997 89
imp 5998 89
imp 562 5999
imp 6000 89
imp 6001 89
imp 3543 6002
imp 6003 89
imp 6004 89
all 6005
imp 6006 89
imp 499 6007
imp 2275 6008
imp 6009 89
imp 506 6010
imp 6011 89
imp 6012 89
imp 5994 6013
imp 6014 89
imp 2140 6015
imp 451 6016
imp 2136 6017
imp 499 6018
imp 2275 6019
all 6020
all 6021
spec 592 112 1724
spec 6022 256 6023
spec 5993 5 6024
spec 5954 1 6025
mp 495 6026 1724
spec 483 168 1724
mp 5602 6027 6028
mp 447 6029 1724
= 330 1264
imp 6031 89
all 6032
imp 6033 89
= 25 420
imp 6035 89
all 6036
imp 6037 89
imp 1586 108
imp 6038 6039
spec 125 1 1724
spec 124 168 6041
spec 6040 256 6042
mp 1263 6043 1724
spec 102 168 1724
mp 6034 6044 6045
mp 5508 6030 6046
mp 5514 6047 1724
mp 5934 5935 6048
intro 6049
mp 5714 1724 6050
intro 6051
mp 5515 5920 6052
intro 6053
dne 6054
intro 6055
mp 1269 1724 1724
intro 6057
intro 6058
mp 1271 1724 6059
intro 6060
dne 6061
mp 1269 6056 6062
intro 6063
mp 1263 1724 1724
intro 6065
intro 6066
mp 1271 1724 6067
intro 6068
dne 6069
mp 1263 6064 6070
intro 6071
mp 1272 1724 1724
intro 6073
intro 6074
mp 1274 1724 6075
intro 6076
dne 6077
mp 1272 6072 6078
intro 6079
mp 447 1724 1724
intro 6081
intro 6082
mp 1274 1724 6083
intro 6084
dne 6085
mp 447 6080 6086
intro 6087
mp 1275 6088 1724
mp 5714 1724 6089
intro 6090
gen 6091
mp 1277 5678 6092
intro 6093
dne 6094
mp 5632 1724 6095
intro 6096
gen 6097
mp 1288 1724 6098
intro 6099
dne 6100
intro 6101
gen 6102
mp 5536 5596 6103
intro 6104
gen 6105
mp 1292 5497 6106
intro 6107
* 127 395
s 6109
+ 6110 1
= 6111 4270
imp 6112 89
all 6113
imp 6114 89
+ 4275 6109
= 17 6116
imp 6117 89
all 6118
imp 6119 89
imp 6120 89
imp 6115 6121
imp 6122 89
imp 6123 89
imp 4791 6124
imp 6125 89
imp 6126 89
imp 232 6127
imp 6128 89
imp 6129 89
all 6130
imp 6131 89
imp 6132 89
all 6133
imp 6134 89
* 252 309
s 6136
+ 6137 1
= 6138 3056
imp 6139 89
all 6140
imp 6141 89
+ 3061 6136
= 17 6143
imp 6144 89
all 6145
imp 6146 89
imp 6147 89
imp 6142 6148
imp 6149 89
imp 6150 89
imp 4894 6151
imp 6152 89
imp 6153 89
imp 232 6154
imp 6155 89
imp 6156 89
all 6157
imp 6158 89
imp 6159 89
all 6160
imp 6161 89
= 7 958
imp 6163 89
all 6164
imp 6165 89
* 1 958
+ 6167 5
= 395 6168
imp 6169 89
all 6170
imp 6171 89
imp 6172 89
imp 6166 6173
imp 6174 89
imp 6175 251
imp 3047 6176
all 6177
all 6178
imp 6179 89
imp 6150 6180
imp 6181 89
imp 6182 89
all 6183
imp 6184 89
imp 6185 89
all 6186
imp 1084 251
imp 3090 6188
all 6189
all 6190
imp 6191 89
imp 5019 6192
imp 6193 89
imp 6194 89
all 6195
imp 6196 89
imp 6197 89
all 6198
imp 6199 89
* 17 127
= 511 1154
imp 6202 89
all 6203
imp 6204 89
imp 6205 89
imp 1152 6206
imp 6207 89
imp 6208 251
imp 399 6209
all 6210
all 6211
imp 6212 89
imp 435 6213
imp 6214 89
imp 6215 89
all 6216
imp 6217 89
imp 6218 89
all 6219
imp 6220 89
all 6221
all 6222
spec 1177 5 1724
spec 6223 1 6224
spec 1175 329 6225
spec 6200 6201 6226
* 395 400
s 6228
+ 6229 1
= 6230 3099
imp 6231 89
all 6232
imp 6233 89
+ 3104 6228
= 17 6235
imp 6236 89
all 6237
imp 6238 89
imp 6239 89
imp 6234 6240
imp 6241 89
imp 6242 89
imp 5007 6243
imp 6244 89
imp 6245 89
imp 232 6246
imp 6247 89
imp 6248 89
all 6249
imp 6250 89
imp 6251 89
all 6252
imp 6253 89
imp 3141 2122
all 6255
all 6256
* 309 511
s 6258
+ 6259 1
= 6260 3147
imp 6261 89
all 6262
imp 6263 89
+ 3152 6258
= 17 6265
imp 6266 89
all 6267
imp 6268 89
imp 6269 89
imp 6264 6270
imp 6271 89
imp 6272 89
imp 6257 6273
imp 6274 89
imp 6275 89
imp 232 6276
imp 6277 89
imp 6278 89
all 6279
imp 6280 89
imp 6281 89
all 6282
imp 6283 89
= 112 225
imp 6285 89
all 6286
imp 6287 89
imp 6288 89
imp 223 6289
imp 6290 89
= 252 244
imp 6292 89
all 6293
imp 6294 89
imp 6295 89
imp 242 6296
imp 6297 89
= 252 1517
imp 6299 89
all 6300
imp 6301 89
imp 6302 89
imp 1516 6303
imp 6304 89
imp 6298 6305
imp 3090 6306
all 6307
all 6308
= 112 6235
imp 6310 89
all 6311
imp 6312 89
imp 6313 89
imp 6234 6314
imp 6315 89
imp 6316 89
imp 6309 6317
imp 6318 89
imp 6319 89
imp 6291 6320
imp 6321 89
imp 6322 89
all 6323
imp 6324 89
spec 6282 5 1724
spec 6323 1 1724
* 51 112
s 6328
= 217 6329
imp 6330 89
all 6331
imp 6332 89
* 1 6329
+ 6334 51
= 127 6335
imp 6336 89
all 6337
imp 6338 89
imp 6339 89
imp 6333 6340
imp 6341 89
= 304 748
imp 6343 89
all 6344
imp 6345 89
= 304 2312
imp 6347 89
all 6348
imp 6349 89
* 51 127
s 6351
= 7 6352
imp 6353 89
all 6354
imp 6355 89
* 1 6352
+ 6357 5
= 252 6358
imp 6359 89
all 6360
imp 6361 89
imp 6362 89
imp 6356 6363
imp 6364 89
* 51 17
s 6366
= 7 6367
imp 6368 89
all 6369
imp 6370 89
* 1 6367
+ 6372 5
= 112 6373
imp 6374 89
all 6375
imp 6376 89
imp 6377 89
imp 6371 6378
imp 6379 89
imp 6365 6380
imp 6350 6381
spec 6178 0 1724
spec 6382 51 6383
spec 483 252 1724
mp 6346 6384 6385
mp 6342 6386 1724
mp 232 1724 6387
= 5 309
imp 6389 89
* 256 252
s 6391
= 514 6392
imp 6393 89
all 6394
imp 6395 89
* 1 6392
+ 6397 512
= 395 6398
imp 6399 89
all 6400
imp 6401 89
imp 6402 89
imp 6396 6403
imp 6404 89
+ 256 1
= 6406 2427
imp 6407 89
all 6408
imp 6409 89
= 1265 3086
imp 6411 89
all 6412
imp 6413 89
* 1264 395
s 6415
= 7 6416
imp 6417 89
all 6418
imp 6419 89
* 1 6416
+ 6421 5
= 309 6422
imp 6423 89
all 6424
imp 6425 89
imp 6426 89
imp 6420 6427
imp 6428 89
* 1264 127
s 6430
= 7 6431
imp 6432 89
all 6433
imp 6434 89
* 1 6431
+ 6436 5
= 252 6437
imp 6438 89
all 6439
imp 6440 89
imp 6441 89
imp 6435 6442
imp 6443 89
imp 6429 6444
imp 6414 6445
* 1 400
imp 1161 6175
imp 3141 6448
all 6449
spec 6450 6 1724
spec 6446 6447 6451
= 1265 6
imp 6453 89
all 6454
imp 6455 89
imp 2618 6456
spec 175 6 1724
spec 6457 309 6458
mp 1445 6459 1724
mp 6410 6452 6460
= 330 511
imp 6462 89
all 6463
imp 6464 89
* 329 395
s 6466
= 7 6467
imp 6468 89
all 6469
imp 6470 89
* 1 6467
+ 6472 5
= 309 6473
imp 6474 89
all 6475
imp 6476 89
imp 6477 89
imp 6471 6478
imp 6479 89
= 1512 6416
imp 6481 89
all 6482
imp 6483 89
+ 6421 1510
= 309 6485
imp 6486 89
all 6487
imp 6488 89
imp 6489 89
imp 6484 6490
imp 6491 89
imp 6480 6492
imp 6465 6493
* 256 309
s 6495
= 2109 6496
imp 6497 89
all 6498
imp 6499 89
* 1 6496
+ 6501 2107
= 400 6502
imp 6503 89
all 6504
imp 6505 89
imp 6506 89
imp 6500 6507
imp 6508 89
imp 1161 6509
imp 2666 6510
all 6511
spec 6512 5 1724
spec 6494 1 6513
mp 1445 6514 1724
all 6450
imp 3190 1194
all 6517
all 6518
= 330 3086
imp 6520 89
all 6521
imp 6522 89
imp 683 6480
imp 6523 6524
imp 6519 6525
s 2292
= 169 6527
imp 6528 89
all 6529
imp 6530 89
* 168 511
s 6532
= 7 6533
imp 6534 89
all 6535
imp 6536 89
* 1 6533
+ 6538 5
= 1509 6539
imp 6540 89
all 6541
imp 6542 89
imp 6543 89
imp 6537 6544
imp 6545 89
imp 6546 1161
imp 6531 6547
all 6548
all 6549
imp 6175 1161
imp 3141 6551
imp 6550 6552
all 6553
* 168 1509
s 6555
= 7 6556
imp 6557 89
all 6558
imp 6559 89
* 1 6556
+ 6561 5
= 2106 6562
imp 6563 89
all 6564
imp 6565 89
imp 6566 89
imp 6560 6567
imp 6568 89
imp 6569 1193
imp 1069 6570
all 6571
all 6572
imp 1084 1193
imp 1201 6574
imp 6573 6575
all 6576
all 6577
* 168 2106
s 6579
= 7 6580
imp 6581 89
all 6582
imp 6583 89
* 1 6580
+ 6585 5
= 2292 6586
imp 6587 89
all 6588
imp 6589 89
imp 6590 89
imp 6584 6591
imp 6592 89
= 1509 1077
imp 6594 89
all 6595
imp 6596 89
imp 6597 89
imp 1075 6598
imp 6599 89
imp 6593 6600
imp 1069 6601
all 6602
all 6603
= 400 1125
imp 6605 89
all 6606
imp 6607 89
imp 6608 89
imp 1123 6609
imp 6610 89
imp 6611 6546
imp 1201 6612
imp 6604 6613
all 6614
all 6615
all 6616
* 168 2292
s 6618
= 7 6619
imp 6620 89
all 6621
imp 6622 89
* 1 6619
+ 6624 5
= 2392 6625
imp 6626 89
all 6627
imp 6628 89
imp 6629 89
imp 6623 6630
imp 6631 89
imp 6632 1084
imp 1069 6633
all 6634
all 6635
imp 1208 6569
imp 1201 6637
imp 6636 6638
all 6639
all 6640
all 6641
all 6642
= 2485 1186
imp 6644 89
all 6645
imp 6646 89
imp 6647 89
imp 1184 6648
imp 6649 89
imp 6650 1084
imp 1069 6651
all 6652
all 6653
= 2292 1077
imp 6655 89
all 6656
imp 6657 89
imp 6658 89
imp 1075 6659
imp 6660 89
imp 1208 6661
imp 1201 6662
imp 6654 6663
all 6664
all 6665
all 6666
all 6667
all 6668
spec 1217 252 1724
spec 6669 127 6670
spec 6643 112 6671
spec 6617 17 6672
spec 6578 2312 6673
spec 6554 5 6674
spec 6526 1 6675
mp 6516 6676 1724
mp 3047 6677 1724
mp 251 6678 1724
mp 6175 6515 6679
mp 6405 6461 6680
intro 6681
= 25 400
imp 6683 89
all 6684
imp 6685 89
imp 1955 89
imp 6687 2618
imp 121 6688
spec 210 5 1724
spec 6689 309 6690
= 330 6
imp 6692 89
all 6693
imp 6694 89
imp 6695 121
spec 896 5 1724
spec 6696 309 6697
mp 3047 6698 1724
mp 6686 6691 6699
mp 6390 6700 1724
mp 1445 6682 6701
mp 526 1724 6702
intro 6703
* 17 1509
s 6705
+ 6706 1
* 5498 127
s 6708
= 6707 6709
imp 6710 89
all 6711
imp 6712 89
* 1 6709
+ 6714 6705
= 252 6715
imp 6716 89
all 6717
imp 6718 89
imp 6719 89
imp 6713 6720
imp 6721 89
subst 1834 5 309 1724 1862
* 3194 127
s 6724
= 1512 6725
imp 6726 89
all 6727
imp 6728 89
* 1 6725
+ 6730 1510
= 252 6731
imp 6732 89
all 6733
imp 6734 89
imp 6735 89
imp 6729 6736
imp 6737 89
* 2427 112
s 6739
= 7 6740
imp 6741 89
all 6742
imp 6743 89
* 1 6740
+ 6745 5
= 127 6746
imp 6747 89
all 6748
imp 6749 89
imp 6750 89
imp 6744 6751
imp 6752 89
= 2344 6740
imp 6754 89
all 6755
imp 6756 89
+ 6745 309
= 127 6758
imp 6759 89
all 6760
imp 6761 89
imp 6762 89
imp 6757 6763
imp 6764 89
* 3086 127
s 6766
= 2428 6767
imp 6768 89
all 6769
imp 6770 89
* 1 6767
+ 6772 400
= 252 6773
imp 6774 89
all 6775
imp 6776 89
imp 6777 89
imp 6771 6778
imp 6779 89
= 7 6767
imp 6781 89
all 6782
imp 6783 89
+ 6772 5
= 252 6785
imp 6786 89
all 6787
imp 6788 89
imp 6789 89
imp 6784 6790
imp 6791 89
= 309 1
imp 6792 6793
imp 6780 6794
* 3137 252
s 6796
= 169 6797
imp 6798 89
all 6799
imp 6800 89
* 1 6797
+ 6802 17
= 395 6803
imp 6804 89
all 6805
imp 6806 89
imp 6807 89
imp 6801 6808
imp 6809 89
= 7 6797
imp 6811 89
all 6812
imp 6813 89
+ 6802 5
= 395 6815
imp 6816 89
all 6817
imp 6818 89
imp 6819 89
imp 6814 6820
imp 6821 89
imp 6822 104
imp 6810 6823
all 6824
= 169 6467
imp 6826 89
all 6827
imp 6828 89
+ 6472 17
= 309 6830
imp 6831 89
all 6832
imp 6833 89
imp 6834 89
imp 6829 6835
imp 6836 89
imp 6480 104
imp 6837 6838
all 6839
all 6840
= 400 664
imp 6842 89
all 6843
imp 6844 89
imp 6845 89
imp 662 6846
imp 6847 89
= 400 676
imp 6849 89
all 6850
imp 6851 89
imp 6852 89
imp 675 6853
imp 6854 89
imp 6855 104
imp 6848 6856
all 6857
all 6858
all 6859
spec 689 112 1724
spec 6860 17 6861
spec 6841 309 6862
spec 6825 395 6863
spec 6795 1 6864
* 2427 252
s 6866
= 2344 6867
imp 6868 89
all 6869
imp 6870 89
* 1 6867
+ 6872 309
= 395 6873
imp 6874 89
all 6875
imp 6876 89
imp 6877 89
imp 6871 6878
imp 6879 89
= 2428 2427
imp 6881 89
all 6882
imp 6883 89
+ 3086 1
= 6885 3086
imp 6886 89
all 6887
imp 6888 89
* 3086 395
s 6890
= 7 6891
imp 6892 89
all 6893
imp 6894 89
* 1 6891
+ 6896 5
= 309 6897
imp 6898 89
all 6899
imp 6900 89
imp 6901 89
imp 6895 6902
imp 6903 89
imp 6904 6792
imp 6889 6905
spec 6450 309 1724
spec 6906 395 6907
spec 92 2312 1724
mp 6884 6908 6909
mp 6880 6910 1724
mp 6765 6865 6911
= 169 1002
imp 6913 89
all 6914
imp 6915 89
* 1 1002
+ 6917 17
= 252 6918
imp 6919 89
all 6920
imp 6921 89
imp 6922 89
imp 6916 6923
imp 6924 89
subst 6925 5 309 1724 1724
mp 6753 6912 6926
subst 6738 395 1 6927 1724
subst 6722 309 5 6723 6928
mp 526 1724 6929
intro 6930
mp 6390 6704 6931
intro 6932
dne 6933
intro 6934
intro 6935
gen 6936
gen 6937
mp 4894 1724 6938
mp 6150 6939 1724
intro 6940
mp 6153 6388 6941
intro 6942
mp 6156 6327 6943
intro 6944
mp 6325 6326 6945
intro 6946
intro 6947
mp 6179 1724 1724
intro 6949
intro 6950
mp 6181 1724 6951
intro 6952
dne 6953
mp 6179 6948 6954
intro 6955
mp 6150 1724 1724
intro 6957
intro 6958
mp 6181 1724 6959
intro 6960
dne 6961
mp 6150 6956 6962
intro 6963
mp 6182 6964 1724
mp 6284 1724 6965
intro 6966
gen 6967
mp 6184 1724 6968
intro 6969
dne 6970
mp 6254 1724 6971
intro 6972
gen 6973
mp 6187 6227 6974
intro 6975
dne 6976
intro 6977
mp 435 1724 1724
intro 6979
intro 6980
mp 821 1724 6981
intro 6982
dne 6983
mp 435 6978 6984
intro 6985
mp 820 1724 1724
intro 6987
intro 6988
mp 821 1724 6989
intro 6990
dne 6991
mp 820 6986 6992
intro 6993
mp 822 1724 1724
intro 6995
intro 6996
mp 824 1724 6997
intro 6998
dne 6999
mp 822 6994 7000
intro 7001
mp 232 1724 1724
intro 7003
intro 7004
mp 824 1724 7005
intro 7006
dne 7007
mp 232 7002 7008
intro 7009
mp 825 7010 1724
mp 6162 1724 7011
intro 7012
gen 7013
mp 827 1724 7014
intro 7015
dne 7016
mp 6135 1724 7017
intro 7018
gen 7019
mp 830 1724 7020
intro 7021
dne 7022
intro 7023
gen 7024
gen 7025
gen 7026
mp 1249 6108 7027
intro 7028
* 329 309
s 7030
= 7 7031
imp 7032 89
all 7033
imp 7034 89
* 1 7031
+ 7036 5
= 400 7037
imp 7038 89
all 7039
imp 7040 89
imp 7041 89
imp 7035 7042
imp 7043 89
imp 7044 89
all 7045
imp 1193 89
all 7047
imp 7048 89
= 1509 244
imp 7050 89
all 7051
imp 7052 89
imp 7053 89
imp 242 7054
imp 7055 89
imp 7056 89
all 7057
imp 7058 89
all 7059
spec 746 395 1724
spec 7060 252 7061
spec 7049 5 7062
= 169 7031
imp 7064 89
all 7065
imp 7066 89
+ 7036 17
= 400 7068
imp 7069 89
all 7070
imp 7071 89
imp 7072 89
imp 7067 7073
imp 7074 89
* 420 400
s 7076
= 7 7077
imp 7078 89
all 7079
imp 7080 89
* 1 7077
+ 7082 5
= 511 7083
imp 7084 89
all 7085
imp 7086 89
imp 7087 89
imp 7081 7088
imp 7089 89
= 169 961
imp 7091 89
all 7092
imp 7093 89
* 1 961
+ 7095 17
= 395 7096
imp 7097 89
all 7098
imp 7099 89
imp 7100 89
imp 7094 7101
imp 7102 89
= 7 961
imp 7104 89
all 7105
imp 7106 89
+ 7095 5
= 395 7108
imp 7109 89
all 7110
imp 7111 89
imp 7112 89
imp 7107 7113
imp 7114 89
* 420 395
s 7116
= 169 7117
imp 7118 89
all 7119
imp 7120 89
* 1 7117
+ 7122 17
= 309 7123
imp 7124 89
all 7125
imp 7126 89
imp 7127 89
imp 7121 7128
imp 7129 89
= 7 7117
imp 7131 89
all 7132
imp 7133 89
+ 7122 5
= 309 7135
imp 7136 89
all 7137
imp 7138 89
imp 7139 89
imp 7134 7140
imp 7141 89
imp 7142 104
imp 7130 7143
* 531 309
s 7145
= 169 7146
imp 7147 89
all 7148
imp 7149 89
* 1 7146
+ 7151 17
= 400 7152
imp 7153 89
all 7154
imp 7155 89
imp 7156 89
imp 7150 7157
imp 7158 89
= 7 7146
imp 7160 89
all 7161
imp 7162 89
+ 7151 5
= 400 7164
imp 7165 89
all 7166
imp 7167 89
imp 7168 89
imp 7163 7169
imp 7170 89
imp 7171 104
imp 7159 7172
all 7173
* 329 400
s 7175
= 169 7176
imp 7177 89
all 7178
imp 7179 89
* 1 7176
+ 7181 17
= 511 7182
imp 7183 89
all 7184
imp 7185 89
imp 7186 89
imp 7180 7187
imp 7188 89
= 7 7176
imp 7190 89
all 7191
imp 7192 89
+ 7181 5
= 511 7194
imp 7195 89
all 7196
imp 7197 89
imp 7198 89
imp 7193 7199
imp 7200 89
imp 7201 104
imp 7189 7202
all 7203
all 7204
= 1509 664
imp 7206 89
all 7207
imp 7208 89
imp 7209 89
imp 662 7210
imp 7211 89
= 1509 676
imp 7213 89
all 7214
imp 7215 89
imp 7216 89
imp 675 7217
imp 7218 89
imp 7219 104
imp 7212 7220
all 7221
all 7222
all 7223
spec 689 252 1724
spec 7224 127 7225
spec 7205 17 7226
spec 7174 1 7227
spec 7144 5 7228
= 563 252
imp 7230 89
all 7231
imp 7232 89
imp 7090 7142
imp 7233 7234
imp 399 6547
all 7236
spec 7237 17 1724
spec 7235 1 7238
mp 2266 7239 1724
mp 7044 7240 1724
mp 7115 7229 7241
mp 7103 7242 1724
subst 7090 1 5 7243 1724
mp 7075 1724 7244
intro 7245
gen 7246
mp 7046 7063 7247
intro 7248
dne 7249
intro 7250
intro 7251
intro 7252
gen 7253
gen 7254
gen 7255
gen 7256
gen 7257
gen 7258
gen 7259
mp 1218 7029 7260
intro 7261
imp 562 908
imp 308 7263
all 7264
+ 252 17
+ 7266 1
= 7267 5
imp 7268 89
all 7269
imp 7270 89
imp 7271 89
imp 7265 7272
imp 7273 89
imp 7274 89
imp 308 7275
imp 7276 89
imp 7277 89
all 7278
+ 395 112
+ 7280 1
= 7281 5
imp 7282 89
all 7283
imp 7284 89
imp 7285 89
imp 911 7286
imp 7287 89
imp 7288 89
imp 308 7289
imp 7290 89
imp 7291 89
all 7292
imp 7293 89
spec 921 113 1724
spec 7294 5 7295
imp 1193 251
imp 510 7297
all 7298
all 7299
imp 7300 89
imp 1362 7301
imp 7302 89
imp 7303 89
all 7304
imp 7305 89
imp 7306 89
all 7307
imp 7308 89
imp 1161 1132
imp 399 7310
all 7311
all 7312
imp 7313 89
all 7314
imp 1556 908
imp 308 7316
all 7317
= 2100 5
imp 7319 89
all 7320
imp 7321 89
imp 1193 1132
imp 510 7323
all 7324
all 7325
imp 7326 89
all 7327
imp 7328 89
imp 7322 7329
imp 7318 7330
imp 308 7331
= 2280 5
imp 7333 89
all 7334
imp 7335 89
imp 6546 1132
imp 1069 7337
all 7338
all 7339
imp 7340 89
all 7341
imp 7342 89
imp 7336 7343
imp 911 7344
imp 308 7345
all 7346
= 2384 5
imp 7348 89
all 7349
imp 7350 89
= 2106 1077
imp 7352 89
all 7353
imp 7354 89
imp 7355 89
imp 1075 7356
imp 7357 89
imp 7358 1132
imp 1069 7359
all 7360
all 7361
imp 7362 89
all 7363
imp 7364 89
imp 7351 7365
imp 911 7366
imp 308 7367
all 7368
all 7369
spec 1145 127 1724
spec 7370 112 7371
spec 7347 17 7372
spec 7332 1 7373
mp 308 7374 1724
mp 7265 7375 1724
= 1501 7266
imp 7377 89
all 7378
imp 7379 89
= 2100 7280
imp 7381 89
all 7382
imp 7383 89
imp 7285 7322
imp 7384 7385
= 2280 17
imp 7387 89
all 7388
imp 7389 89
imp 108 7336
imp 7390 7391
all 7392
spec 125 127 1724
spec 7393 4578 7394
spec 7386 1 7395
= 4578 4578
spec 7378 5 1724
refl 4578
law 7399
mp 7397 7398 7400
intro 7401
mp 7380 7396 7402
mp 7271 7403 1724
mp 2772 7376 7404
= 1557 1450
imp 7406 89
all 7407
imp 7408 89
+ 1455 252
= 17 7410
imp 7411 89
all 7412
imp 7413 89
imp 7414 89
imp 7409 7415
imp 7416 89
imp 6546 251
imp 1445 7418
all 7419
all 7420
imp 7421 89
imp 7417 7422
imp 7423 89
imp 7424 89
all 7425
imp 7426 89
imp 7427 89
all 7428
imp 7429 89
* 531 112
s 7431
= 563 7432
imp 7433 89
all 7434
imp 7435 89
* 1 7432
+ 7437 127
= 5 7438
imp 7439 89
all 7440
imp 7441 89
imp 7442 89
imp 7436 7443
imp 7444 89
= 127 6168
imp 7446 89
all 7447
imp 7448 89
imp 7449 89
imp 6166 7450
imp 7451 89
= 112 6168
imp 7453 89
all 7454
imp 7455 89
imp 7456 89
imp 6166 7457
imp 7458 89
imp 7452 7459
imp 510 7460
all 7461
all 7462
imp 7463 89
imp 7445 7464
imp 7465 89
imp 7466 89
all 7467
imp 1556 993
imp 308 7469
all 7470
imp 1963 1055
imp 308 7472
all 7473
* 748 127
s 7475
= 169 7476
imp 7477 89
all 7478
imp 7479 89
* 1 7476
+ 7481 17
= 5 7482
imp 7483 89
all 7484
imp 7485 89
imp 7486 89
imp 7480 7487
imp 7488 89
= 252 1077
imp 7490 89
all 7491
imp 7492 89
imp 7493 89
imp 1075 7494
imp 7495 89
imp 7496 1091
imp 1445 7497
all 7498
all 7499
imp 7500 89
imp 7489 7501
imp 7502 89
imp 7503 89
all 7504
imp 7505 89
imp 451 7506
imp 7474 7507
imp 499 7508
imp 451 949
imp 308 7510
all 7511
= 5 7096
imp 7513 89
all 7514
imp 7515 89
imp 7516 89
imp 7094 7517
imp 7518 89
= 395 1154
imp 7520 89
all 7521
imp 7522 89
imp 7523 89
imp 1152 7524
imp 7525 89
= 112 1154
imp 7527 89
all 7528
imp 7529 89
imp 7530 89
imp 1152 7531
imp 7532 89
imp 7526 7533
imp 1069 7534
all 7535
all 7536
imp 7537 89
imp 7519 7538
imp 7539 89
imp 7540 89
all 7541
imp 7542 89
imp 562 7543
imp 7512 7544
imp 945 7545
all 7546
spec 1107 1 1724
spec 1106 5 7548
spec 7547 112 7549
spec 7509 17 7550
mp 387 7551 1724
mp 7471 7552 1724
= 7281 17
imp 7554 89
all 7555
imp 7556 89
= 113 7280
imp 7558 89
all 7559
imp 7560 89
+ 309 127
= 128 7562
imp 7563 89
all 7564
imp 7565 89
+ 7562 1
= 7567 5
imp 7568 89
all 7569
imp 7570 89
imp 7571 1117
imp 7566 7572
spec 5288 7266 5289
spec 7573 5 7574
+ 17 252
= 7576 7266
spec 7559 252 1724
spec 4526 252 4527
mp 7577 7578 7579
intro 7580
mp 7561 7575 7581
mp 7557 7582 1724
mp 117 7553 7583
= 1964 2314
imp 7585 89
all 7586
imp 7587 89
+ 2319 395
= 17 7589
imp 7590 89
all 7591
imp 7592 89
imp 7593 89
imp 7588 7594
imp 7595 89
imp 6569 251
imp 2291 7597
all 7598
all 7599
imp 7600 89
imp 7596 7601
imp 7602 89
imp 7603 89
all 7604
imp 7605 89
imp 7606 89
all 7607
imp 7608 89
spec 7607 1 1724
imp 1193 7459
imp 510 7611
all 7612
all 7613
imp 7614 89
imp 7445 7615
imp 7616 89
spec 7425 17 1724
mp 7445 1724 1724
= 330 400
imp 7620 89
all 7621
imp 7622 89
= 252 6473
imp 7624 89
all 7625
imp 7626 89
imp 7627 89
imp 6471 7628
imp 7629 89
= 127 6473
imp 7631 89
all 7632
imp 7633 89
imp 7634 89
imp 6471 7635
imp 7636 89
imp 7630 7637
imp 7623 7638
= 252 1154
imp 7640 89
all 7641
imp 7642 89
imp 7643 89
imp 1152 7644
imp 7645 89
imp 7526 7646
imp 2291 7647
all 7648
spec 7649 5 1724
spec 7639 1 7650
mp 510 7651 1724
* 329 511
s 7653
= 7 7654
imp 7655 89
all 7656
imp 7657 89
* 1 7654
+ 7659 5
= 1509 7660
imp 7661 89
all 7662
imp 7663 89
imp 7664 89
imp 7658 7665
imp 7666 89
imp 7667 7630
imp 7623 7668
imp 6569 7526
imp 2291 7670
all 7671
spec 7672 5 1724
spec 7669 1 7673
mp 510 7674 1724
mp 1193 7675 1724
mp 7452 7652 7676
intro 7677
intro 7678
gen 7679
gen 7680
mp 7614 7619 7681
intro 7682
mp 7617 7618 7683
intro 7684
mp 7427 7610 7685
intro 7686
intro 7687
mp 7463 1724 1724
intro 7689
intro 7690
mp 7465 1724 7691
intro 7692
dne 7693
mp 7463 7688 7694
intro 7695
intro 7619
intro 7697
mp 7465 1724 7698
intro 7699
dne 7700
mp 7445 7696 7701
intro 7702
mp 7466 7703 1724
mp 7609 1724 7704
intro 7705
gen 7706
mp 7468 7584 7707
intro 7708
dne 7709
mp 7430 1724 7710
intro 7711
gen 7712
mp 7315 7405 7713
intro 7714
dne 7715
intro 7716
mp 7271 1724 1724
intro 7718
intro 7719
mp 7273 1724 7720
intro 7721
dne 7722
mp 7271 7717 7723
intro 7724
mp 7265 1724 1724
intro 7726
intro 7727
mp 7273 1724 7728
intro 7729
dne 7730
mp 7265 7725 7731
intro 7732
mp 7274 1724 1724
intro 7734
intro 7735
mp 7276 1724 7736
intro 7737
dne 7738
mp 7274 7733 7739
intro 7740
mp 308 1724 1724
intro 7742
intro 7743
mp 7276 1724 7744
intro 7745
dne 7746
mp 308 7741 7747
intro 7748
mp 7277 7749 1724
mp 7309 1724 7750
intro 7751
gen 7752
mp 7279 7296 7753
intro 7754
dne 7755
gen 7756
gen 7757
gen 7758
gen 7759
mp 1178 7262 7760
intro 7761
= 169 127
imp 7763 89
all 7764
imp 7765 89
imp 1161 7459
imp 7766 7767
all 7768
all 7769
imp 7770 89
all 7771
imp 7772 89
imp 451 7773
all 7774
= 25 17
imp 7776 89
all 7777
imp 7778 89
spec 7774 5 1724
spec 92 5 1724
mp 7779 7780 7781
intro 7782
= 169 420
imp 7784 89
all 7785
imp 7786 89
imp 7787 7767
all 7788
all 7789
imp 7790 89
all 7791
imp 7792 89
imp 1000 7793
imp 7774 7794
all 7795
= 2 17
imp 7797 89
all 7798
imp 7799 89
imp 236 1133
all 7801
all 7802
imp 7803 89
all 7804
imp 7805 89
imp 7800 7806
ind 7774
= 0 244
imp 7809 89
all 7810
imp 7811 89
imp 7812 89
imp 242 7813
imp 7814 89
imp 6175 7815
imp 236 7816
all 7817
all 7818
spec 7804 0 1724
= 169 17
imp 7821 89
all 7822
imp 7823 89
spec 181 5 1724
= 330 0
imp 7826 89
all 7827
imp 7828 89
imp 97 2618
imp 7829 7830
imp 108 1586
imp 2369 7832
all 7833
spec 125 6 1724
spec 7834 0 7835
spec 7831 5 7836
mp 236 7837 1724
spec 97 5 1724
mp 7800 7838 7839
mp 7824 7825 7840
intro 7841
dne 7842
intro 7843
intro 7844
gen 7845
gen 7846
mp 7819 7820 7847
intro 7848
intro 7849
mp 7807 7808 7850
mp 451 1724 1724
= 169 531
imp 7853 89
all 7854
imp 7855 89
imp 1193 1091
imp 7856 7857
all 7858
all 7859
imp 7860 89
all 7861
imp 7862 89
imp 6480 89
all 7864
imp 1161 89
all 7866
imp 7867 89
= 511 244
imp 7869 89
all 7870
imp 7871 89
imp 7872 89
imp 242 7873
imp 7874 89
imp 7875 89
all 7876
imp 7877 89
all 7878
spec 746 252 1724
spec 7879 127 7880
spec 7868 5 7881
imp 6546 7533
imp 752 7883
all 7884
all 7885
imp 7886 89
all 7887
imp 7888 89
* 420 252
s 7890
= 169 7891
imp 7892 89
all 7893
imp 7894 89
* 1 7891
+ 7896 17
= 5 7897
imp 7898 89
all 7899
imp 7900 89
imp 7901 89
imp 7895 7902
imp 7903 89
imp 7646 7533
imp 399 7905
all 7906
all 7907
imp 7908 89
imp 7904 7909
imp 7910 89
imp 7911 89
all 7912
= 59 395
imp 7914 89
all 7915
imp 7916 89
imp 1556 7917
imp 308 7918
all 7919
* 531 395
s 7921
= 169 7922
imp 7923 89
all 7924
imp 7925 89
* 1 7922
+ 7927 17
= 5 7928
imp 7929 89
all 7930
imp 7931 89
imp 7932 89
imp 7926 7933
imp 7934 89
= 395 1186
imp 7936 89
all 7937
imp 7938 89
imp 7939 89
imp 1184 7940
imp 7941 89
= 112 1186
imp 7943 89
all 7944
imp 7945 89
imp 7946 89
imp 1184 7947
imp 7948 89
imp 7942 7949
imp 510 7950
all 7951
all 7952
imp 7953 89
imp 7935 7954
imp 7955 89
imp 7956 89
all 7957
imp 7958 89
imp 1556 7959
imp 7920 7960
imp 1487 7961
= 59 309
imp 7963 89
all 7964
imp 7965 89
imp 451 7966
imp 308 7967
all 7968
= 5 7068
imp 7970 89
all 7971
imp 7972 89
imp 7973 89
imp 7067 7974
imp 7975 89
= 309 6539
imp 7977 89
all 7978
imp 7979 89
imp 7980 89
imp 6537 7981
imp 7982 89
= 112 6539
imp 7984 89
all 7985
imp 7986 89
imp 7987 89
imp 6537 7988
imp 7989 89
imp 7983 7990
imp 1069 7991
all 7992
all 7993
imp 7994 89
imp 7976 7995
imp 7996 89
imp 7997 89
all 7998
imp 7999 89
imp 1963 8000
imp 7969 8001
imp 2279 8002
all 8003
= 400 1077
imp 8005 89
all 8006
imp 8007 89
imp 8008 89
imp 1075 8009
imp 8010 89
imp 8011 1091
imp 1069 8012
all 8013
all 8014
imp 8015 89
imp 1065 8016
imp 8017 89
imp 8018 89
all 8019
imp 8020 89
imp 451 8021
imp 1058 8022
imp 499 8023
all 8024
all 8025
spec 1107 5 1724
spec 8026 112 8027
spec 8004 17 8028
spec 7962 1 8029
mp 945 8030 1724
imp 2343 7917
imp 308 8032
spec 8033 1 1724
mp 308 8034 1724
= 128 395
imp 8036 89
all 8037
imp 8038 89
= 25 252
imp 8040 89
all 8041
imp 8042 89
imp 2772 108
imp 8043 8044
spec 124 112 6041
spec 8045 252 8046
mp 562 8047 1724
mp 8039 8048 1724
mp 1963 8035 8049
intro 8050
intro 8051
gen 8052
mp 952 8031 8053
= 2280 127
imp 8055 89
all 8056
imp 8057 89
imp 7351 108
imp 6686 8059
spec 124 395 6041
spec 8060 112 8061
* 420 309
s 8063
= 7 8064
imp 8065 89
all 8066
imp 8067 89
* 1 8064
+ 8069 5
= 400 8070
imp 8071 89
all 8072
imp 8073 89
imp 8074 89
imp 8068 8075
imp 8076 89
imp 8077 2426
= 8 511
imp 8079 89
all 8080
imp 8081 89
imp 1193 8082
all 8083
= 8 1509
imp 8085 89
all 8086
imp 8087 89
imp 7056 8088
all 8089
all 8090
spec 1112 395 1724
spec 8091 252 8092
spec 8084 17 8093
spec 8078 1 8094
mp 6480 8095 1724
mp 2343 8062 8096
mp 8058 8097 1724
mp 562 8054 8098
imp 6569 7949
imp 4264 8100
all 8101
all 8102
imp 8103 89
all 8104
imp 8105 89
spec 8104 1 1724
= 5 252
imp 8108 89
= 330 309
imp 8110 89
all 8111
imp 8112 89
= 395 7194
imp 8114 89
all 8115
imp 8116 89
imp 8117 89
imp 7193 8118
imp 8119 89
= 127 7194
imp 8121 89
all 8122
imp 8123 89
imp 8124 89
imp 7193 8125
imp 8126 89
imp 8120 8127
imp 8113 8128
= 252 6539
imp 8130 89
all 8131
imp 8132 89
imp 8133 89
imp 6537 8134
imp 8135 89
imp 7983 8136
imp 1445 8137
all 8138
spec 8139 5 1724
spec 8129 1 8140
mp 399 8141 1724
* 329 1509
s 8143
= 7 8144
imp 8145 89
all 8146
imp 8147 89
* 1 8144
+ 8149 5
= 2106 8150
imp 8151 89
all 8152
imp 8153 89
imp 8154 89
imp 8148 8155
imp 8156 89
imp 8157 8120
imp 8113 8158
imp 6593 7983
imp 1445 8160
all 8161
spec 8162 5 1724
spec 8159 1 8163
mp 399 8164 1724
mp 6546 8165 1724
mp 7646 8142 8166
intro 8167
= 25 395
imp 8169 89
all 8170
imp 8171 89
spec 6689 252 6690
spec 6696 252 6697
mp 752 8174 1724
mp 8172 8173 8175
mp 8109 8176 1724
mp 399 8168 8177
mp 7533 1724 8178
intro 8179
* 6 400
s 8181
= 169 8182
imp 8183 89
all 8184
imp 8185 89
* 1 8182
+ 8187 17
= 127 8188
imp 8189 89
all 8190
imp 8191 89
imp 8192 89
imp 8186 8193
imp 8194 89
subst 1834 5 252 1724 1862
* 748 511
s 8197
= 7 8198
imp 8199 89
all 8200
imp 8201 89
* 1 8198
+ 8203 5
= 1509 8204
imp 8205 89
all 8206
imp 8207 89
imp 8208 89
imp 8202 8209
imp 8210 89
* 2312 400
s 8212
= 7 8213
imp 8214 89
all 8215
imp 8216 89
* 1 8213
+ 8218 5
= 127 8219
imp 8220 89
all 8221
imp 8222 89
imp 8223 89
imp 8217 8224
imp 8225 89
= 563 8198
imp 8227 89
all 8228
imp 8229 89
+ 8203 127
= 1509 8231
imp 8232 89
all 8233
imp 8234 89
imp 8235 89
imp 8230 8236
imp 8237 89
* 2312 1509
s 8239
= 1557 8240
imp 8241 89
all 8242
imp 8243 89
* 1 8240
+ 8245 252
= 2106 8246
imp 8247 89
all 8248
imp 8249 89
imp 8250 89
imp 8244 8251
imp 8252 89
= 7 8240
imp 8254 89
all 8255
imp 8256 89
+ 8245 5
= 2106 8258
imp 8259 89
all 8260
imp 8261 89
imp 8262 89
imp 8257 8263
imp 8264 89
imp 8265 5053
imp 8253 8266
* 2427 2106
s 8268
= 169 8269
imp 8270 89
all 8271
imp 8272 89
* 1 8269
+ 8274 17
= 2292 8275
imp 8276 89
all 8277
imp 8278 89
imp 8279 89
imp 8273 8280
imp 8281 89
= 7 8269
imp 8283 89
all 8284
imp 8285 89
+ 8274 5
= 2292 8287
imp 8288 89
all 8289
imp 8290 89
imp 8291 89
imp 8286 8292
imp 8293 89
imp 8294 104
imp 8282 8295
all 8296
* 329 2292
s 8298
= 169 8299
imp 8300 89
all 8301
imp 8302 89
* 1 8299
+ 8304 17
= 2392 8305
imp 8306 89
all 8307
imp 8308 89
imp 8309 89
imp 8303 8310
imp 8311 89
= 7 8299
imp 8313 89
all 8314
imp 8315 89
+ 8304 5
= 2392 8317
imp 8318 89
all 8319
imp 8320 89
imp 8321 89
imp 8316 8322
imp 8323 89
imp 8324 104
imp 8312 8325
all 8326
all 8327
= 2485 664
imp 8329 89
all 8330
imp 8331 89
imp 8332 89
imp 662 8333
imp 8334 89
= 2485 676
imp 8336 89
all 8337
imp 8338 89
imp 8339 89
imp 675 8340
imp 8341 89
imp 8342 104
imp 8335 8343
all 8344
all 8345
all 8346
spec 689 511 1724
spec 8347 400 8348
spec 8328 252 8349
spec 8297 112 8350
spec 8267 1 8351
mp 8238 8352 1724
mp 8211 8353 1724
subst 8226 112 1 8354 1724
intro 8355
* 6 1509
s 8357
= 169 8358
imp 8359 89
all 8360
imp 8361 89
* 1 8358
+ 8363 17
= 2106 8364
imp 8365 89
all 8366
imp 8367 89
imp 8368 89
imp 8362 8369
imp 8370 89
= 1 395
refl 252
law 8373
subst 8372 252 5 8196 8374
subst 8371 5 252 8375 1724
mp 8211 8356 8376
subst 8195 252 5 8196 8377
mp 7533 1724 8378
intro 8379
mp 8109 8180 8380
intro 8381
dne 8382
intro 8383
intro 8384
gen 8385
gen 8386
mp 7886 8107 8387
intro 8388
intro 8389
mp 7908 1724 1724
intro 8391
intro 8392
mp 7910 1724 8393
intro 8394
dne 8395
mp 7908 8390 8396
intro 8397
mp 7904 1724 1724
intro 8399
intro 8400
mp 7910 1724 8401
intro 8402
dne 8403
mp 7904 8398 8404
intro 8405
mp 7911 8406 1724
mp 8106 1724 8407
intro 8408
gen 8409
mp 7913 8099 8410
intro 8411
dne 8412
mp 7889 1724 8413
intro 8414
gen 8415
mp 7865 7882 8416
intro 8417
dne 8418
mp 7863 1724 8419
intro 8420
gen 8421
mp 7772 7852 8422
intro 8423
dne 8424
intro 8425
= 25 168
imp 8427 89
all 8428
imp 8429 89
imp 186 108
imp 8430 8431
spec 124 193 6041
spec 8432 17 8433
spec 102 1 1724
mp 102 8434 8435
mp 1000 8436 1724
mp 451 8426 8437
intro 8438
intro 8439
gen 8440
mp 7796 7851 8441
mp 7775 7783 8442
intro 8443
intro 8444
intro 8445
gen 8446
gen 8447
gen 8448
gen 8449
mp 1146 7762 8450
intro 8451
mp 248 1724 1724
intro 8453
intro 8454
mp 250 1724 8455
intro 8456
dne 8457
+ 5 243
= 8459 127
spec 8041 243 1724
* 5 658
+ 17 8462
= 8463 1
= 1 252
refl 127
law 8466
subst 8465 127 244 1724 8467
= 25 42
spec 15 5 1724
spec 8469 243 8470
subst 8464 244 127 8468 8471
mp 8460 8461 8472
intro 8473
mp 8043 1724 8474
intro 8475
gen 8476
mp 247 8458 8477
intro 8478
dne 8479
intro 8480
gen 8481
gen 8482
gen 8483
gen 8484
mp 1113 8452 8485
intro 8486
* 6 252
s 8488
* 8489 1
* 7891 17
s 8491
= 8490 8492
imp 8493 89
all 8494
imp 8495 89
imp 5398 8496
all 8497
imp 8498 89
all 8499
imp 204 949
imp 308 8501
all 8502
* 6 395
s 8504
* 8505 1
* 6467 17
s 8507
= 8506 8508
imp 8509 89
all 8510
imp 8511 89
imp 1000 8512
all 8513
imp 8514 89
all 8515
imp 8516 89
imp 8503 8517
imp 945 8518
spec 1017 17 1724
spec 8519 5 8520
mp 499 8521 1724
mp 1058 8522 1724
= 330 7891
imp 8524 89
all 8525
imp 8526 89
+ 7896 112
= 5 8528
imp 8529 89
all 8530
imp 8531 89
imp 8532 89
imp 8527 8533
imp 8534 89
imp 1161 7533
imp 399 8536
all 8537
all 8538
imp 8539 89
imp 8535 8540
imp 8541 89
imp 8542 89
all 8543
imp 8544 89
* 658 5
s 8546
* 657 252
+ 8548 17
* 8547 8549
+ 252 8550
= 8551 664
imp 8552 89
all 8553
imp 8554 89
imp 8555 89
imp 662 8556
imp 8557 89
* 7922 112
s 8559
* 7921 309
+ 8561 127
* 8560 8562
+ 309 8563
= 8564 1077
imp 8565 89
all 8566
imp 8567 89
imp 8568 89
imp 1075 8569
imp 8570 89
imp 1084 8571
imp 1069 8572
all 8573
all 8574
imp 8575 89
imp 8558 8576
imp 8577 89
s 643
* 237 127
+ 8580 5
* 8579 8581
+ 127 8582
spec 8543 8583 1724
= 25 657
imp 8585 89
all 8586
imp 8587 89
imp 121 6695
spec 175 5 1724
spec 8589 237 8590
= 128 657
imp 8592 89
all 8593
imp 8594 89
= 25 127
imp 8596 89
all 8597
imp 8598 89
= 113 252
imp 8600 89
all 8601
imp 8602 89
imp 2772 121
imp 8603 8604
= 128 17
imp 8606 89
all 8607
imp 8608 89
imp 108 1117
imp 8609 8610
all 8611
spec 125 5 1724
spec 8612 112 8613
spec 8605 237 8614
mp 8599 8615 1724
+ 6351 1
= 8617 657
imp 8618 89
all 8619
imp 8620 89
= 128 6351
imp 8622 89
all 8623
imp 8624 89
* 51 252
= 1501 8626
imp 8627 89
all 8628
imp 8629 89
+ 8626 1
= 8631 5
imp 8632 89
all 8633
imp 8634 89
imp 8635 2772
imp 8630 8636
= 2100 17
imp 8638 89
all 8639
imp 8640 89
imp 108 7322
imp 8641 8642
all 8643
spec 125 112 1724
spec 8644 6328 8645
spec 8637 237 8646
= 112 6328
imp 5053 2772
spec 110 112 1724
spec 8649 6328 8650
= 1 6351
spec 56 112 1724
refl 6328
law 8654
subst 8652 6328 112 8653 8655
mp 8648 8651 8656
mp 8625 8647 8657
= 128 127
imp 8659 89
all 8660
imp 8661 89
= 304 420
imp 8663 89
all 8664
imp 8665 89
= 8631 421
imp 8667 89
all 8668
imp 8669 89
imp 2772 8670
imp 8666 8671
= 304 531
imp 8673 89
all 8674
imp 8675 89
+ 6366 1
= 8677 532
imp 8678 89
all 8679
imp 8680 89
imp 108 8681
imp 8676 8682
all 8683
= 8677 148
imp 8685 89
all 8686
imp 8687 89
imp 108 8688
imp 499 8689
all 8690
all 8691
spec 157 51 1724
spec 8692 168 8693
spec 8684 112 8694
spec 8672 112 8695
spec 483 17 1724
mp 5636 8696 8697
spec 92 112 1724
mp 8662 8698 8699
mp 8621 8658 8700
mp 8595 8616 8701
mp 8588 8591 8702
mp 662 1724 8703
* 1 8581
+ 8705 127
* 8706 238
+ 8707 5
= 8583 8708
spec 8553 8706 1724
s 1032
* 8711 8549
+ 252 8712
* 1 8549
+ 8714 252
* 8715 658
+ 8716 17
= 8713 8717
* 7891 1
s 8719
* 7890 395
+ 8721 5
* 8720 8722
+ 395 8723
* 1 8722
+ 8725 395
* 8726 7891
+ 8727 5
= 8724 8728
all 8729
* 7922 1
s 8731
* 7921 17
+ 8733 5
* 8732 8734
+ 17 8735
* 1 8734
+ 8737 17
* 8738 7922
+ 8739 5
= 8736 8740
all 8741
all 8742
spec 1030 237 1724
spec 8743 127 8744
spec 8730 5 8745
spec 8718 1 8746
mp 8709 8710 8747
intro 8748
mp 8555 8704 8749
intro 8750
mp 8558 1724 8751
* 1071 1
= 8753 8563
imp 8754 89
all 8755
imp 8756 89
* 7031 1
= 8758 5
imp 8759 89
all 8760
imp 8761 89
+ 400 5
= 8763 7068
imp 8764 89
all 8765
imp 8766 89
imp 8767 89
imp 7067 8768
imp 8769 89
imp 8762 8770
imp 7075 8771
+ 8721 112
* 8492 8773
= 169 7077
imp 8775 89
all 8776
imp 8777 89
+ 7082 17
= 511 8779
imp 8780 89
all 8781
imp 8782 89
imp 8783 89
imp 8778 8784
imp 8785 89
* 7077 1
= 8787 5
imp 8788 89
all 8789
imp 8790 89
+ 511 5
= 8792 8779
imp 8793 89
all 8794
imp 8795 89
imp 8796 89
imp 8778 8797
imp 8798 89
imp 8791 8799
imp 8786 8800
all 8801
= 169 7654
imp 8803 89
all 8804
imp 8805 89
+ 7659 17
= 1509 8807
imp 8808 89
all 8809
imp 8810 89
imp 8811 89
imp 8806 8812
imp 8813 89
* 7654 1
= 8815 5
imp 8816 89
all 8817
imp 8818 89
+ 1509 5
= 8820 8807
imp 8821 89
all 8822
imp 8823 89
imp 8824 89
imp 8806 8825
imp 8826 89
imp 8819 8827
imp 8814 8828
all 8829
all 8830
= 2106 664
imp 8832 89
all 8833
imp 8834 89
imp 8835 89
imp 662 8836
imp 8837 89
+ 2106 5
= 8839 664
imp 8840 89
all 8841
imp 8842 89
imp 8843 89
imp 662 8844
imp 8845 89
imp 1036 8846
imp 8838 8847
all 8848
all 8849
all 8850
spec 1050 395 1724
spec 8851 252 8852
spec 8831 5 8853
spec 8802 1 8854
spec 8772 8774 8855
mp 1084 8856 1724
= 8753 8560
imp 8858 89
all 8859
imp 8860 89
* 748 309
s 8862
* 8863 127
s 8864
= 8758 8865
imp 8866 89
all 8867
imp 8868 89
* 8865 5
= 8758 8870
imp 8871 89
all 8872
imp 8873 89
imp 8869 8874
= 8787 17
imp 8876 89
all 8877
imp 8878 89
= 8787 69
imp 8880 89
all 8881
imp 8882 89
imp 8879 8883
all 8884
spec 893 8489 1724
spec 8885 8492 8886
spec 8875 8773 8887
= 7 395
imp 8889 89
all 8890
imp 8891 89
* 6 309
s 8893
* 8894 1
= 8895 8865
imp 8896 89
all 8897
imp 8898 89
imp 8892 8899
spec 8900 5 1724
mp 1069 8901 1724
mp 8861 8888 8902
mp 8757 8857 8903
intro 8904
intro 8905
gen 8906
gen 8907
mp 8575 8752 8908
intro 8909
mp 8578 8584 8910
intro 8911
mp 8545 1724 8912
intro 8913
gen 8914
mp 8500 8523 8915
intro 8916
dne 8917
intro 8918
intro 8919
intro 8920
gen 8921
gen 8922
gen 8923
gen 8924
mp 1108 8487 8925
intro 8926
mp 662 1724 1724
intro 8928
intro 8929
mp 670 1724 8930
intro 8931
dne 8932
mp 662 1724 8933
mp 668 1724 1724
intro 8935
intro 8936
mp 670 1724 8937
intro 8938
dne 8939
+ 395 17
= 8941 8528
imp 8942 89
all 8943
imp 8944 89
= 8719 17
imp 8946 89
all 8947
+ 309 112
+ 7927 127
= 8949 8950
imp 8951 89
all 8952
imp 8953 89
* 8 7891
+ 8955 112
= 8941 8956
spec 8952 8 1724
* 18 7922
+ 8959 127
= 4525 8960
* 5 7891
+ 8962 112
= 1 309
refl 395
law 8965
subst 8964 395 8963 1724 8966
* 17 7922
+ 8968 127
+ 8969 1
= 8970 8960
* 7922 5
= 1 8972
refl 8719
law 8974
subst 8973 8719 17 1724 8975
subst 1852 17 8719 8976 1854
+ 8969 8972
= 8978 1
* 127 252
* 1 8980
* 5 8980
+ 253 112
+ 8982 8983
+ 5 8984
+ 3028 8985
+ 8981 8986
+ 1 8987
= 1 8960
= 8960 1
+ 8982 253
+ 5 8991
+ 3028 8992
+ 8981 8993
+ 1 8994
+ 8995 112
* 252 395
* 5 8997
* 17 8997
+ 8999 5054
+ 17 9000
+ 691 9001
+ 8998 9002
+ 5 9003
+ 9004 127
= 9005 1
+ 8994 112
+ 1 9007
+ 9003 127
+ 5 9009
= 9010 8
= 9009 1
+ 8993 112
+ 8981 9013
+ 9002 127
+ 8998 9015
+ 8998 1
= 9016 9017
= 9015 1
+ 8992 112
+ 3028 9020
+ 9001 127
+ 691 9022
= 9023 3004
= 9022 1
+ 8991 112
+ 5 9026
+ 9000 127
+ 17 9028
= 9029 25
+ 9000 1
+ 5054 1
+ 8999 9032
= 9031 9033
* 395 309
* 112 9035
+ 9036 5
+ 9037 1
+ 9036 8
= 9038 9039
all 9040
spec 23 8982 1724
spec 9041 253 9042
spec 9034 112 9043
refl 9027
law 9045
subst 9030 9026 8984 9044 9046
+ 9001 1
+ 17 9031
= 9048 9049
+ 112 8
= 159 9051
all 9052
spec 23 5 1724
spec 9053 8991 9054
spec 9050 112 9055
subst 9025 9027 8985 9047 9056
refl 9021
law 9058
subst 9024 9020 8985 9057 9059
+ 9002 1
+ 691 9048
= 9061 9062
+ 3009 5
+ 9064 1
+ 3009 8
= 9065 9066
all 9067
spec 23 3028 1724
spec 9068 8992 9069
spec 9063 112 9070
subst 9019 9021 8986 9060 9071
refl 9014
law 9073
subst 9018 9013 8986 9072 9074
+ 9003 1
+ 8998 9061
= 9076 9077
* 17 9035
+ 9079 5
+ 9080 1
+ 9079 8
= 9081 9082
all 9083
spec 23 8981 1724
spec 9084 8993 9085
spec 9078 112 9086
subst 9012 9014 8987 9075 9087
refl 9008
law 9089
subst 9011 9007 8987 9088 9090
+ 9004 1
+ 5 9076
= 9092 9093
spec 23 1 1724
spec 22 8994 9095
spec 9094 112 9096
subst 9006 9008 8988 9091 9097
+ 1 127
= 8960 9099
= 8959 1
+ 8980 252
+ 51 9102
* 13 9103
+ 5 17
+ 8997 395
+ 51 9106
* 9105 9107
= 9108 1
+ 8981 3028
+ 1 9110
+ 9111 8992
+ 8998 691
+ 5 9113
+ 9114 9001
= 9115 1
+ 9110 8992
+ 1 9117
+ 9113 9001
+ 5 9119
= 9120 8
+ 9113 1
+ 8998 3004
= 9122 9123
spec 9084 3028 9085
spec 9124 8992 9125
refl 9118
law 9127
subst 9121 9117 8994 9126 9128
+ 9114 1
+ 5 9122
= 9130 9131
spec 22 9110 9095
spec 9132 8992 9133
subst 9116 9118 8995 9129 9134
* 1 9103
* 5 9103
+ 9136 9137
* 5 9107
* 17 9107
+ 9139 9140
= 9141 1
+ 9111 9137
+ 9114 9140
= 9144 9130
= 9140 1
* 5 51
* 5 9102
+ 9147 9148
* 17 51
* 17 9106
+ 9150 9151
= 9152 1
+ 5 9148
+ 17 9151
= 9155 25
+ 8997 1
* 17 9157
+ 8999 70
= 9158 9159
* 112 8
+ 148 882
= 9161 9162
all 9163
spec 74 5 1724
spec 9164 8980 9165
spec 9160 252 9166
refl 9154
law 9168
subst 9156 9148 8991 9167 9169
+ 1 9151
= 9152 9171
refl 9149
law 9173
subst 9172 9147 5 4210 9174
subst 9153 9154 8992 9170 9175
* 17 304
+ 9150 70
= 9177 9178
spec 9164 51 9165
spec 9179 9102 9180
subst 9146 9149 8992 9176 9181
refl 9143
law 9183
subst 9145 9137 8992 9182 9184
+ 1 9140
= 9141 9186
= 9139 1
* 1 9102
+ 52 9189
* 5 9106
+ 9147 9191
= 9192 1
+ 1 9189
+ 5 9191
= 9195 8
* 5 9157
+ 8998 59
= 9197 9198
spec 74 1 1724
spec 73 8980 9200
spec 9199 252 9201
refl 9194
law 9203
subst 9196 9189 9110 9202 9204
+ 1 9191
= 9192 9206
spec 53 1 1724
refl 9190
law 9209
subst 9207 52 1 9208 9210
subst 9193 9194 9111 9205 9211
* 5 304
+ 9147 59
= 9213 9214
spec 73 51 9200
spec 9215 9102 9216
subst 9188 9190 9111 9212 9217
refl 9138
law 9219
subst 9187 9136 9111 9218 9220
subst 9142 9143 9112 9185 9221
* 9105 1
+ 59 70
= 9223 9224
spec 80 1 1724
spec 79 5 9226
spec 9225 9103 9227
subst 9109 9138 9112 9222 9228
subst 9109 9112 8995 9135 9229
* 13 7891
* 9105 7922
= 9232 9223
= 7922 1
+ 9102 51
+ 9106 51
= 9236 1
+ 51 252
+ 8980 9238
+ 8997 304
+ 51 9157
= 9240 9241
+ 9035 8
+ 9035 1
+ 5 9244
= 9243 9245
all 9246
spec 34 8980 1724
spec 9247 51 9248
spec 9242 252 9249
+ 8980 4568
+ 395 51
+ 8997 9252
= 9253 9157
+ 1 395
= 2100 9255
spec 15 252 1724
spec 9256 51 9257
refl 9251
law 9259
subst 9254 4568 9238 9258 9260
+ 9106 1
+ 8997 2100
= 9262 9263
+ 9035 5
+ 9265 1
= 9266 9243
all 9267
spec 23 8980 1724
spec 9268 252 9269
spec 9264 51 9270
subst 9237 9251 9239 9261 9271
subst 9237 9239 9103 9250 9272
s 9102
= 1 9236
+ 9102 0
s 9276
+ 9106 0
s 9278
= 9279 193
add0 9102
law 9281
refl 9277
law 9283
subst 9280 9276 9102 9282 9284
addS 9102 0
law 9286
subst 9237 9277 9274 9285 9287
refl 9235
law 9289
subst 9275 9235 9274 9288 9290
= 7922 193
= 7921 1
* 4554 252
* 9238 395
= 9295 1
+ 252 8980
spec 9256 8980 9257
+ 8626 8980
* 51 395
+ 9300 8997
+ 1 8997
= 9301 9302
spec 56 252 1724
refl 9299
law 9305
subst 9303 8626 252 9304 9306
* 9238 1
+ 55 3612
= 9308 9309
+ 51 5
* 9311 1
+ 55 59
= 9312 9313
all 9314
spec 80 51 1724
spec 9315 127 9316
spec 9310 252 9317
subst 9296 9299 9297 9307 9318
subst 9296 9297 9102 9298 9319
= 7921 4296
= 531 1
= 1 4568
= 4568 1
+ 127 0
s 9325
= 4121 193
add0 127
law 9328
refl 9326
law 9330
subst 9327 9325 127 9329 9331
addS 127 0
law 9333
subst 9324 9326 420 9332 9334
refl 4566
law 9336
subst 9323 4566 420 9335 9337
subst 9322 4566 4554 4571 9338
refl 7890
law 9340
subst 9321 420 4554 9339 9341
subst 9293 9294 9102 9320 9342
refl 7891
law 9344
subst 9292 7890 9102 9343 9345
subst 9234 9274 9235 9291 9346
subst 9234 9235 9103 9273 9347
refl 9231
law 9349
subst 9233 7891 9103 9348 9350
= 8959 7927
spec 8469 1 8470
refl 8955
law 9354
subst 9352 8 13 9353 9355
subst 9101 9231 9104 9351 9356
subst 9101 9104 8995 9230 9357
refl 8956
law 9359
subst 9100 8955 8995 9358 9360
subst 8990 8996 8988 9098 9361
subst 8989 8956 8988 9362 9360
+ 8985 9111
+ 5054 127
+ 8999 9365
+ 17 9366
+ 9367 9114
= 9368 1
+ 3028 8984
+ 8981 9370
+ 1 9371
+ 5 9372
+ 691 9366
+ 8998 9374
+ 5 9375
+ 17 9376
= 9377 1
+ 5 9371
+ 1 9379
+ 17 9375
+ 5 9381
= 9382 8
= 9381 1
+ 5 9370
+ 8981 9385
+ 17 9374
+ 8998 9387
= 9388 9017
+ 17 3004
+ 691 25
= 9390 9391
+ 5 113
= 9051 9393
all 9394
spec 34 5 1724
spec 9395 3028 9396
spec 9392 8984 9397
refl 9386
law 9399
subst 9389 9385 8986 9398 9400
+ 17 9017
+ 8998 25
= 9402 9403
spec 9395 8981 9396
spec 9404 9370 9405
subst 9384 9386 8987 9401 9406
refl 9380
law 9408
subst 9383 9379 8987 9407 9409
spec 9395 1 9396
spec 32 9371 9411
subst 9378 9380 8988 9410 9412
+ 8984 9111
+ 5 9414
+ 9366 9114
+ 17 9416
= 9417 25
= 9416 1
+ 3028 8983
+ 8981 9420
+ 1 9421
+ 8982 9422
+ 691 9365
+ 8998 9424
+ 5 9425
+ 8999 9426
= 9427 1
+ 8982 9421
+ 1 9429
+ 8999 9425
+ 5 9431
= 9432 8
= 9431 1
+ 8982 9420
+ 8981 9435
+ 8999 9424
+ 8998 9437
= 9438 9017
+ 8999 3004
+ 8999 1
+ 691 9441
= 9440 9442
+ 9036 1
+ 5 9444
= 9039 9445
all 9446
spec 34 8982 1724
spec 9447 3028 9448
spec 9443 8983 9449
refl 9436
law 9451
subst 9439 9435 9370 9450 9452
+ 8999 9017
+ 8998 9441
= 9454 9455
spec 9447 8981 9448
spec 9456 9420 9457
subst 9434 9436 9371 9453 9458
refl 9430
law 9460
subst 9433 9429 9371 9459 9461
+ 8999 8
+ 5 9441
= 9463 9464
spec 9447 1 9448
spec 9465 9421 9466
subst 9428 9430 9372 9462 9467
+ 8983 9111
+ 8982 9469
+ 9365 9114
+ 8999 9471
= 9472 9441
= 9471 1
+ 3028 112
+ 8981 9475
+ 1 9476
+ 253 9477
+ 691 127
+ 8998 9479
+ 5 9480
+ 5054 9481
= 9482 1
+ 253 9476
+ 1 9484
+ 5054 9480
+ 5 9486
= 9487 8
= 9486 1
+ 253 9475
+ 8981 9490
+ 5054 9479
+ 8998 9492
= 9493 9017
+ 5054 3004
+ 691 9032
= 9495 9496
+ 5216 8
+ 5216 1
+ 5 9499
= 9498 9500
all 9501
spec 34 253 1724
spec 9502 3028 9503
spec 9497 112 9504
refl 9491
law 9506
subst 9494 9490 9420 9505 9507
+ 5054 9017
+ 8998 9032
= 9509 9510
spec 9502 8981 9503
spec 9511 9475 9512
subst 9489 9491 9421 9508 9513
refl 9485
law 9515
subst 9488 9484 9421 9514 9516
+ 5054 8
+ 5 9032
= 9518 9519
spec 9502 1 9503
spec 9520 9476 9521
subst 9483 9485 9422 9517 9522
+ 112 9111
+ 253 9524
+ 127 9114
+ 5054 9526
= 9527 9032
= 9526 1
+ 112 9110
+ 1 9530
+ 127 9113
+ 5 9532
= 9533 8
= 9532 1
+ 112 3028
+ 8981 9536
+ 127 691
+ 8998 9538
= 9539 9017
= 128 9099
spec 15 112 1724
spec 9541 3028 9542
refl 9537
law 9544
subst 9540 9536 9475 9543 9545
+ 127 9017
+ 8998 128
= 9547 9548
+ 252 8
+ 5 1501
= 9550 9551
all 9552
spec 34 112 1724
spec 9553 8981 9554
spec 9549 3028 9555
subst 9535 9537 9476 9546 9556
refl 9531
law 9558
subst 9534 9530 9476 9557 9559
spec 9553 1 9554
spec 4561 9110 9561
subst 9529 9531 9477 9560 9562
refl 9525
law 9564
subst 9528 9524 9477 9563 9565
+ 9365 1
+ 5054 128
= 9567 9568
+ 5216 5
+ 9570 1
= 9571 9498
all 9572
spec 23 253 1724
spec 9573 112 9574
spec 9569 9111 9575
subst 9474 9525 9478 9566 9576
subst 9474 9478 9422 9523 9577
refl 9470
law 9579
subst 9473 9469 9422 9578 9580
+ 9366 1
+ 8999 9567
= 9582 9583
spec 9041 8983 9042
spec 9584 9111 9585
subst 9419 9470 9423 9581 9586
subst 9419 9423 9372 9468 9587
refl 9415
law 9589
subst 9418 9414 9372 9588 9590
+ 9367 1
+ 17 9582
= 9592 9593
spec 9053 8984 9054
spec 9594 9111 9595
subst 9369 9415 9373 9591 9596
subst 9369 9373 8988 9413 9597
+ 8985 8719
+ 9367 8972
= 9600 9592
= 8972 1
* 9103 1
* 9107 5
= 9604 1
* 9102 1
+ 55 9606
* 9106 5
+ 218 9608
= 9609 1
+ 1 9606
+ 5 9608
= 9612 8
= 9608 1
* 8980 1
+ 9615 3612
* 8997 5
* 395 5
+ 9617 9618
= 9619 1
+ 8981 3612
+ 8998 9618
= 9622 9017
* 395 1
= 9624 4296
spec 66 252 1724
spec 9625 1 9626
refl 9621
law 9628
subst 9623 3612 3028 9627 9629
+ 1 9618
= 9619 9631
= 9617 1
* 127 3028
* 252 691
= 9635 1
* 4430 252
* 253 1
* 5 3612
= 9638 9639
spec 85 127 4426
spec 9640 252 9641
* 3607 252
* 4441 395
= 9644 4296
= 3612 3028
spec 66 127 1724
spec 9646 1 9647
refl 9643
law 9649
subst 9645 3607 4430 9648 9650
= 1 9644
* 9618 1
* 395 59
= 9653 9654
all 9655
spec 86 127 1724
spec 9656 1 9657
spec 4444 252 9658
subst 9652 9643 9634 9659 9650
subst 9636 9643 9637 9651 9660
subst 9636 9637 8981 9642 9661
* 127 3612
* 252 9618
= 9664 3612
refl 9663
law 9666
subst 9665 3612 3028 9627 9667
* 8997 1
* 252 9624
= 9669 9670
spec 9656 252 9657
spec 9671 1 9672
subst 9633 9663 9634 9668 9673
subst 9633 9634 8981 9662 9674
refl 9616
law 9676
subst 9632 9615 8981 9675 9677
subst 9620 9621 9110 9630 9678
* 9106 1
+ 9669 9624
= 9680 9681
* 9265 1
* 9035 1
+ 9684 59
= 9683 9685
all 9686
spec 80 8980 1724
spec 9687 252 9688
spec 9682 1 9689
subst 9614 9616 9110 9679 9690
refl 9611
law 9692
subst 9613 9606 9110 9691 9693
+ 1 9608
= 9609 9695
spec 56 1 1724
refl 9607
law 9698
subst 9696 55 1 9697 9699
subst 9610 9611 9111 9694 9700
* 9107 1
+ 55 9680
= 9702 9703
spec 9315 9102 9316
spec 9704 1 9705
subst 9605 9607 9111 9701 9706
= 8972 64
subst 9708 7891 9103 9348 8975
subst 9602 9603 9111 9707 9709
refl 9599
law 9711
subst 9601 8719 9111 9710 9712
+ 1 8972
= 8978 9714
= 8969 1
= 8969 9099
= 8968 1
= 8968 70
refl 8962
law 9720
subst 9719 7891 9103 9348 9721
subst 9718 9137 8992 9182 9722
refl 8963
law 9724
subst 9717 8962 8992 9723 9725
subst 9716 9020 8985 9057 9726
+ 8963 8719
refl 9728
law 9729
subst 9715 8963 8985 9727 9730
subst 8979 9599 9364 9713 9731
subst 8979 9364 8988 9598 9732
subst 8979 8988 8956 9363 9733
subst 8971 8719 17 8977 9734
subst 8961 8963 395 8967 9735
mp 8957 8958 9736
intro 9737
mp 8954 1724 9738
intro 9739
gen 9740
mp 8948 1724 9741
intro 9742
dne 9743
mp 8945 1724 9744
intro 9745
gen 9746
mp 667 8940 9747
intro 9748
dne 9749
mp 1041 8934 9750
intro 9751
intro 9752
intro 9753
gen 9754
gen 9755
gen 9756
gen 9757
gen 9758
mp 1051 8927 9759
intro 9760
+ 4117 17
* 422 9762
+ 112 9763
= 9764 1
* 1 355
* 17 112
* 1 9767
* 112 112
* 17 9769
* 1 9770
+ 17 9767
+ 5 9772
+ 9771 9773
+ 9768 9774
+ 9766 9775
+ 64 9776
* 5 9762
+ 9778 112
* 9779 420
+ 9780 17
= 1 9781
= 9781 1
+ 9771 9772
+ 9768 9784
+ 9766 9785
+ 64 9786
+ 9787 5
* 5 6201
* 112 127
* 5 9790
* 127 127
* 112 9792
* 5 9793
+ 112 9790
+ 9794 9795
+ 9791 9796
+ 9789 9797
+ 1307 9798
+ 9799 17
= 9800 1
+ 9786 5
+ 64 9802
+ 9798 17
+ 1307 9804
+ 1307 1
= 9805 9806
= 9804 1
+ 9785 5
+ 9766 9809
+ 9797 17
+ 9789 9811
+ 9789 1
= 9812 9813
= 9811 1
+ 9784 5
+ 9768 9816
+ 9796 17
+ 9791 9818
+ 9791 1
= 9819 9820
= 9818 1
+ 9772 5
+ 9771 9823
+ 9795 17
+ 9794 9825
+ 9794 1
= 9826 9827
= 9825 1
+ 5 9767
+ 17 9830
+ 112 25
+ 17 113
= 9832 9833
spec 4562 5 4563
spec 9834 9767 9835
+ 9767 5
+ 17 9837
+ 9790 17
+ 112 9839
= 9840 113
+ 9790 1
+ 1 9790
= 9842 9843
spec 15 9767 1724
spec 9844 5 9845
refl 9838
law 9847
subst 9841 9837 9830 9846 9848
+ 9795 1
+ 112 9842
= 9850 9851
spec 4581 9767 4582
spec 9852 5 9853
subst 9829 9838 9831 9849 9854
subst 9829 9831 9773 9836 9855
refl 9824
law 9857
subst 9828 9823 9773 9856 9858
+ 9796 1
+ 9794 9850
= 9860 9861
* 252 252
* 127 9863
* 17 9864
+ 9865 5
+ 9866 1
+ 9865 8
= 9867 9868
all 9869
spec 23 9771 1724
spec 9870 9772 9871
spec 9862 5 9872
subst 9822 9824 9774 9859 9873
refl 9817
law 9875
subst 9821 9816 9774 9874 9876
+ 9797 1
+ 9791 9860
= 9878 9879
* 17 8980
+ 9881 5
+ 9882 1
+ 9881 8
= 9883 9884
all 9885
spec 23 9768 1724
spec 9886 9784 9887
spec 9880 5 9888
subst 9815 9817 9775 9877 9889
refl 9810
law 9891
subst 9814 9809 9775 9890 9892
+ 9798 1
+ 9789 9878
= 9894 9895
* 17 1219
+ 9897 5
+ 9898 1
+ 9897 8
= 9899 9900
all 9901
spec 23 9766 1724
spec 9902 9785 9903
spec 9896 5 9904
subst 9808 9810 9776 9893 9905
refl 9803
law 9907
subst 9807 9802 9776 9906 9908
+ 9799 1
+ 1307 9894
= 9910 9911
+ 9837 1
+ 9767 8
= 9913 9914
all 9915
spec 23 64 1724
spec 9916 9786 9917
spec 9912 5 9918
subst 9801 9803 9777 9909 9919
= 9781 42
= 9780 1
+ 9768 17
+ 64 9923
* 9924 4498
+ 9791 112
+ 1307 9926
* 9927 4554
= 9928 1
+ 64 9766
+ 9930 9785
+ 1307 9789
+ 9932 1
+ 1307 9813
= 9933 9934
spec 9916 9766 9917
spec 9935 9785 9936
* 64 4498
* 9923 4498
+ 9938 9939
* 1307 4554
* 9926 4554
+ 9941 9942
= 9943 1
+ 9930 9939
+ 9932 9942
= 9946 9933
= 9942 1
+ 9768 9771
+ 9949 9772
+ 9791 9794
+ 9951 1
+ 9791 9827
= 9952 9953
spec 9886 9771 9887
spec 9954 9772 9955
* 9768 4498
* 17 4498
+ 9957 9958
* 9791 4554
* 112 4554
+ 9960 9961
= 9962 1
+ 9949 9958
+ 9951 9961
= 9965 9952
= 9961 1
+ 9150 9767
* 112 51
+ 9969 9790
= 9970 9843
spec 53 17 1724
refl 9968
law 9973
subst 9971 9150 17 9972 9974
* 112 304
+ 9969 882
= 9976 9977
* 127 8
+ 3682 3607
= 9979 9980
all 9981
spec 74 17 1724
spec 9982 51 9983
spec 9978 112 9984
subst 9967 9968 9772 9975 9985
refl 9964
law 9987
subst 9966 9958 9772 9986 9988
+ 1 9961
= 9962 9990
= 9960 1
* 9768 51
* 9768 112
+ 9993 9994
* 9791 51
* 9791 127
+ 9996 9997
= 9998 1
+ 9768 9994
+ 9791 9997
= 10001 9820
= 9997 1
* 9767 112
* 1 10004
* 9790 127
* 5 10006
= 10007 59
* 9790 1
* 112 3607
= 10009 10010
all 4440
spec 86 17 1724
spec 10012 112 10013
spec 10011 112 10014
refl 10005
law 10016
subst 10008 10004 9770 10015 10017
* 9791 1
* 5 10009
= 10019 10020
spec 85 9767 4426
spec 10021 112 10022
subst 10003 10005 9771 10018 10023
refl 10000
law 10025
subst 10002 9994 9771 10024 10026
+ 1 9997
= 9998 10028
spec 53 9768 1724
refl 9995
law 10031
subst 10029 9993 9768 10030 10032
subst 9999 10000 9949 10027 10033
* 9791 304
+ 9996 10019
= 10035 10036
* 9881 8
* 9881 5
* 9881 1
+ 10039 10040
= 10038 10041
all 10042
spec 74 9768 1724
spec 10043 51 10044
spec 10037 112 10045
subst 9992 9995 9949 10034 10046
refl 9959
law 10048
subst 9991 9957 9949 10047 10049
subst 9963 9964 9950 9989 10050
* 9926 1
+ 10019 882
= 10052 10053
* 9882 1
+ 10040 59
= 10055 10056
all 10057
spec 80 9768 1724
spec 10058 17 10059
spec 10054 4498 10060
subst 9948 9959 9950 10051 10061
subst 9948 9950 9785 9956 10062
refl 9945
law 10064
subst 9947 9939 9785 10063 10065
+ 1 9942
= 9943 10067
= 9941 1
* 64 51
* 64 112
+ 10070 10071
* 1307 51
* 1307 127
+ 10073 10074
= 10075 1
+ 64 10071
+ 1307 10074
= 10078 9806
* 1307 1
* 5 70
= 10080 10081
spec 85 5 4426
spec 10082 112 10083
refl 10077
law 10085
subst 10079 10071 9766 10084 10086
+ 1 10074
= 10075 10088
spec 53 64 1724
refl 10072
law 10091
subst 10089 10070 64 10090 10092
subst 10076 10077 9930 10087 10093
* 1307 304
+ 10073 10080
= 10095 10096
* 9767 8
* 9767 5
* 9767 1
+ 10099 10100
= 10098 10101
all 10102
spec 74 64 1724
spec 10103 51 10104
spec 10097 112 10105
subst 10069 10072 9930 10094 10106
refl 9940
law 10108
subst 10068 9938 9930 10107 10109
subst 9944 9945 9931 10066 10110
* 9927 1
+ 10080 10052
= 10112 10113
* 9837 1
+ 10100 59
= 10115 10116
all 10117
spec 80 64 1724
spec 10118 9923 10119
spec 10114 4498 10120
subst 9929 9940 9931 10111 10121
subst 9929 9931 9787 9937 10122
* 9924 329
* 9927 420
= 10125 10112
= 420 1
spec 9541 51 9542
= 1 4566
= 4566 1
= 9326 193
add0 112
law 10132
refl 4533
law 10134
subst 10131 4243 112 10133 10135
addS 112 0
law 10137
subst 10130 4533 329 10136 10138
refl 4529
law 10140
subst 10129 4529 329 10139 10141
subst 10127 4529 4498 10128 10142
refl 10124
law 10144
subst 10126 329 4498 10143 10145
* 1 420
= 9780 10147
= 9779 1
+ 64 9768
+ 10150 17
+ 1307 9791
+ 10152 1
+ 1307 9820
= 10153 10154
spec 9916 9768 9917
spec 10155 17 10156
= 9779 4525
= 9778 1
* 1 9830
* 5 25
+ 1307 59
= 10161 10162
spec 73 5 9200
spec 10163 9767 10164
= 9778 59
= 9762 1
= 9762 42
spec 4431 17 4432
refl 1020
law 10170
subst 10168 934 9767 10169 10171
subst 10167 9837 9830 9846 10172
refl 1023
law 10174
subst 10166 1020 9830 10173 10175
subst 10159 10160 10150 10165 10176
refl 1024
law 10178
subst 10158 1023 10150 10177 10179
subst 10149 10151 9924 10157 10180
refl 1025
law 10182
subst 10148 1024 9924 10181 10183
subst 9922 10124 9925 10146 10184
subst 9922 9925 9787 10123 10185
refl 1026
law 10187
subst 9921 1025 9787 10186 10188
subst 9783 9788 9777 9920 10189
subst 9782 1026 9777 10190 10188
+ 9771 9830
+ 9768 10192
+ 9766 10193
+ 64 10194
+ 17 10195
+ 17 9790
+ 9794 10197
+ 9791 10198
+ 9789 10199
+ 1307 10200
+ 112 10201
= 10202 1
+ 17 10194
+ 64 10204
+ 112 10200
+ 1307 10206
= 10207 9806
= 10206 1
+ 17 10193
+ 9766 10210
+ 112 10199
+ 9789 10212
= 10213 9813
= 10212 1
+ 17 10192
+ 9768 10216
+ 112 10198
+ 9791 10218
= 10219 9820
= 10218 1
+ 9771 9831
+ 112 10197
+ 9794 10223
= 10224 9827
refl 10222
law 10226
subst 10225 9831 9773 9836 10227
+ 112 9827
+ 9794 113
= 10229 10230
spec 4562 9771 4563
spec 10231 9830 10232
subst 10221 10222 9774 10228 10233
refl 10217
law 10235
subst 10220 10216 9774 10234 10236
+ 112 9820
+ 9791 113
= 10238 10239
spec 4562 9768 4563
spec 10240 10192 10241
subst 10215 10217 9775 10237 10242
refl 10211
law 10244
subst 10214 10210 9775 10243 10245
+ 112 9813
+ 9789 113
= 10247 10248
spec 4562 9766 4563
spec 10249 10193 10250
subst 10209 10211 9776 10246 10251
refl 10205
law 10253
subst 10208 10204 9776 10252 10254
+ 112 9806
+ 1307 113
= 10256 10257
spec 4562 64 4563
spec 10258 10194 10259
subst 10203 10205 9777 10255 10260
= 9764 113
= 9763 1
+ 1 798
+ 51 10264
* 10265 9830
+ 5 452
+ 51 10267
* 10268 10197
= 10269 1
+ 9766 9949
+ 64 10271
+ 9830 10272
+ 9789 9951
+ 1307 10274
+ 10197 10275
= 10276 1
+ 9771 9767
+ 9768 10278
+ 9766 10279
+ 64 10280
+ 5 10281
+ 9794 9790
+ 9791 10283
+ 9789 10284
+ 1307 10285
+ 17 10286
= 10287 1
+ 5 10280
+ 64 10289
+ 17 10285
+ 1307 10291
= 10292 9806
= 10291 1
+ 5 10279
+ 9766 10295
+ 17 10284
+ 9789 10297
= 10298 9813
= 10297 1
+ 5 10278
+ 9768 10301
+ 17 10283
+ 9791 10303
= 10304 9820
+ 17 9827
+ 9794 25
= 10306 10307
spec 9395 9771 9396
spec 10308 9767 10309
refl 10302
law 10311
subst 10305 10301 10192 10310 10312
+ 17 9820
+ 9791 25
= 10314 10315
spec 9395 9768 9396
spec 10316 10278 10317
subst 10300 10302 10193 10313 10318
refl 10296
law 10320
subst 10299 10295 10193 10319 10321
+ 17 9813
+ 9789 25
= 10323 10324
spec 9395 9766 9396
spec 10325 10279 10326
subst 10294 10296 10194 10322 10327
refl 10290
law 10329
subst 10293 10289 10194 10328 10330
+ 17 9806
+ 1307 25
= 10332 10333
spec 9395 64 9396
spec 10334 10280 10335
subst 10288 10290 10195 10331 10336
+ 9767 10272
+ 5 10338
+ 9790 10275
+ 17 10340
= 10341 25
= 10340 1
+ 9767 10271
+ 64 10344
+ 9790 10274
+ 1307 10346
= 10347 9806
= 10346 1
+ 9767 9949
+ 9766 10350
+ 9790 9951
+ 9789 10352
= 10353 9813
= 10352 1
+ 9767 9771
+ 9768 10356
+ 9790 9794
+ 9791 10358
= 10359 9820
spec 9844 9771 9845
refl 10357
law 10362
subst 10360 10356 10278 10361 10363
+ 9790 9820
+ 9791 9842
= 10365 10366
+ 8980 8
+ 8980 1
+ 5 10369
= 10368 10370
all 10371
spec 34 9767 1724
spec 10372 9768 10373
spec 10367 9771 10374
subst 10355 10357 10279 10364 10375
refl 10351
law 10377
subst 10354 10350 10279 10376 10378
+ 9790 9813
+ 9789 9842
= 10380 10381
spec 10372 9766 10373
spec 10382 9949 10383
subst 10349 10351 10280 10379 10384
refl 10345
law 10386
subst 10348 10344 10280 10385 10387
+ 9790 9806
+ 1307 9842
= 10389 10390
spec 10372 64 10373
spec 10391 10271 10392
subst 10343 10345 10281 10388 10393
refl 10339
law 10395
subst 10342 10338 10281 10394 10396
+ 10197 1
+ 17 9842
= 10398 10399
spec 9053 9767 9054
spec 10400 10272 10401
subst 10277 10339 10282 10397 10402
subst 10277 10282 10195 10337 10403
* 51 9830
* 10264 9830
+ 10405 10406
* 51 10197
* 10267 10197
+ 10408 10409
= 10410 1
+ 9830 10406
+ 10197 10409
= 10413 10398
= 10409 1
+ 9766 9771
+ 10150 10416
+ 9789 9794
+ 10152 10418
= 10419 1
+ 9768 10416
+ 64 10421
+ 9791 10418
+ 1307 10423
= 10424 9806
+ 9791 9813
+ 9789 9820
= 10426 10427
+ 9881 1
+ 5 10429
= 9884 10430
all 10431
spec 34 9768 1724
spec 10432 9766 10433
spec 10428 9771 10434
refl 10422
law 10436
subst 10425 10421 10271 10435 10437
spec 10155 10416 10156
subst 10420 10422 10272 10438 10439
* 798 9830
+ 10160 10441
* 5 10197
* 452 10197
+ 10443 10444
= 10445 1
+ 10150 10441
+ 10152 10444
= 10448 10153
= 10444 1
* 798 5
* 798 9767
+ 10451 10452
* 452 17
* 452 9790
+ 10454 10455
= 10456 1
+ 9766 10452
+ 9789 10455
= 10459 9813
= 10455 1
* 112 9767
* 1 10462
* 127 9790
* 5 10464
= 10465 59
= 10464 1
* 934 112
* 4117 127
= 10469 4430
refl 10468
law 10471
subst 10470 934 9767 10169 10472
= 1 10469
* 4117 1
* 127 882
= 10475 10476
spec 4445 17 4446
spec 10477 112 10478
subst 10474 10468 10462 10479 10472
subst 10467 10468 10004 10473 10480
subst 10467 10004 9770 10015 10481
refl 10463
law 10483
subst 10466 10462 9770 10482 10484
spec 4425 9767 4427
subst 10461 10463 9771 10485 10486
refl 10458
law 10488
subst 10460 10452 9771 10487 10489
+ 1 10455
= 10456 10491
= 10454 1
* 1 148
* 5 146
= 10495 59
spec 4431 5 4432
refl 10494
law 10498
subst 10496 148 355 10497 10499
spec 4425 5 4427
subst 10493 10494 9766 10500 10501
refl 10453
law 10503
subst 10492 10451 9766 10502 10504
subst 10457 10458 10416 10490 10505
* 452 25
+ 10454 4423
= 10507 10508
* 5776 8
* 5776 5
* 5776 1
+ 10511 10512
= 10510 10513
all 10514
spec 74 798 1724
spec 10515 5 10516
spec 10509 9767 10517
subst 10450 10453 10416 10506 10518
refl 10447
law 10520
subst 10449 10441 10416 10519 10521
+ 1 10444
= 10445 10523
refl 10442
law 10525
subst 10524 10160 10150 10165 10526
subst 10446 10447 10417 10522 10527
* 10267 1
+ 59 4423
= 10529 10530
spec 79 798 9226
spec 10531 9830 10532
subst 10415 10442 10417 10528 10533
subst 10415 10417 10272 10440 10534
refl 10412
law 10536
subst 10414 10406 10272 10535 10537
+ 1 10409
= 10410 10539
= 10408 1
* 51 9767
+ 218 10542
* 51 9790
+ 6366 10544
= 10545 1
+ 5 10542
+ 17 10544
= 10548 25
spec 56 9767 1724
refl 10547
law 10551
subst 10549 10542 9767 10550 10552
+ 1 10544
= 10545 10554
spec 56 5 1724
refl 10543
law 10557
subst 10555 218 5 10556 10558
subst 10546 10547 9830 10553 10559
* 51 25
+ 6366 55
= 10561 10562
* 51 8
+ 218 55
= 10564 10565
all 10566
spec 74 51 1724
spec 10567 5 10568
spec 10563 9767 10569
subst 10541 10543 9830 10560 10570
refl 10407
law 10572
subst 10540 10405 9830 10571 10573
subst 10411 10412 10273 10538 10574
* 10268 1
+ 55 10529
= 10576 10577
spec 9315 10264 9316
spec 10578 9830 10579
subst 10270 10407 10273 10575 10580
subst 10270 10273 10195 10404 10581
* 10265 1020
* 10268 9762
= 10584 10576
refl 10583
law 10586
subst 10585 1020 9830 10173 10587
* 1 9762
= 9763 10589
= 422 1
+ 10264 51
+ 10267 51
= 10593 1
+ 51 798
+ 1 10595
+ 5 304
+ 51 8
= 10597 10598
spec 34 1 1724
spec 33 51 10600
spec 10599 798 10601
+ 798 51
+ 1 10603
+ 452 51
+ 5 10605
= 10606 8
+ 1 452
= 5771 10608
spec 15 798 1724
spec 10609 51 10610
refl 10604
law 10612
subst 10607 10603 10595 10611 10613
+ 10267 1
+ 5 5771
= 10615 10616
spec 22 798 9095
spec 10617 51 10618
subst 10594 10604 10596 10614 10619
subst 10594 10596 10265 10602 10620
s 10264
= 1 10593
+ 10264 0
s 10624
+ 10267 0
s 10626
= 10627 193
add0 10264
law 10629
refl 10625
law 10631
subst 10628 10624 10264 10630 10632
addS 10264 0
law 10634
subst 10594 10625 10622 10633 10635
refl 10592
law 10637
subst 10623 10592 10622 10636 10638
= 422 193
= 421 1
* 4498 1
* 4554 5
= 10643 1
+ 55 882
+ 218 3682
= 10646 1
+ 1 882
+ 5 3682
= 10649 8
refl 10648
law 10651
subst 10650 882 798 4433 10652
+ 1 3682
= 10646 10654
refl 10645
law 10656
subst 10655 55 1 9697 10657
subst 10647 10648 10264 10653 10658
* 4554 1
+ 55 3607
= 10660 10661
spec 9315 112 9316
spec 10662 1 10663
subst 10644 10645 10264 10659 10664
= 421 64
refl 616
law 10667
subst 10666 329 4498 10143 10668
subst 10641 10642 10264 10665 10669
refl 1019
law 10671
subst 10640 616 10264 10670 10672
subst 10591 10622 10592 10639 10673
subst 10591 10592 10265 10621 10674
refl 1021
law 10676
subst 10590 1019 10265 10675 10677
subst 10263 10583 10266 10588 10678
subst 10263 10266 10195 10582 10679
refl 1022
law 10681
subst 10262 1021 10195 10680 10682
subst 9765 10196 9777 10261 10683
subst 9765 9777 1026 10191 10684
gen 10685
gen 10686
gen 10687
gen 10688
mp 1031 9761 10689
intro 10690
imp 1000 8496
all 10692
imp 10693 89
all 10694
imp 10695 89
imp 204 10696
all 10697
spec 10697 1 1724
spec 92 1 1724
mp 92 10699 10700
intro 10701
imp 628 8496
all 10703
imp 10704 89
all 10705
imp 10706 89
imp 292 10707
imp 10697 10708
all 10709
= 7 0
imp 10711 89
all 10712
imp 10713 89
imp 10714 1009
all 10715
imp 10716 89
all 10717
imp 10718 89
imp 97 10719
ind 10697
* 6 112
s 10722
* 10723 1
* 238 0
s 10725
= 10724 10726
imp 10727 89
all 10728
imp 10729 89
imp 10714 10730
all 10731
spec 10717 0 1724
spec 181 1 1724
imp 97 186
imp 236 10735
imp 108 2618
imp 1582 10737
all 10738
spec 125 193 1724
spec 10739 0 10740
spec 10736 1 10741
mp 10714 10742 1724
mp 97 10743 1731
mp 180 10734 10744
intro 10745
dne 10746
intro 10747
gen 10748
mp 10732 10733 10749
intro 10750
intro 10751
mp 10720 10721 10752
spec 8432 5 8433
mp 102 10754 8435
mp 292 10755 1724
mp 204 1724 10756
= 7 420
imp 10758 89
all 10759
imp 10760 89
* 7922 17
s 10762
= 8506 10763
imp 10764 89
all 10765
imp 10766 89
imp 10761 10767
all 10768
imp 10769 89
all 10770
imp 10771 89
* 961 5
= 10773 8720
imp 10774 89
all 10775
imp 10776 89
imp 10777 89
all 10778
= 113 112
imp 10780 89
all 10781
imp 10782 89
* 1071 5
= 10784 8732
imp 10785 89
all 10786
imp 10787 89
imp 10788 89
all 10789
imp 10790 89
imp 5398 10791
imp 8662 10792
imp 7920 10793
imp 1487 10794
imp 1963 7966
imp 308 10796
all 10797
* 1148 5
s 8758
= 10799 10800
imp 10801 89
all 10802
imp 10803 89
imp 10804 89
all 10805
imp 10806 89
imp 292 10807
imp 8043 10808
imp 10798 10809
imp 2279 10810
all 10811
= 59 400
imp 10813 89
all 10814
imp 10815 89
imp 562 10816
imp 308 10817
all 10818
* 1180 5
* 7176 1
s 10821
= 10820 10822
imp 10823 89
all 10824
imp 10825 89
imp 10826 89
all 10827
imp 10828 89
imp 292 10829
imp 956 10830
imp 10819 10831
imp 2383 10832
all 10833
all 10834
spec 977 112 1724
spec 10835 17 10836
spec 10812 17 10837
spec 10795 5 10838
mp 945 10839 1724
mp 952 10840 1724
spec 92 17 1724
mp 10783 10841 10842
mp 1201 10843 1724
= 7 531
imp 10845 89
all 10846
imp 10847 89
* 8863 17
s 10849
= 8895 10850
imp 10851 89
all 10852
imp 10853 89
imp 10848 10854
all 10855
imp 10856 89
all 10857
imp 10858 89
= 7 748
imp 10860 89
all 10861
imp 10862 89
* 8182 1
* 8213 17
s 10865
= 10864 10866
imp 10867 89
all 10868
imp 10869 89
imp 10863 10870
all 10871
imp 10872 89
all 10873
imp 10874 89
* 127 10850
+ 10876 17
* 8863 10877
s 10878
= 8895 10879
imp 10880 89
all 10881
imp 10882 89
imp 10848 10883
all 10884
* 17 8720
+ 10886 1
spec 10873 10887 1724
* 1180 1
= 10889 5
imp 10890 89
all 10891
imp 10892 89
s 8972
* 8560 10894
* 112 10894
+ 10896 5
* 7922 10897
s 10898
= 1 10879
* 8863 1
s 10901
* 127 10902
+ 10903 1
* 8863 10904
s 10905
* 8865 10902
= 10906 10907
* 8213 1
s 10909
* 5 10910
+ 10911 1
* 8213 10912
s 10913
* 8213 5
s 10915
* 10916 10910
= 10914 10917
all 10918
spec 988 7922 1724
spec 10919 112 10920
spec 10908 5 10921
refl 10899
law 10923
subst 10900 10899 10895 10922 10924
= 1 127
imp 10926 89
* 8865 10850
= 8895 10928
imp 10929 89
all 10930
imp 10931 89
* 8213 252
s 10933
= 10889 10934
imp 10935 89
all 10936
imp 10937 89
* 10934 5
= 10889 10939
imp 10940 89
all 10941
imp 10942 89
imp 10938 10943
= 8815 17
imp 10945 89
all 10946
imp 10947 89
= 8815 69
imp 10949 89
all 10950
imp 10951 89
imp 10948 10952
all 10953
* 193 395
s 10955
spec 893 10956 1724
spec 10954 8560 10957
spec 10944 10894 10958
= 10864 10934
imp 10960 89
all 10961
imp 10962 89
imp 8892 10963
spec 10964 1 1724
spec 210 1 1724
spec 209 127 10966
spec 896 1 1724
spec 895 127 10968
mp 10848 10969 1724
mp 1556 10967 10970
mp 10927 10971 1724
mp 2777 10965 10972
mp 8899 10959 10973
mp 10932 1724 10974
intro 10975
* 8213 112
s 10977
* 10934 10978
= 10864 10979
imp 10980 89
all 10981
imp 10982 89
subst 2785 1 127 1724 2855
* 748 400
s 10985
* 10986 1
= 10987 5
imp 10988 89
all 10989
imp 10990 89
* 10894 8560
= 1 10928
* 8865 1
* 1 8865
= 10994 10995
spec 66 8560 1724
spec 10996 10894 10997
refl 10895
law 10999
subst 10993 10895 10992 10998 11000
* 7146 1
= 11002 10850
imp 11003 89
all 11004
imp 11005 89
= 10987 10978
imp 11007 89
all 11008
imp 11009 89
* 10978 5
= 10987 11011
imp 11012 89
all 11013
imp 11014 89
imp 11010 11015
* 2312 511
s 11017
* 11018 1
= 11019 17
imp 11020 89
all 11021
imp 11022 89
= 11019 69
imp 11024 89
all 11025
imp 11026 89
imp 11023 11027
all 11028
spec 893 7117 1724
spec 11029 10894 11030
spec 11016 8560 11031
* 7117 17
= 11033 10894
spec 11004 17 1724
mp 11034 11035 1724
intro 11036
mp 11006 11032 11037
subst 10991 10992 10895 11001 11038
subst 10983 127 1 10984 11039
mp 10932 1724 11040
intro 11041
mp 10927 10976 11042
intro 11043
dne 11044
subst 10893 10895 10899 10925 11045
intro 11046
gen 11047
mp 10885 10888 11048
intro 11049
mp 10875 1724 11050
intro 11051
gen 11052
mp 10776 1724 11053
intro 11054
dne 11055
mp 10859 1724 11056
intro 11057
gen 11058
mp 10779 10844 11059
intro 11060
dne 11061
mp 10772 1724 11062
intro 11063
gen 11064
mp 10695 10757 11065
intro 11066
dne 11067
intro 11068
intro 11069
gen 11070
mp 10710 10753 11071
mp 10698 10702 11072
intro 11073
intro 11074
gen 11075
gen 11076
mp 1018 10691 11077
intro 11078
s 148
* 17 11080
+ 11081 5
* 112 11082
s 11083
= 11084 1
* 17 17
* 5 11086
* 1 11087
+ 5186 1307
+ 11088 11089
+ 51 11090
s 934
* 11092 11080
= 1 11093
= 11093 1
+ 51 1307
+ 51 5186
* 11096 11097
+ 51 9767
+ 51 355
* 11099 11100
= 11101 1
+ 11088 1307
+ 11097 11103
* 5 9770
+ 11105 9767
+ 11100 11106
= 11107 1
+ 5186 11103
+ 51 11109
+ 355 11106
+ 51 11111
= 11112 304
+ 11105 1
+ 355 11114
+ 355 1
+ 11105 11116
= 11115 11117
+ 6201 8
+ 6201 1
+ 5 11120
= 11119 11121
all 11122
spec 34 5186 1724
spec 11123 11088 11124
spec 11118 1307 11125
refl 11110
law 11127
subst 11113 11109 11090 11126 11128
+ 11100 1
+ 51 11116
= 11130 11131
+ 9311 1
= 11133 10598
all 11134
spec 23 51 1724
spec 11135 5186 11136
spec 11132 11103 11137
subst 11108 11110 11091 11129 11138
* 51 11097
* 1307 11097
+ 11140 11141
* 51 11100
* 9767 11100
+ 11143 11144
= 11145 1
+ 11097 11141
+ 11100 11144
= 11148 11130
= 11144 1
+ 1307 11088
+ 9767 1
+ 1 9767
= 11152 11153
spec 15 1307 1724
spec 11154 11088 11155
* 1307 5186
+ 10073 11157
* 9767 51
* 9767 355
+ 11159 11160
= 11161 1
+ 1307 11157
+ 9767 11160
= 11164 11152
= 11160 1
* 1 11086
* 5 11167
* 5 9769
* 17 11169
= 11170 1
* 64 11086
spec 10082 11086 10083
* 59 11086
* 69 9769
* 1 9769
= 11175 11176
= 70 5186
spec 66 5 1724
spec 11178 1 11179
refl 11174
law 11181
subst 11177 59 64 11180 11182
= 1 11175
* 148 1
* 112 59
= 11185 11186
all 11187
spec 86 5 1724
spec 11188 1 11189
spec 84 11086 11190
subst 11184 11174 11168 11191 11182
subst 11171 11174 11172 11183 11192
subst 11171 11172 11088 11173 11193
* 17 5186
* 5 11195
* 112 355
* 17 11197
= 11198 70
= 11197 1
* 5186 17
* 355 1
* 5 882
= 11202 11203
spec 85 17 4426
spec 11204 17 11205
* 70 17
* 148 112
= 11208 798
= 882 798
spec 66 17 1724
spec 11210 1 11211
refl 11207
law 11213
subst 11209 70 5186 11212 11214
= 1 11208
spec 10012 1 10013
spec 11187 17 11217
subst 11216 11207 11195 11218 11214
subst 11200 11207 11201 11215 11219
subst 11200 11201 11167 11206 11220
refl 11196
law 11222
subst 11199 11195 11167 11221 11223
* 17 882
= 10100 11225
spec 11188 17 11189
spec 11226 5186 11227
subst 11166 11196 11168 11224 11228
subst 11166 11168 11088 11194 11229
refl 11163
law 11231
subst 11165 11157 11088 11230 11232
+ 1 11160
= 11161 11234
spec 53 1307 1724
refl 11158
law 11237
subst 11235 10073 1307 11236 11238
subst 11162 11163 11151 11233 11239
* 9767 304
+ 11159 10100
= 11241 11242
* 9790 8
* 9790 5
+ 11245 10009
= 11244 11246
all 11247
spec 74 1307 1724
spec 11248 51 11249
spec 11243 5186 11250
subst 11150 11158 11151 11240 11251
subst 11150 11151 11103 11156 11252
refl 11147
law 11254
subst 11149 11141 11103 11253 11255
+ 1 11144
= 11145 11257
= 11143 1
* 51 51
* 51 5186
+ 11260 11261
* 51 355
+ 11260 11263
= 11264 1
+ 51 11261
+ 51 11263
= 11267 304
spec 56 5186 1724
refl 11266
law 11270
subst 11268 11261 5186 11269 11271
+ 1 11263
= 11264 11273
spec 56 51 1724
refl 11262
law 11276
subst 11274 11260 51 11275 11277
subst 11265 11266 11097 11272 11278
* 51 304
+ 11260 55
= 11280 11281
spec 10567 51 10568
spec 11282 5186 11283
subst 11259 11262 11097 11279 11284
refl 11142
law 11286
subst 11258 11140 11097 11285 11287
subst 11146 11147 11104 11256 11288
* 11099 1
+ 55 10100
= 11290 11291
spec 9315 1307 9316
spec 11292 11097 11293
subst 11102 11142 11104 11289 11294
subst 11102 11104 11091 11139 11295
* 11096 979
* 11099 11080
= 11298 11290
= 11080 1
+ 5186 51
+ 1 355
= 11116 11302
spec 15 5186 1724
spec 11303 51 11304
s 5186
+ 355 51
= 1 11307
= 11307 1
+ 5186 0
s 11310
+ 355 0
s 11312
= 11313 193
add0 5186
law 11315
refl 11311
law 11317
subst 11314 11310 5186 11316 11318
addS 5186 0
law 11320
subst 11309 11311 11306 11319 11321
refl 11301
law 11323
subst 11308 11301 11306 11322 11324
= 11080 193
refl 979
law 11327
subst 11326 70 5186 11212 11328
subst 11300 11306 11301 11325 11329
subst 11300 11301 11097 11305 11330
refl 11297
law 11332
subst 11299 979 11097 11331 11333
* 1 11080
= 11093 11335
= 11092 1
+ 1307 51
spec 11154 51 11155
s 1307
+ 9767 51
= 1 11341
= 11341 1
+ 1307 0
s 11344
+ 9767 0
s 11346
= 11347 193
add0 1307
law 11349
refl 11345
law 11351
subst 11348 11344 1307 11350 11352
addS 1307 0
law 11354
subst 11343 11345 11340 11353 11355
refl 11338
law 11357
subst 11342 11338 11340 11356 11358
= 11092 193
spec 11210 5 11211
refl 984
law 11362
subst 11360 69 1307 11361 11363
subst 11337 11340 11338 11359 11364
subst 11337 11338 11096 11339 11365
refl 985
law 11367
subst 11336 984 11096 11366 11368
subst 11095 11297 11098 11334 11369
subst 11095 11098 11091 11296 11370
subst 11094 985 11091 11371 11368
+ 11090 51
+ 355 9767
+ 11105 11374
+ 11375 51
= 11376 1
+ 51 11089
+ 11088 11378
+ 11105 304
+ 51 11114
= 11380 11381
* 17 9793
+ 11383 8
+ 11383 1
+ 5 11385
= 11384 11386
all 11387
spec 34 11088 1724
spec 11388 51 11389
spec 11382 11089 11390
+ 11089 51
+ 11088 11392
+ 11374 51
+ 11105 11394
= 11395 11114
= 11394 1
+ 5186 11096
+ 355 304
= 11399 11131
spec 11123 51 11124
spec 11400 1307 11401
+ 5186 11338
+ 355 11341
= 11404 11116
refl 11403
law 11406
subst 11405 11338 11096 11339 11407
+ 11374 1
+ 355 11152
= 11409 11410
+ 6201 5
+ 11412 1
= 11413 11119
all 11414
spec 23 5186 1724
spec 11415 1307 11416
spec 11411 51 11417
subst 11397 11403 11398 11408 11418
subst 11397 11398 11378 11402 11419
refl 11393
law 11421
subst 11396 11392 11378 11420 11422
+ 11375 1
+ 11105 11409
= 11424 11425
+ 11383 5
+ 11427 1
= 11428 11384
all 11429
spec 23 11088 1724
spec 11430 11089 11431
spec 11426 51 11432
subst 11377 11393 11379 11423 11433
subst 11377 11379 11091 11391 11434
s 11090
= 1 11376
+ 11090 0
s 11438
+ 11375 0
s 11440
= 11441 193
add0 11090
law 11443
refl 11439
law 11445
subst 11442 11438 11090 11444 11446
addS 11090 0
law 11448
subst 11377 11439 11436 11447 11449
refl 11373
law 11451
subst 11437 11373 11436 11450 11452
= 11084 193
= 11083 1
* 1 1307
+ 11456 5
+ 1 11457
* 17 11458
* 5 9767
+ 11460 17
+ 5 11461
* 112 11462
= 11463 1
* 17 11457
+ 70 11465
* 112 11461
+ 148 11467
= 11468 1
+ 5186 11465
+ 355 11467
= 11471 11116
= 11467 1
* 17 11456
+ 11474 69
* 112 11460
+ 11476 934
= 11477 1
+ 11088 69
+ 11105 934
= 11480 11114
refl 11479
law 11482
subst 11481 69 1307 11361 11483
+ 1 934
= 11477 11485
= 11476 1
* 17 1307
* 1 11488
* 5 10462
= 11490 59
= 10462 1
* 1307 17
spec 11226 17 11227
* 69 17
= 10468 798
refl 11495
law 11497
subst 11496 69 1307 11361 11498
= 1 10468
* 934 1
* 112 70
= 11501 11502
spec 10012 5 10013
spec 11503 17 11504
subst 11500 11495 11488 11505 11498
subst 11492 11495 11493 11499 11506
subst 11492 11493 11087 11494 11507
refl 11489
law 11509
subst 11491 11488 11087 11508 11510
* 5186 1307
spec 11204 1307 11205
* 70 1307
* 148 9767
= 11515 9768
refl 11514
law 11517
subst 11516 70 5186 11212 11518
= 1 11515
spec 11187 1307 11217
subst 11520 11514 11474 11521 11518
subst 11487 11514 11512 11519 11522
subst 11487 11512 11489 11513 11523
subst 11487 11489 11088 11511 11524
refl 11475
law 11526
subst 11486 11474 11088 11525 11527
subst 11478 11479 11103 11484 11528
+ 11460 1
* 112 11530
+ 11476 882
= 11531 11532
spec 9982 11456 9983
spec 11533 5 11534
subst 11473 11475 11103 11529 11535
refl 11470
law 11537
subst 11472 11465 11103 11536 11538
+ 1 11467
= 11468 11540
refl 11466
law 11542
subst 11541 70 5186 11212 11543
subst 11469 11470 11109 11539 11544
spec 9982 1 9983
spec 9163 11457 11546
subst 11464 11466 11109 11545 11547
subst 11464 11109 11090 11126 11548
= 11083 882
= 11082 1
+ 11457 1
+ 11461 5
= 11553 1
+ 11456 13
+ 11460 8
+ 5 11530
= 11556 11557
* 17 9790
+ 11559 8
+ 11559 1
+ 5 11561
= 11560 11562
all 11563
spec 34 11456 1724
spec 11564 1 11565
spec 11558 5 11566
+ 11456 8
+ 11460 18
= 11569 11530
refl 11568
law 11571
subst 11570 8 13 9353 11572
+ 11461 1
+ 11460 25
= 11574 11575
+ 11559 5
+ 11577 1
= 11578 11560
all 11579
spec 23 11456 1724
spec 11580 5 11581
spec 11576 1 11582
subst 11554 11568 11555 11573 11583
subst 11554 11555 11458 11567 11584
= 11082 13
= 11081 1
* 5 11097
* 17 11100
= 11589 1
+ 5 11456
spec 8469 11456 8470
* 5 5186
+ 9147 11593
* 17 355
+ 9150 11595
= 11596 1
+ 5 11593
+ 17 11595
= 11599 25
= 11595 1
* 64 17
spec 10082 17 10083
* 59 17
* 69 112
= 11605 798
refl 11604
law 11607
subst 11606 59 64 11180 11608
= 1 11605
spec 84 17 11190
subst 11610 11604 11593 11611 11608
subst 11601 11604 11602 11609 11612
subst 11601 11602 11456 11603 11613
refl 11598
law 11615
subst 11600 11593 11456 11614 11616
+ 1 11595
= 11596 11618
refl 11594
law 11620
subst 11619 9147 5 4210 11621
subst 11597 11598 11591 11617 11622
spec 9179 5186 9180
subst 11590 11594 11591 11623 11624
subst 11590 11591 11457 11592 11625
= 11081 70
refl 980
law 11628
subst 11627 979 11097 11331 11629
subst 11587 11588 11457 11626 11630
refl 981
law 11632
subst 11586 980 11457 11631 11633
subst 11551 11552 11458 11585 11634
refl 982
law 11636
subst 11550 981 11458 11635 11637
subst 11455 11459 11090 11549 11638
refl 983
law 11640
subst 11454 982 11090 11639 11641
subst 11085 11436 11373 11453 11642
subst 11085 11373 11091 11435 11643
subst 11085 11091 985 11372 11644
gen 11645
gen 11646
gen 11647
mp 989 11079 11648
intro 11649
* 6467 5
* 7117 1
s 11652
= 11651 11653
imp 11654 89
all 11655
imp 11656 89
imp 11657 89
all 11658
imp 11659 89
= 58 252
imp 11661 89
all 11662
spec 7919 193 1724
mp 483 11664 1864
= 113 127
imp 11666 89
all 11667
imp 11668 89
imp 1117 186
imp 7766 11670
spec 10739 17 10740
spec 11671 112 11672
+ 193 5
= 11674 17
spec 998 5 1724
+ 6 17
= 11677 1
+ 51 13
+ 168 5
= 1 11680
= 11680 1
+ 4496 5
= 11683 1
+ 51 18
= 11685 304
refl 10598
law 11687
subst 11686 8 13 9353 11688
+ 4496 1
+ 51 25
= 11690 11691
spec 11135 5 11136
spec 11692 1 11693
subst 11684 10598 11679 11689 11694
= 11680 13
= 168 1
+ 5 51
spec 8469 51 8470
= 1 4524
= 4524 1
+ 5 0
s 11702
= 4532 193
add0 5
law 11705
refl 11703
law 11707
subst 11704 11702 5 11706 11708
addS 5 0
law 11710
subst 11701 11703 6 11709 11711
refl 11698
law 11713
subst 11700 11698 6 11712 11714
subst 11697 11698 9311 11699 11715
refl 7
law 11717
subst 11696 6 9311 11716 11718
subst 11682 11133 11679 11695 11719
subst 11681 7 11679 11720 11718
+ 304 5
spec 11135 1 11136
spec 11134 5 11723
= 11677 42
= 6 1
+ 1 51
spec 15 1 1724
spec 14 51 11728
= 1 11698
= 11698 1
+ 1 0
s 11732
= 11703 193
add0 1
law 11735
refl 11733
law 11737
subst 11734 11732 1 11736 11738
addS 1 0
law 11740
subst 11731 11733 193 11739 11741
refl 11727
law 11743
subst 11730 11727 193 11742 11744
subst 11726 11727 304 11729 11745
refl 11674
law 11747
subst 11725 193 304 11746 11748
subst 11678 11722 11679 11724 11749
subst 11678 11679 7 11721 11750
subst 11678 7 17 1724 11751
mp 11675 11676 11752
intro 11753
mp 1000 11673 11754
mp 11669 11755 1724
mp 5398 11665 11756
* 8064 5
s 11002
= 11758 11759
imp 11760 89
all 11761
imp 11762 89
imp 11763 89
all 11764
imp 11765 89
* 6467 1
* 6466 6466
* 6466 11768
s 11769
= 11767 11770
imp 11771 89
all 11772
= 304 6466
imp 11774 89
all 11775
imp 11776 89
spec 932 957 1724
= 304 421
imp 11779 89
all 11780
imp 11781 89
imp 308 11782
imp 8666 11783
spec 816 168 1724
spec 11784 252 11785
mp 5636 11786 8697
mp 2279 11787 1724
mp 11777 11778 11788
* 531 400
s 11790
* 11791 5
s 10987
= 11792 11793
imp 11794 89
all 11795
imp 11796 89
imp 11797 89
all 11798
imp 11799 89
* 420 17
* 420 8063
* 11801 11802
+ 11803 5
* 8064 11804
= 11805 11759
imp 11806 89
all 11807
imp 11808 89
* 329 6466
* 3749 11810
+ 11811 1
spec 11798 11812 1724
* 6467 11812
* 7117 11811
s 11815
= 11814 11816
spec 11807 11811 1724
= 11805 1
* 6467 11811
+ 11820 11767
* 8064 11803
+ 11822 11758
= 11823 1
+ 11820 11770
* 8063 8063
* 8063 11826
s 11827
+ 11822 11828
= 11829 1
* 1070 11811
s 11831
+ 11820 11832
* 7030 11803
s 11834
+ 11822 11835
= 11836 1
+ 6467 1070
* 11838 11811
s 11839
+ 8064 7030
* 11841 11803
s 11842
* 1 11803
s 11844
= 11843 11845
= 1 7146
= 7146 1
+ 329 168
* 11849 395
s 11850
+ 420 329
* 11852 309
s 11853
= 11854 1
+ 6466 1070
s 11856
= 1 11841
+ 8064 1
+ 8063 1
s 11860
= 11859 11861
spec 11 6466 1724
spec 11862 1070 11863
refl 11838
law 11865
subst 11858 11838 11857 11864 11866
= 11854 193
* 11852 1
+ 600 616
= 11869 11870
+ 531 5
* 11872 1
* 531 1
+ 11874 59
= 11873 11875
all 11876
spec 80 329 1724
spec 11877 168 11878
spec 11871 395 11879
refl 11851
law 11881
subst 11868 11850 11856 11880 11882
subst 11855 11857 11838 11867 11883
s 4319
= 7146 11885
+ 329 17
s 11887
= 1 11852
addS 329 17
law 11890
refl 11849
law 11892
subst 11889 11849 11888 11891 11893
= 531 193
+ 420 112
= 1 11896
refl 11887
law 11898
subst 11897 11887 127 1724 11899
refl 420
law 11901
subst 11895 127 11887 11900 11902
subst 9322 11888 11849 11894 11903
refl 7117
law 11905
subst 11886 420 11849 11904 11906
subst 11848 11851 11838 11884 11907
subst 11847 7117 11838 11908 11906
refl 11840
law 11910
subst 11846 11838 7117 11909 11911
+ 11820 11831
s 11913
+ 11822 11834
s 11915
= 11916 193
= 1 11842
* 11841 1
* 8064 1
* 7030 1
+ 11920 11921
= 11919 11922
+ 11791 5
* 11924 1
* 11791 1
+ 11926 59
= 11925 11927
all 11928
spec 80 6467 1724
spec 11929 1070 11930
spec 11923 11811 11931
refl 11839
law 11933
subst 11918 11839 11913 11932 11934
refl 11914
law 11936
subst 11917 11913 11839 11935 11937
addS 11820 11831
law 11939
subst 11837 11914 11840 11938 11940
subst 11837 11840 11816 11912 11941
+ 11822 193
= 11829 11943
= 1 11834
= 11834 1
* 168 3749
* 395 11810
* 11947 11948
* 309 11802
* 1 11950
= 11951 11827
* 329 11801
= 1 11953
= 11953 1
* 168 5
* 329 11956
* 329 17
* 420 11958
= 11959 600
refl 11957
law 11961
subst 11960 11956 395 1724 11962
+ 11460 355
+ 1307 11964
+ 5 11965
= 1 11959
= 11959 1
+ 5 1307
* 4498 11969
* 4554 9772
= 11971 1
+ 11969 11964
+ 9772 1
+ 17 11152
= 11974 11975
spec 9053 1307 9054
spec 11976 11964 11977
* 51 11969
* 112 11969
+ 11979 11980
* 51 9772
* 127 9772
+ 11982 11983
= 11984 1
+ 11969 11980
+ 9772 11983
= 11987 11974
= 11983 1
+ 355 11460
+ 1 6201
= 11120 11991
spec 15 355 1724
spec 11992 11460 11993
* 112 1307
+ 148 11995
* 127 9767
+ 146 11997
= 11998 1
+ 355 11995
+ 6201 11997
= 12001 11120
= 11997 1
* 5 934
* 17 4117
= 12005 70
refl 12004
law 12007
subst 12006 934 9767 10169 12008
* 355 17
* 6201 1
* 17 3607
= 12011 12012
spec 11188 112 11189
spec 12013 17 12014
* 148 17
* 146 112
= 12017 798
refl 12016
law 12019
subst 12018 148 355 10497 12020
= 1 12017
* 146 1
* 127 70
= 12023 12024
spec 4445 5 4446
spec 12025 17 12026
subst 12022 12016 11995 12027 12020
subst 12003 12016 12010 12021 12028
subst 12003 12010 12004 12015 12029
subst 12003 12004 11460 12009 12030
refl 12000
law 12032
subst 12002 11995 11460 12031 12033
+ 1 11997
= 11998 12035
refl 11996
law 12037
subst 12036 148 355 10497 12038
subst 11999 12000 11990 12034 12039
* 127 25
+ 146 3607
= 12041 12042
* 252 8
+ 4441 3612
= 12044 12045
all 12046
spec 74 112 1724
spec 12047 5 12048
spec 12043 1307 12049
subst 11989 11996 11990 12040 12050
subst 11989 11990 11964 11994 12051
refl 11986
law 12053
subst 11988 11980 11964 12052 12054
+ 1 11983
= 11984 12056
= 11982 1
* 51 1307
+ 218 12059
+ 6366 10542
= 12061 1
+ 5 12059
+ 17 10542
= 12064 25
spec 56 1307 1724
refl 12063
law 12067
subst 12065 12059 1307 12066 12068
+ 1 10542
= 12061 12070
refl 12060
law 12072
subst 12071 218 5 10556 12073
subst 12062 12063 11969 12069 12074
spec 10563 1307 10569
subst 12058 12060 11969 12075 12076
refl 11981
law 12078
subst 12057 11979 11969 12077 12079
subst 11985 11986 11973 12055 12080
spec 10662 11969 10663
subst 11972 11981 11973 12081 12082
subst 11972 11973 11966 11978 12083
* 4498 11956
* 4554 11958
= 12086 10660
= 11958 1
* 4496 5
* 4498 17
= 12090 1
+ 218 69
+ 6366 934
= 12093 1
+ 5 69
+ 17 934
= 12096 25
refl 12095
law 12098
subst 12097 69 1307 11361 12099
= 12093 11485
refl 12092
law 12102
subst 12101 218 5 10556 12103
subst 12094 12095 11969 12100 12104
= 10642 10645
spec 9315 17 9316
spec 12106 5 12107
subst 12091 12092 11969 12105 12108
= 11958 5186
refl 11956
law 12111
subst 12110 168 4496 4544 12112
subst 12088 12089 11969 12109 12113
refl 12085
law 12115
subst 12087 11956 11969 12114 12116
* 1 11958
= 11959 12118
subst 12119 329 4498 10143 11962
subst 11968 12085 11970 12117 12120
subst 11968 11970 11966 12084 12121
subst 11967 11957 11966 12122 11962
+ 5 355
* 4496 12124
+ 17 6201
* 4498 12126
= 12127 1
+ 1307 11460
+ 12124 12129
+ 9767 11559
+ 12126 12131
= 12132 1
+ 355 12129
+ 5 12134
+ 6201 12131
+ 17 12136
= 12137 25
= 12136 1
+ 1307 11990
+ 6201 11559
+ 9767 12141
= 12142 11152
refl 12140
law 12144
subst 12143 11990 11964 11994 12145
+ 6201 11152
+ 9767 11120
= 12147 12148
+ 1219 8
+ 1219 1
+ 5 12151
= 12150 12152
all 12153
spec 34 355 1724
spec 12154 1307 12155
spec 12149 11460 12156
subst 12139 12140 11965 12146 12157
refl 12135
law 12159
subst 12138 12134 11965 12158 12160
+ 12126 1
+ 17 11120
= 12162 12163
spec 9053 355 9054
spec 12164 12129 12165
subst 12133 12135 11966 12161 12166
* 51 12124
* 17 12124
+ 12168 12169
* 51 12126
* 112 12126
+ 12171 12172
= 12173 1
+ 12124 12169
+ 12126 12172
= 12176 12162
= 12172 1
+ 69 11595
* 112 6201
+ 934 12180
= 12181 1
+ 1307 11595
+ 9767 12180
= 12184 11152
= 12180 1
* 1307 112
spec 11226 112 11227
* 934 127
= 12189 4430
refl 11605
law 12191
subst 12190 69 1307 11361 12192
= 1 12189
spec 11503 112 11504
subst 12194 11605 11595 12195 12192
subst 12186 11605 12187 12193 12196
subst 12186 12187 11460 12188 12197
refl 12183
law 12199
subst 12185 11595 11460 12198 12200
+ 1 12180
= 12181 12202
refl 12179
law 12204
subst 12203 69 1307 11361 12205
subst 12182 12183 12129 12201 12206
* 112 25
+ 934 882
= 12208 12209
spec 9982 5 9983
spec 12210 355 12211
subst 12178 12179 12129 12207 12212
refl 12175
law 12214
subst 12177 12169 12129 12213 12215
+ 1 12172
= 12173 12217
= 12171 1
+ 218 11263
* 51 6201
+ 6366 12221
= 12222 1
+ 5 11263
+ 17 12221
= 12225 25
spec 56 355 1724
refl 12224
law 12228
subst 12226 11263 355 12227 12229
+ 1 12221
= 12222 12231
refl 12220
law 12233
subst 12232 218 5 10556 12234
subst 12223 12224 12124 12230 12235
spec 10563 355 10569
subst 12219 12220 12124 12236 12237
refl 12170
law 12239
subst 12218 12168 12124 12238 12240
subst 12174 12175 12130 12216 12241
spec 12106 12124 12107
subst 12128 12170 12130 12242 12243
subst 12128 12130 11966 12167 12244
* 4496 3749
* 4498 11801
= 12247 10642
= 11801 1
* 4498 5
* 4554 17
= 12251 1
+ 218 148
+ 6366 146
= 12254 1
+ 5 148
+ 17 146
= 12257 25
refl 12256
law 12259
subst 12258 148 355 10497 12260
+ 1 146
= 12254 12262
refl 12253
law 12264
subst 12263 218 5 10556 12265
subst 12255 12256 12124 12261 12266
spec 10662 5 10663
subst 12252 12253 12124 12267 12268
= 11801 5186
refl 3749
law 12271
subst 12270 329 4498 10143 12272
subst 12249 12250 12124 12269 12273
refl 12246
law 12275
subst 12248 3749 12124 12274 12276
* 1 11801
= 11953 12278
refl 11947
law 12280
subst 12279 168 4496 4544 12281
subst 11955 12246 12125 12277 12282
subst 11955 12125 11966 12245 12283
subst 11955 11966 11957 12123 12284
subst 11955 11957 6466 11963 12285
subst 11954 11947 6466 12286 12281
* 8063 1
= 12288 11827
= 1 11950
= 11950 1
* 395 329
* 12292 6466
* 309 420
* 12294 8063
* 1 8063
= 12295 12296
* 309 1
= 12298 4319
spec 66 395 1724
spec 12299 329 12300
refl 12293
law 12302
subst 12297 12292 6466 12301 12303
= 1 12295
* 12294 1
* 309 600
= 12306 12307
* 400 5
* 12309 1
* 400 59
= 12310 12311
all 12312
spec 86 395 1724
spec 12313 329 12314
spec 12308 6466 12315
subst 12305 12293 11948 12316 12303
subst 12291 12293 11768 12304 12317
refl 11948
law 12319
subst 12290 11948 11768 12318 12320
refl 11769
law 12322
subst 12289 11768 11948 12321 12323
subst 11952 6466 11947 12287 12324
* 11801 1
* 7030 12326
* 11953 12298
= 12327 12328
* 7076 59
* 400 1
* 421 12331
= 12330 12332
all 12333
* 531 17
* 12335 59
* 532 70
= 12336 12337
all 12338
all 12339
spec 940 168 1724
spec 12340 395 12341
spec 12334 3749 12342
spec 12329 11810 12343
subst 11946 11949 11769 12325 12344
refl 11831
law 12346
subst 11945 11831 11769 12345 12347
refl 11825
law 12349
subst 11944 11769 11831 12348 12350
subst 11830 11833 11816 11942 12351
+ 11822 1
= 11823 12353
refl 11821
law 12355
subst 12354 11767 11770 1724 12356
subst 11824 11825 11816 12352 12357
+ 11803 1
* 8064 12359
+ 11822 11920
= 12360 12361
* 11791 8
+ 11792 11926
= 12363 12364
all 12365
spec 74 6467 1724
spec 12366 11811 12367
spec 12362 1 12368
subst 11819 11821 11816 12358 12369
mp 11817 11818 12370
intro 12371
mp 11809 11813 12372
intro 12373
mp 11800 1724 12374
intro 12375
gen 12376
mp 11773 11789 12377
intro 12378
dne 12379
mp 11766 1724 12380
intro 12381
gen 12382
mp 11663 11757 12383
intro 12384
dne 12385
mp 11660 1724 12386
intro 12387
gen 12388
mp 291 1724 12389
intro 12390
dne 12391
intro 12392
intro 12393
intro 12394
intro 12395
gen 12396
gen 12397
gen 12398
gen 12399
mp 978 11650 12400
intro 12401
* 4117 69
= 12403 1
* 112 83
* 112 69
* 127 12406
= 12407 1
* 112 10081
* 146 148
= 1 12410
spec 12025 70 12026
refl 936
law 12413
subst 12411 936 12409 12412 12414
= 12407 3607
= 12406 1
* 17 148
= 1 12418
= 12418 1
= 12418 70
refl 10081
law 12422
subst 12421 70 5186 11212 12423
subst 12420 11593 11456 11614 12424
subst 12419 10081 11456 12425 12423
* 17 64
= 11995 1
* 1 69
= 12004 59
refl 12429
law 12431
subst 12430 69 1307 11361 12432
* 5186 5
spec 11204 5 11205
* 70 5
= 12016 5186
refl 12436
law 12438
subst 12437 70 5186 11212 12439
= 1 12016
spec 11187 5 11217
subst 12441 12436 12427 12442 12439
subst 12428 12436 12434 12440 12443
subst 12428 12434 12429 12435 12444
subst 12428 12429 11456 12433 12445
= 12406 882
refl 83
law 12448
subst 12447 59 64 11180 12449
subst 12417 12427 11456 12446 12450
subst 12417 11456 10081 12426 12451
refl 12405
law 12453
subst 12416 83 10081 12452 12454
subst 12408 12409 936 12415 12455
spec 10477 59 10478
subst 12404 12405 936 12456 12457
gen 12458
gen 12459
gen 12460
gen 12461
mp 941 12402 12462
intro 12463
spec 923 1 1724
mp 308 12465 1724
* 168 1
* 17 11086
s 12468
= 12467 12469
imp 12470 89
all 12471
imp 12472 89
s 59
* 6 12474
= 12475 927
spec 12471 12474 1724
s 64
* 193 12478
* 1 1
* 1 12480
s 12481
= 12479 12482
* 6 5
s 12484
* 5498 12485
= 12486 1
+ 12480 12481
+ 12480 12488
+ 12480 12489
+ 1 12490
+ 1 12491
+ 1 12492
+ 51 12493
+ 51 12494
* 193 193
* 193 12496
s 12497
* 6 6
* 6 12499
s 12500
= 1 12501
= 12501 1
+ 12494 51
+ 925 926
+ 925 12505
+ 925 12506
+ 5 12507
+ 5 12508
+ 5 12509
+ 51 12510
+ 12511 51
= 12512 1
+ 12493 51
+ 51 12514
+ 12510 51
+ 51 12516
= 12517 304
= 12516 1
+ 51 12492
+ 1 12520
spec 10599 12492 10601
+ 12492 51
+ 1 12523
+ 12509 51
+ 5 12525
= 12526 8
= 12525 1
+ 51 12491
+ 1 12529
spec 10599 12491 10601
+ 12491 51
+ 1 12532
+ 12508 51
+ 5 12534
= 12535 8
= 12534 1
+ 51 12490
+ 1 12538
spec 10599 12490 10601
+ 12490 51
+ 1 12541
+ 12507 51
+ 5 12543
= 12544 8
= 12543 1
+ 51 12489
+ 12480 12547
+ 925 304
+ 925 1
+ 51 12550
= 12549 12551
+ 11086 8
+ 11086 1
+ 5 12554
= 12553 12555
all 12556
spec 34 12480 1724
spec 12557 51 12558
spec 12552 12489 12559
+ 12489 51
+ 12480 12561
+ 12506 51
+ 925 12563
= 12564 12550
= 12563 1
+ 51 12488
+ 12480 12567
spec 12552 12488 12559
+ 12488 51
+ 12480 12570
+ 12505 51
+ 925 12572
= 12573 12550
= 12572 1
+ 51 12481
+ 12480 12576
spec 12552 12481 12559
+ 12481 51
+ 12480 12579
+ 926 51
+ 925 12581
= 12582 12550
+ 926 1
+ 1 926
= 12584 12585
spec 15 12481 1724
spec 12586 51 12587
refl 12580
law 12589
subst 12583 12579 12576 12588 12590
+ 12505 1
+ 925 12584
= 12592 12593
+ 11086 5
+ 12595 1
= 12596 12553
all 12597
spec 23 12480 1724
spec 12598 12481 12599
spec 12594 51 12600
subst 12575 12580 12577 12591 12601
subst 12575 12577 12567 12578 12602
refl 12571
law 12604
subst 12574 12570 12567 12603 12605
+ 12506 1
+ 925 12592
= 12607 12608
spec 12598 12488 12599
spec 12609 51 12610
subst 12566 12571 12568 12606 12611
subst 12566 12568 12547 12569 12612
refl 12562
law 12614
subst 12565 12561 12547 12613 12615
+ 12507 1
+ 925 12607
= 12617 12618
spec 12598 12489 12599
spec 12619 51 12620
subst 12546 12562 12548 12616 12621
subst 12546 12548 12538 12560 12622
refl 12542
law 12624
subst 12545 12541 12538 12623 12625
+ 12508 1
+ 5 12617
= 12627 12628
spec 22 12490 9095
spec 12629 51 12630
subst 12537 12542 12539 12626 12631
subst 12537 12539 12529 12540 12632
refl 12533
law 12634
subst 12536 12532 12529 12633 12635
+ 12509 1
+ 5 12627
= 12637 12638
spec 22 12491 9095
spec 12639 51 12640
subst 12528 12533 12530 12636 12641
subst 12528 12530 12520 12531 12642
refl 12524
law 12644
subst 12527 12523 12520 12643 12645
+ 12510 1
+ 5 12637
= 12647 12648
spec 22 12492 9095
spec 12649 51 12650
subst 12519 12524 12521 12646 12651
subst 12519 12521 12494 12522 12652
refl 12515
law 12654
subst 12518 12514 12494 12653 12655
+ 12511 1
+ 51 12647
= 12657 12658
spec 11135 12493 11136
spec 12659 51 12660
subst 12513 12515 12495 12656 12661
s 12494
= 1 12512
+ 12494 0
s 12665
+ 12511 0
s 12667
= 12668 193
add0 12494
law 12670
refl 12666
law 12672
subst 12669 12665 12494 12671 12673
addS 12494 0
law 12675
subst 12513 12666 12663 12674 12676
refl 12504
law 12678
subst 12664 12504 12663 12677 12679
= 12501 193
= 12500 1
+ 1 12480
+ 1 12683
+ 51 12684
* 304 12685
+ 5 925
+ 5 12687
+ 51 12688
* 9311 12689
= 12690 1
+ 1 12489
+ 12685 12692
+ 5 12506
+ 12689 12694
= 12695 1
+ 12684 12692
+ 51 12697
+ 12688 12694
+ 51 12699
= 12700 304
= 12699 1
+ 12683 12692
+ 1 12703
+ 12687 12694
+ 5 12705
= 12706 8
= 12705 1
+ 12480 12692
+ 1 12709
+ 925 12694
+ 5 12711
= 12712 8
+ 925 8
+ 5 12550
= 12714 12715
spec 12557 1 12558
spec 12716 12489 12717
refl 12710
law 12719
subst 12713 12709 12491 12718 12720
+ 12687 1
= 12722 12715
spec 22 12480 9095
spec 12723 12692 12724
subst 12708 12710 12492 12721 12725
refl 12704
law 12727
subst 12707 12703 12492 12726 12728
+ 12688 1
+ 5 12722
= 12730 12731
spec 22 12683 9095
spec 12732 12692 12733
subst 12702 12704 12493 12729 12734
refl 12698
law 12736
subst 12701 12697 12493 12735 12737
+ 12689 1
+ 51 12730
= 12739 12740
spec 11135 12684 11136
spec 12741 12692 12742
subst 12696 12698 12494 12738 12743
* 51 12685
* 1 12685
+ 12745 12746
* 51 12689
* 5 12689
+ 12748 12749
= 12750 1
+ 12685 12746
+ 12689 12749
= 12753 12739
= 12749 1
* 1 12684
+ 52 12756
* 5 12688
+ 9147 12758
= 12759 1
+ 1 12756
+ 5 12758
= 12762 8
= 12758 1
* 1 12683
+ 12480 12765
* 5 12687
+ 925 12767
= 12768 12550
* 5 8
+ 925 59
= 12770 12771
spec 73 1 9200
spec 12772 12480 12773
refl 12766
law 12775
subst 12769 12765 12488 12774 12776
spec 12772 12683 12773
subst 12764 12766 12489 12777 12778
refl 12761
law 12780
subst 12763 12756 12489 12779 12781
+ 1 12758
= 12759 12783
refl 12757
law 12785
subst 12784 52 1 9208 12786
subst 12760 12761 12692 12782 12787
spec 9215 12684 9216
subst 12755 12757 12692 12788 12789
refl 12752
law 12791
subst 12754 12746 12692 12790 12792
+ 1 12749
= 12750 12794
= 12748 1
* 51 12684
+ 11260 12797
* 51 12688
+ 11260 12799
= 12800 1
+ 51 12797
+ 51 12799
= 12803 304
= 12799 1
* 51 12683
+ 55 12806
* 51 12687
+ 218 12808
= 12809 1
+ 1 12806
+ 5 12808
= 12812 8
= 12808 1
* 51 12480
+ 55 12815
* 51 925
+ 218 12817
= 12818 1
+ 1 12815
+ 5 12817
= 12821 8
spec 56 12480 1724
refl 12820
law 12824
subst 12822 12815 12480 12823 12825
+ 1 12817
= 12818 12827
refl 12816
law 12829
subst 12828 55 1 9697 12830
subst 12819 12820 12683 12826 12831
spec 10567 1 10568
spec 10566 12480 12833
subst 12814 12816 12683 12832 12834
refl 12811
law 12836
subst 12813 12806 12683 12835 12837
+ 1 12808
= 12809 12839
refl 12807
law 12841
subst 12840 55 1 9697 12842
subst 12810 12811 12684 12838 12843
spec 10566 12683 12833
subst 12805 12807 12684 12844 12845
refl 12802
law 12847
subst 12804 12797 12684 12846 12848
+ 1 12799
= 12800 12850
refl 12798
law 12852
subst 12851 11260 51 11275 12853
subst 12801 12802 12685 12849 12854
spec 11282 12684 11283
subst 12796 12798 12685 12855 12856
refl 12747
law 12858
subst 12795 12745 12685 12857 12859
subst 12751 12752 12693 12793 12860
spec 9315 1 9316
spec 9314 12685 12862
subst 12691 12747 12693 12861 12863
subst 12691 12693 12494 12744 12864
* 304 12496
* 9311 12499
= 12867 9312
= 12499 1
* 304 304
* 9311 9311
= 12871 1
+ 304 12683
spec 11134 12683 11723
* 1 304
+ 11280 12875
* 51 9311
* 5 9311
+ 12877 12878
= 12879 1
+ 304 12875
+ 9311 12878
= 12882 11133
= 12878 1
+ 52 12480
+ 9147 925
+ 1 925
= 12886 12887
refl 12885
law 12889
subst 12888 52 1 9208 12890
spec 9215 1 9216
subst 12884 12885 12683 12891 12892
refl 12881
law 12894
subst 12883 12875 12683 12893 12895
+ 1 12878
= 12879 12897
= 12877 1
+ 11260 218
= 12900 1
+ 51 55
+ 51 218
= 12903 304
refl 12902
law 12905
subst 12904 55 1 9697 12906
+ 1 218
= 12900 12908
refl 11281
law 12910
subst 12909 11260 51 11275 12911
subst 12901 12902 304 12907 12912
spec 11282 1 11283
subst 12899 11281 304 12913 12914
refl 12876
law 12916
subst 12898 11280 304 12915 12917
subst 12880 12881 12873 12896 12918
spec 9314 304 12862
subst 12872 12876 12873 12919 12920
subst 12872 12873 12685 12874 12921
* 304 193
* 9311 6
= 12924 9312
refl 12923
law 12926
subst 12925 193 304 11746 12927
* 1 6
= 12499 12929
refl 12496
law 12931
subst 12930 193 304 11746 12932
subst 12869 12923 12870 12928 12933
subst 12869 12870 12685 12922 12934
refl 12866
law 12936
subst 12868 12496 12685 12935 12937
* 1 12499
= 12500 12939
refl 12497
law 12941
subst 12940 193 304 11746 12942
subst 12682 12866 12686 12938 12943
subst 12682 12686 12494 12865 12944
refl 12498
law 12946
subst 12681 12497 12494 12945 12947
subst 12503 12663 12504 12680 12948
subst 12503 12504 12495 12662 12949
subst 12502 12498 12495 12950 12947
+ 51 304
+ 51 12683
* 12952 12953
+ 51 9311
+ 51 12687
* 12955 12956
= 12957 1
+ 1 12692
+ 51 12959
+ 12953 12960
+ 5 12694
+ 51 12962
+ 12956 12963
= 12964 1
+ 12683 12960
+ 51 12966
+ 12687 12963
+ 51 12968
= 12969 304
= 12968 1
+ 12480 12960
+ 1 12972
+ 925 12963
+ 5 12974
= 12975 8
= 12974 1
+ 12480 12959
+ 51 12978
+ 925 12962
+ 51 12980
= 12981 304
= 12980 1
spec 12716 12692 12717
subst 12983 12710 12492 12721 12984
refl 12979
law 12986
subst 12982 12978 12492 12985 12987
spec 12552 12959 12559
subst 12977 12979 12520 12988 12989
refl 12973
law 12991
subst 12976 12972 12520 12990 12992
spec 12723 12960 12724
subst 12971 12973 12521 12993 12994
subst 12971 12521 12494 12522 12995
refl 12967
law 12997
subst 12970 12966 12494 12996 12998
+ 12956 1
+ 51 12722
= 13000 13001
spec 11135 12683 11136
spec 13002 12960 13003
subst 12965 12967 12495 12999 13004
* 51 12953
* 304 12953
+ 13006 13007
* 51 12956
* 9311 12956
+ 13009 13010
= 13011 1
+ 12953 13007
+ 12956 13010
= 13014 13000
= 13010 1
+ 1 12488
+ 12953 13017
+ 5 12505
+ 12956 13019
= 13020 1
+ 12683 13017
+ 51 13022
+ 12687 13019
+ 51 13024
= 13025 304
= 13024 1
+ 12480 13017
+ 1 13028
+ 925 13019
+ 5 13030
= 13031 8
spec 12716 12488 12717
refl 13029
law 13034
subst 13032 13028 12692 13033 13035
spec 12723 13017 12724
subst 13027 13029 12959 13036 13037
refl 13023
law 13039
subst 13026 13022 12959 13038 13040
spec 13002 13017 13003
subst 13021 13023 12960 13041 13042
* 1 12953
+ 13006 13044
* 5 12956
+ 13009 13046
= 13047 1
+ 12953 13044
+ 12956 13046
= 13050 13000
= 13046 1
+ 52 12765
+ 9147 12767
= 13054 1
+ 1 12765
+ 5 12767
= 13057 8
refl 13056
law 13059
subst 13058 12765 12488 12774 13060
+ 1 12767
= 13054 13062
refl 13053
law 13064
subst 13063 52 1 9208 13065
subst 13055 13056 13017 13061 13066
spec 9215 12683 9216
subst 13052 13053 13017 13067 13068
refl 13049
law 13070
subst 13051 13044 13017 13069 13071
+ 1 13046
= 13047 13073
= 13009 1
+ 11260 12806
+ 11260 12808
= 13077 1
+ 51 12806
+ 51 12808
= 13080 304
refl 13079
law 13082
subst 13081 12806 12683 12835 13083
= 13077 12839
refl 13076
law 13086
subst 13085 11260 51 11275 13087
subst 13078 13079 12953 13084 13088
spec 11282 12683 11283
subst 13075 13076 12953 13089 13090
refl 13045
law 13092
subst 13074 13006 12953 13091 13093
subst 13048 13049 13018 13072 13094
spec 9314 12953 12862
subst 13016 13045 13018 13095 13096
subst 13016 13018 12960 13043 13097
refl 13013
law 13099
subst 13015 13007 12960 13098 13100
+ 1 13010
= 13011 13102
refl 13008
law 13104
subst 13103 13006 12953 13091 13105
subst 13012 13013 12961 13101 13106
* 12955 1
+ 55 9312
= 13108 13109
spec 9315 304 9316
spec 13110 12953 13111
subst 12958 13008 12961 13107 13112
subst 12958 12961 12495 13005 13113
* 193 1
s 13115
* 12952 13116
* 12955 12485
= 13118 13108
= 12485 1
+ 12683 51
+ 12687 51
= 13122 1
+ 51 12480
+ 1 13124
spec 10599 12480 10601
+ 12480 51
+ 1 13127
+ 925 51
+ 5 13129
= 13130 8
= 12550 12887
spec 15 12480 1724
spec 13132 51 13133
refl 13128
law 13135
subst 13131 13127 13124 13134 13136
spec 12723 51 12724
subst 13123 13128 13125 13137 13138
subst 13123 13125 12953 13126 13139
s 12683
= 1 13122
+ 12683 0
s 13143
+ 12687 0
s 13145
= 13146 193
add0 12683
law 13148
refl 13144
law 13150
subst 13147 13143 12683 13149 13151
addS 12683 0
law 13153
subst 13123 13144 13141 13152 13154
refl 13121
law 13156
subst 13142 13121 13141 13155 13157
= 12485 193
= 12484 1
* 304 1
* 9311 5
= 13162 1
+ 55 12480
+ 218 925
= 13165 12887
refl 13164
law 13167
subst 13166 55 1 9697 13168
spec 9314 1 12862
subst 13163 13164 12683 13169 13170
= 12484 64
refl 13115
law 13173
subst 13172 193 304 11746 13174
subst 13160 13161 12683 13171 13175
refl 13116
law 13177
subst 13159 13115 12683 13176 13178
subst 13120 13141 13121 13158 13179
subst 13120 13121 12953 13140 13180
refl 13117
law 13182
subst 13119 13116 12953 13181 13183
* 1 12485
= 12486 13185
s 193
= 5498 1
+ 304 51
+ 9311 51
= 13190 1
+ 51 11727
+ 51 11698
= 13193 304
refl 13192
law 13195
subst 13194 11727 304 11729 13196
spec 11134 51 11723
subst 13191 13192 12952 13197 13198
s 304
= 1 13190
+ 304 0
s 13202
+ 9311 0
s 13204
= 13205 193
add0 304
law 13207
refl 13203
law 13209
subst 13206 13202 304 13208 13210
addS 304 0
law 13212
subst 13191 13203 13200 13211 13213
refl 13189
law 13215
subst 13201 13189 13200 13214 13216
= 5498 193
refl 13187
law 13219
subst 13218 193 304 11746 13220
subst 13188 13200 13189 13217 13221
subst 13188 13189 12952 13199 13222
* 13187 13116
refl 13224
law 13225
subst 13186 13187 12952 13223 13226
subst 12487 13117 12954 13184 13227
subst 12487 12954 12495 13114 13228
subst 12487 12495 12498 12951 13229
subst 12483 193 5 5367 13230
mp 12476 12477 13231
intro 13232
mp 12473 1724 13233
intro 13234
gen 13235
mp 196 12466 13236
intro 13237
dne 13238
intro 13239
gen 13240
mp 933 12464 13241
intro 13242
mp 308 3575 1724
mp 1725 13244 3585
intro 13245
mp 192 5338 13246
intro 13247
gen 13248
mp 924 13243 13249
intro 13250
imp 1263 908
imp 308 13252
all 13253
imp 13254 912
imp 13255 89
imp 13256 89
imp 308 13257
imp 13258 89
imp 13259 89
all 13260
imp 13261 89
imp 920 13262
all 13263
imp 1306 908
imp 308 13265
all 13266
imp 13267 200
imp 13268 89
imp 13269 89
imp 308 13270
imp 13271 89
imp 13272 89
all 13273
imp 13274 89
ind 920
= 59 168
imp 13277 89
all 13278
imp 13279 89
imp 1306 13280
imp 308 13281
all 13282
imp 102 89
imp 13283 13284
imp 13285 89
imp 13286 89
imp 483 13287
imp 13288 89
spec 13273 193 1724
mp 483 1724 1864
spec 1743 1 1744
spec 1742 0 13292
mp 308 13293 1724
mp 1306 13294 1724
mp 1302 1734 13295
intro 13296
dne 13297
intro 13298
intro 13299
gen 13300
mp 13283 1724 13301
mp 102 13302 8435
intro 13303
mp 13286 13291 13304
intro 13305
mp 13289 13290 13306
intro 13307
mp 13275 13276 13308
imp 5642 908
imp 308 13310
all 13311
imp 13312 5394
imp 13313 89
imp 13314 89
imp 308 13315
imp 13316 89
imp 13317 89
all 13318
imp 13319 89
* 5 168
= 304 13321
imp 13322 89
all 13323
imp 13324 89
* 17 329
= 59 13326
imp 13327 89
all 13328
imp 13329 89
imp 1263 13330
imp 308 13331
all 13332
= 113 13321
imp 13334 89
all 13335
imp 13336 89
imp 13337 89
imp 13333 13338
imp 13339 89
imp 13340 89
imp 13325 13341
imp 13342 89
spec 13318 12929 1724
spec 816 1 1724
spec 815 6 13345
mp 308 13346 1724
mp 1259 13347 5676
mp 13325 1724 13348
= 1 168
imp 13350 89
= 70 112
imp 13352 89
all 13353
imp 13354 89
= 70 148
imp 13356 89
all 13357
imp 13358 89
imp 13355 13359
spec 893 1 1724
spec 892 5 13361
spec 13360 168 13362
imp 562 993
imp 308 13364
spec 13365 1 1724
mp 308 13366 1724
spec 895 17 10968
spec 209 168 10966
mp 1263 13369 1724
mp 13351 13370 1724
mp 628 13368 13371
mp 451 13367 13372
mp 908 13363 13373
mp 13330 1724 13374
intro 13375
= 64 13321
spec 13328 5 1724
= 5186 13326
subst 2785 1 168 1724 2855
* 1 329
= 616 13381
spec 66 168 1724
spec 13382 5 13383
subst 13379 168 1 13380 13384
mp 13377 13378 13385
intro 13386
mp 13330 1724 13387
intro 13388
mp 13351 13376 13389
intro 13390
dne 13391
intro 13392
intro 13393
gen 13394
mp 13333 1724 13395
= 8 13321
imp 13397 89
all 13398
imp 13399 89
spec 5288 1 5289
spec 8611 12929 13401
mp 121 13402 1724
spec 903 1 1724
spec 902 6 13404
mp 1259 13405 5676
mp 13400 13403 13406
mp 13337 13396 13407
intro 13408
mp 13340 13349 13409
intro 13410
mp 13343 13344 13411
intro 13412
intro 13413
mp 121 1724 1724
intro 13415
intro 13416
mp 913 1724 13417
intro 13418
dne 13419
mp 121 13414 13420
intro 13421
mp 911 1724 1724
intro 13423
intro 13424
mp 913 1724 13425
intro 13426
dne 13427
mp 911 13422 13428
intro 13429
mp 914 1724 1724
intro 13431
intro 13432
mp 916 1724 13433
intro 13434
dne 13435
mp 914 13430 13436
intro 13437
mp 916 1724 7744
intro 13439
dne 13440
mp 308 13438 13441
intro 13442
mp 917 13443 1724
mp 13320 1724 13444
intro 13445
gen 13446
mp 919 1724 13447
intro 13448
dne 13449
intro 13450
gen 13451
mp 13264 13309 13452
gen 13453
mp 922 13251 13454
intro 13455
+ 9150 1
= 13457 69
imp 13458 89
all 13459
imp 13460 89
= 25 9150
imp 13462 89
all 13463
imp 13464 89
= 113 9969
imp 13466 89
all 13467
imp 13468 89
+ 9969 1
= 13470 5
imp 13471 89
all 13472
imp 13473 89
imp 13474 121
imp 13469 13475
spec 8612 9147 8613
spec 13476 59 13477
= 5 9147
imp 1955 121
spec 110 5 1724
spec 13480 9147 13481
= 1 9150
refl 9147
law 13484
subst 13483 9147 5 4210 13485
mp 13479 13482 13486
mp 13465 13478 13487
= 13470 148
imp 13489 89
all 13490
imp 13491 89
imp 308 13492
imp 10783 13493
= 147 3682
imp 13495 89
all 13496
imp 13497 89
imp 108 13498
imp 8662 13499
all 13500
= 1501 112
imp 13502 89
all 13503
imp 13504 89
* 252 17
+ 13506 1
= 13507 148
imp 13508 89
all 13509
imp 13510 89
imp 108 13511
imp 13505 13512
all 13513
all 13514
spec 157 5 1724
spec 13515 5 13516
spec 13501 51 13517
spec 13494 1 13518
mp 7779 13519 7781
mp 308 13520 1724
mp 13461 13488 13521
intro 13522
gen 13523
gen 13524
mp 904 13456 13525
intro 13526
+ 4524 1
= 13528 11698
imp 13529 89
all 13530
imp 13531 89
= 4579 18
imp 13533 89
all 13534
imp 13535 89
imp 13536 8609
all 13537
spec 166 5 1724
spec 13538 1 13539
spec 164 51 13540
= 169 11698
imp 13542 89
all 13543
imp 13544 89
= 13528 168
imp 13546 89
all 13547
imp 13548 89
+ 4529 1
= 13550 329
imp 13551 89
all 13552
imp 13553 89
= 13550 5
imp 13555 89
all 13556
imp 13557 89
imp 2618 13558
imp 13554 13559
+ 4566 1
= 13561 17
imp 13562 89
all 13563
imp 13564 89
= 13561 5
imp 13566 89
all 13567
imp 13568 89
imp 108 13569
imp 13565 13570
all 13571
spec 125 11698 1724
spec 13572 6 13573
spec 13560 11727 13574
= 11698 6
imp 11701 13558
spec 110 11698 1724
spec 13577 6 13578
subst 13350 6 9311 11716 2014
subst 11701 9311 6 13580 11699
mp 13576 13579 13581
mp 13549 13575 13582
= 7 11698
imp 13584 89
all 13585
imp 13586 89
= 330 168
imp 13588 89
all 13589
imp 13590 89
imp 186 2618
imp 13591 13592
spec 7834 193 7835
spec 13593 11727 13594
mp 173 13595 1724
= 193 11727
imp 11726 186
spec 110 193 1724
spec 13598 11727 13599
subst 11730 11727 304 11729 11744
subst 11726 304 11727 13601 11746
mp 13597 13600 13602
mp 13587 13596 13603
mp 13545 13583 13604
mp 13532 13541 13605
intro 13606
gen 13607
gen 13608
mp 897 13527 13609
intro 13610
= 3607 934
imp 13612 89
all 13613
imp 13614 89
* 112 64
= 13616 69
spec 13613 64 1724
* 127 1307
= 13619 1
* 882 5
* 3682 17
= 13622 5186
refl 13621
law 13624
subst 13623 882 17 1724 13625
= 1 13622
spec 4440 5 4447
subst 13627 13621 13616 13628 13625
subst 13620 13621 69 13626 13629
mp 13617 13618 13630
intro 13631
mp 13615 1724 13632
intro 13633
gen 13634
mp 885 1724 13635
intro 13636
dne 13637
intro 13638
gen 13639
gen 13640
gen 13641
mp 894 13611 13642
intro 13643
= 7 355
imp 13645 89
all 13646
imp 13647 89
imp 503 505
imp 393 505
= 330 253
imp 13651 89
all 13652
imp 13653 89
imp 13654 89
imp 451 13655
imp 13656 89
imp 13657 89
imp 4885 13658
imp 13659 89
imp 13660 89
all 13661
imp 13662 89
imp 387 13663
imp 495 13664
imp 13665 89
imp 13650 13666
imp 13667 89
imp 13668 89
imp 13649 13669
imp 13670 89
imp 859 13671
imp 204 13672
imp 797 13673
imp 387 13674
imp 495 13675
= 563 691
imp 13677 89
all 13678
imp 13679 89
imp 13680 89
imp 562 13681
imp 13682 89
imp 13683 89
imp 2212 13684
imp 13685 89
imp 13686 89
all 13687
imp 13688 89
imp 499 13689
imp 1500 13690
imp 13691 89
imp 506 13692
imp 13693 89
imp 13694 89
imp 2197 13695
imp 13696 89
imp 13654 13697
imp 451 13698
imp 1394 13699
imp 499 13700
imp 1500 13701
all 13702
= 563 310
imp 13704 89
all 13705
imp 13706 89
imp 13707 89
imp 562 13708
imp 13709 89
imp 13710 89
imp 4963 13711
imp 13712 89
imp 13713 89
all 13714
imp 13715 89
imp 499 13716
imp 2099 13717
imp 13718 89
imp 506 13719
imp 13720 89
imp 13721 89
imp 5831 13722
imp 13723 89
imp 5346 13724
imp 451 13725
imp 2079 13726
imp 499 13727
imp 2099 13728
all 13729
all 13730
spec 592 17 1724
spec 13731 1 13732
spec 13703 5 13733
spec 13676 1 13734
mp 383 13735 1724
imp 797 308
imp 1394 308
all 13738
spec 835 17 1724
spec 3288 17 3289
mp 3286 13741 3291
mp 383 13742 1724
mp 499 13740 13743
spec 13739 5 13744
spec 13737 1 13745
mp 831 13746 1724
mp 308 13736 13747
mp 831 13748 1724
mp 92 13749 10700
+ 219 1
= 13751 355
imp 13752 89
all 13753
imp 13754 89
= 7 219
imp 13756 89
all 13757
imp 13758 89
= 169 6367
imp 13760 89
all 13761
imp 13762 89
+ 6367 1
= 13764 5
imp 13765 89
all 13766
imp 13767 89
imp 13768 186
imp 13763 13769
s 55
spec 10739 13771 10740
spec 13770 5186 13772
= 193 13771
spec 13598 13771 13599
= 1 219
= 219 1
= 219 193
refl 13771
law 13779
subst 13778 55 1 9697 13780
subst 13777 193 11727 11745 13781
subst 13777 11727 304 11729 13782
subst 13776 13771 304 13783 13780
subst 11726 304 13771 13784 11746
mp 13774 13775 13785
mp 13759 13773 13786
= 5263 355
imp 13788 89
all 13789
imp 13790 89
= 13751 148
imp 13792 89
all 13793
imp 13794 89
= 13764 146
imp 13796 89
all 13797
imp 13798 89
imp 5279 13768
imp 13799 13800
+ 6329 1
= 13802 17
imp 13803 89
all 13804
imp 13805 89
= 13802 5
imp 13807 89
all 13808
imp 13809 89
imp 108 13810
imp 13806 13811
all 13812
spec 125 13771 1724
spec 13813 70 13814
spec 13801 5186 13815
= 13764 3682
imp 13817 89
all 13818
imp 13819 89
imp 108 13820
imp 387 13821
imp 495 13822
= 13764 4441
imp 13824 89
all 13825
imp 13826 89
imp 108 13827
imp 387 13828
imp 1500 13829
all 13830
= 13764 148
imp 13832 89
all 13833
imp 13834 89
imp 108 13835
imp 387 13836
imp 383 13837
all 13838
all 13839
spec 852 51 1724
spec 13840 17 13841
spec 13831 1 13842
spec 13823 1 13843
mp 383 13844 1724
mp 308 13845 13747
mp 92 13846 10700
mp 13795 13816 13847
spec 5305 5186 5306
mp 11178 13849 11212
mp 13791 13848 13850
mp 13755 13787 13851
mp 13648 13750 13852
intro 13853
intro 13854
gen 13855
gen 13856
gen 13857
mp 881 13644 13858
intro 13859
+ 11801 1
= 13861 148
imp 13862 89
all 13863
imp 13864 89
= 842 11801
imp 13866 89
all 13867
imp 13868 89
= 1405 7431
imp 13870 89
all 13871
imp 13872 89
+ 7431 1
= 13874 5
imp 13875 89
all 13876
imp 13877 89
= 1405 5
imp 13879 89
all 13880
imp 13881 89
imp 13878 13882
imp 13873 13883
= 4343 17
imp 13885 89
all 13886
imp 13887 89
= 4343 5
imp 13889 89
all 13890
imp 13891 89
imp 108 13892
imp 13888 13893
all 13894
spec 125 11080 1724
spec 13895 3749 13896
spec 13884 70 13897
+ 146 51
+ 13899 1
= 13900 11801
imp 13901 89
all 13902
imp 13903 89
= 842 13899
imp 13905 89
all 13906
imp 13907 89
+ 1403 51
= 1405 13909
imp 13910 89
all 13911
imp 13912 89
+ 13909 1
= 13914 5
imp 13915 89
all 13916
imp 13917 89
imp 13918 13882
imp 13913 13919
+ 148 51
spec 13895 13921 13896
spec 13920 3749 13922
= 11080 13921
= 841 1
imp 13925 13882
spec 110 11080 1724
spec 13926 13921 13927
= 1 13899
= 13899 1
spec 11992 51 11993
= 13899 11727
refl 13921
law 13933
subst 13932 148 355 10497 13934
subst 13930 11307 11100 13931 13935
subst 13929 13921 11100 13936 13934
s 355
+ 6201 51
= 1 13939
= 13939 1
+ 6201 0
s 13942
= 13943 193
add0 355
law 13945
refl 11313
law 13947
subst 13944 11312 355 13946 13948
addS 355 0
law 13950
subst 13941 11313 13938 13949 13951
refl 11307
law 13953
subst 13940 11307 13938 13952 13954
= 841 193
refl 11080
law 13957
subst 13956 148 355 10497 13958
subst 13925 13938 11307 13955 13959
subst 13925 11307 11100 13931 13960
subst 13925 11100 13921 13937 13961
mp 13924 13928 13962
mp 13908 13923 13963
+ 146 17
+ 13965 1
= 13966 11801
imp 13967 89
all 13968
imp 13969 89
= 13900 13965
imp 13971 89
all 13972
imp 13973 89
+ 1403 112
= 13914 13975
imp 13976 89
all 13977
imp 13978 89
+ 13975 1
= 13980 5
imp 13981 89
all 13982
imp 13983 89
imp 13984 13918
imp 13979 13985
+ 4341 51
+ 13987 1
= 13988 17
imp 13989 89
all 13990
imp 13991 89
= 13988 5
imp 13993 89
all 13994
imp 13995 89
imp 108 13996
imp 13992 13997
all 13998
+ 148 5
spec 125 13921 1724
spec 13999 14000 14001
spec 13986 3749 14002
= 147 146
imp 14004 89
all 14005
imp 14006 89
+ 1403 1
= 14008 1403
imp 14009 89
all 14010
imp 14011 89
+ 1403 5
= 13914 14013
imp 14014 89
all 14015
imp 14016 89
imp 308 14017
imp 14012 14018
+ 4341 1
= 14020 4341
imp 14021 89
all 14022
imp 14023 89
+ 4341 17
+ 14025 1
+ 4341 5
= 14026 14027
imp 14028 89
all 14029
imp 14030 89
imp 108 14031
imp 14024 14032
all 14033
* 309 252
+ 14035 1
= 14036 112
imp 14037 89
all 14038
imp 14039 89
+ 14035 17
+ 14041 1
= 14042 135
imp 14043 89
all 14044
imp 14045 89
imp 108 14046
imp 14040 14047
all 14048
all 14049
spec 144 148 1724
spec 14050 148 14051
spec 14034 51 14052
spec 14019 5 14053
spec 92 148 1724
mp 14007 14054 14055
mp 387 14056 1724
mp 13974 14003 14057
= 14000 3749
= 13965 1
imp 14060 13984
spec 110 14000 1724
spec 14061 3749 14062
= 1 11801
subst 14064 3749 12124 12274 12272
+ 355 5
spec 11992 5 11993
= 13965 42
refl 14000
law 14069
subst 14068 148 355 10497 14070
subst 14060 14066 12124 14067 14071
subst 14060 12124 3749 14065 14072
mp 14059 14063 14073
mp 13970 14058 14074
mp 13904 13964 14075
mp 13869 13898 14076
= 13874 3682
imp 14078 89
all 14079
imp 14080 89
imp 121 14081
imp 3085 14082
* 748 17
+ 14084 1
= 14085 4441
imp 14086 89
all 14087
imp 14088 89
imp 108 14089
imp 3136 14090
all 14091
* 2312 17
+ 14093 1
= 14094 148
imp 14095 89
all 14096
imp 14097 89
imp 108 14098
imp 3185 14099
all 14100
all 14101
spec 157 329 1724
spec 14102 17 14103
spec 14092 5 14104
spec 14083 1 14105
mp 840 14106 1724
mp 108 14107 1724
mp 13865 14077 14108
intro 14109
intro 14110
intro 14111
gen 14112
gen 14113
gen 14114
gen 14115
mp 853 13860 14116
intro 14117
imp 783 308
all 14119
imp 833 14120
all 14121
imp 720 308
all 14123
ind 833
imp 354 721
spec 723 5 1724
spec 14126 1 14127
mp 720 14128 1724
subst 2785 1 51 14129 2855
spec 92 51 1724
subst 308 51 1 14130 14131
intro 14132
gen 14133
mp 14124 14125 14134
= 5 4430
imp 14136 89
imp 4885 14137
imp 14138 89
imp 14139 89
all 14140
imp 14141 89
imp 4826 14142
imp 4260 89
imp 4053 14144
all 14145
spec 808 17 1724
spec 14146 5 14147
spec 14143 1 14148
mp 783 14149 1724
mp 799 1724 1724
intro 14151
intro 14152
mp 801 1724 14153
intro 14154
dne 14155
subst 1834 5 798 14156 1862
spec 815 112 13345
imp 4885 308
spec 14159 1 1724
mp 797 1724 1724
intro 14161
intro 14162
mp 801 1724 14163
intro 14164
dne 14165
mp 797 14160 14166
mp 308 14158 14167
mp 945 14168 1724
subst 308 798 5 14157 14169
mp 387 1724 14170
intro 14171
gen 14172
mp 804 14150 14173
intro 14174
dne 14175
intro 14176
gen 14177
intro 14178
gen 14179
mp 14122 14135 14180
intro 14181
gen 14182
mp 836 14118 14183
intro 14184
+ 11260 1
= 14186 69
imp 14187 89
all 14188
imp 14189 89
= 304 11260
imp 14191 89
all 14192
imp 14193 89
= 14186 5
imp 14195 89
all 14196
imp 14197 89
imp 14198 308
imp 14194 14199
spec 1743 11260 1744
spec 14200 59 14201
= 51 11260
= 51 1
imp 14204 308
spec 110 51 1724
spec 14205 11260 14206
= 1 11260
refl 11260
law 14209
subst 14208 11260 51 11275 14210
mp 14203 14207 14211
mp 14194 14202 14212
= 14186 148
imp 14214 89
all 14215
imp 14216 89
imp 308 14217
imp 499 14218
= 8677 3682
imp 14220 89
all 14221
imp 14222 89
imp 108 14223
imp 945 14224
all 14225
spec 8692 5 8693
spec 14226 51 14227
spec 14219 1 14228
mp 387 14229 1724
mp 308 14230 1724
mp 14190 14213 14231
intro 14232
intro 14233
gen 14234
gen 14235
mp 817 14185 14236
intro 14237
imp 4891 89
= 112 3028
imp 14240 89
imp 4929 14241
imp 14242 89
imp 14243 89
all 14244
imp 14245 89
s 12335
= 7 14247
imp 14248 89
all 14249
imp 14250 89
* 1 14247
+ 14252 5
= 112 14253
imp 14254 89
all 14255
imp 14256 89
imp 14257 89
imp 14251 14258
imp 14259 89
imp 14260 89
all 14261
imp 6298 89
all 14263
imp 14264 89
all 14265
spec 746 5 1724
spec 14266 1 14267
spec 744 112 14268
= 127 4296
imp 14270 89
imp 5042 14271
imp 14272 89
imp 14273 89
all 14274
imp 14275 89
spec 14274 1 1724
= 127 225
imp 14278 89
all 14279
imp 14280 89
imp 14281 89
imp 223 14282
imp 14283 89
= 395 244
imp 14285 89
all 14286
imp 14287 89
imp 14288 89
imp 242 14289
imp 14290 89
= 395 519
imp 14292 89
all 14293
imp 14294 89
imp 14295 89
imp 518 14296
imp 14297 89
imp 14291 14298
imp 1445 14299
all 14300
all 14301
= 169 1450
imp 14303 89
all 14304
imp 14305 89
+ 1455 17
= 127 14307
imp 14308 89
all 14309
imp 14310 89
imp 14311 89
imp 14306 14312
imp 14313 89
imp 14314 89
imp 14302 14315
imp 14316 89
imp 14317 89
imp 14284 14318
imp 14319 89
imp 14320 89
all 14321
imp 14322 89
spec 4927 17 1724
= 217 6367
imp 14325 89
all 14326
imp 14327 89
+ 6372 51
= 112 14329
imp 14330 89
all 14331
imp 14332 89
imp 14333 89
imp 14328 14334
imp 14335 89
* 256 127
s 14337
= 403 14338
imp 14339 89
all 14340
imp 14341 89
* 1 14338
+ 14343 401
= 252 14344
imp 14345 89
all 14346
imp 14347 89
imp 14348 89
imp 14342 14349
imp 14350 89
imp 1208 14351
imp 510 14352
all 14353
all 14354
imp 14355 14261
imp 14356 89
imp 14357 89
imp 14336 14358
imp 14359 89
spec 14321 5 1724
mp 14336 1724 1724
= 330 2427
imp 14363 89
all 14364
imp 14365 89
* 1264 252
s 14367
= 514 14368
imp 14369 89
all 14370
imp 14371 89
* 1 14368
+ 14373 512
= 395 14374
imp 14375 89
all 14376
imp 14377 89
imp 14378 89
imp 14372 14379
imp 14380 89
imp 7115 14381
imp 14366 14382
* 256 395
s 14384
= 1512 14385
imp 14386 89
all 14387
imp 14388 89
* 1 14385
+ 14390 1510
= 309 14391
imp 14392 89
all 14393
imp 14394 89
imp 14395 89
imp 14389 14396
imp 14397 89
imp 1084 14398
imp 3090 14399
all 14400
spec 14401 5 1724
spec 14383 1 14402
= 2280 2312
imp 14404 89
all 14405
imp 14406 89
imp 7351 2618
imp 7623 14408
spec 7834 395 7835
spec 14409 748 14410
mp 510 14411 1724
spec 102 395 1724
mp 14407 14412 14413
mp 4264 14403 14414
mp 1208 14415 1724
intro 14416
intro 14417
gen 14418
gen 14419
mp 14355 1724 14420
mp 14260 14421 1724
intro 14422
mp 14357 14362 14423
intro 14424
mp 14360 14361 14425
intro 14426
mp 14323 14324 14427
intro 14428
mp 4929 1724 14429
* 4268 17
s 14431
= 693 14432
imp 14433 89
all 14434
imp 14435 89
* 1 14432
+ 14437 691
= 112 14438
imp 14439 89
all 14440
imp 14441 89
imp 14442 89
imp 14436 14443
imp 14444 89
= 563 14432
imp 14446 89
all 14447
imp 14448 89
+ 14437 127
= 112 14450
imp 14451 89
all 14452
imp 14453 89
imp 14454 89
imp 14449 14455
imp 14456 89
* 3054 112
s 14458
= 1557 14459
imp 14460 89
all 14461
imp 14462 89
* 1 14459
+ 14464 252
= 127 14465
imp 14466 89
all 14467
imp 14468 89
imp 14469 89
imp 14463 14470
imp 14471 89
= 7 14459
imp 14473 89
all 14474
imp 14475 89
+ 14464 5
= 127 14477
imp 14478 89
all 14479
imp 14480 89
imp 14481 89
imp 14476 14482
imp 14483 89
imp 14484 5053
imp 14472 14485
* 3097 127
s 14487
= 169 14488
imp 14489 89
all 14490
imp 14491 89
* 1 14488
+ 14493 17
= 252 14494
imp 14495 89
all 14496
imp 14497 89
imp 14498 89
imp 14492 14499
imp 14500 89
= 7 14488
imp 14502 89
all 14503
imp 14504 89
+ 14493 5
= 252 14506
imp 14507 89
all 14508
imp 14509 89
imp 14510 89
imp 14505 14511
imp 14512 89
imp 14513 104
imp 14501 14514
all 14515
imp 7115 104
imp 7103 14517
all 14518
all 14519
= 309 664
imp 14521 89
all 14522
imp 14523 89
imp 14524 89
imp 662 14525
imp 14526 89
= 309 676
imp 14528 89
all 14529
imp 14530 89
imp 14531 89
imp 675 14532
imp 14533 89
imp 14534 104
imp 14527 14535
all 14536
all 14537
all 14538
spec 689 17 1724
spec 14539 5 14540
spec 14520 420 14541
spec 14516 112 14542
spec 14486 3028 14543
mp 14457 14544 1724
= 1557 531
imp 14546 89
all 14547
imp 14548 89
= 1964 748
imp 14550 89
all 14551
imp 14552 89
* 748 112
s 14554
= 7 14555
imp 14556 89
all 14557
imp 14558 89
* 1 14555
+ 14560 5
= 127 14561
imp 14562 89
all 14563
imp 14564 89
imp 14565 89
imp 14559 14566
imp 14567 89
= 312 14459
imp 14569 89
all 14570
imp 14571 89
+ 14464 310
= 127 14573
imp 14574 89
all 14575
imp 14576 89
imp 14577 89
imp 14572 14578
imp 14579 89
imp 14568 14580
imp 14553 14581
imp 4264 14352
all 14583
spec 14584 127 1724
spec 14582 1 14585
spec 92 420 1724
mp 14549 14586 14587
mp 14260 14588 1724
mp 14445 14545 14589
mp 14240 14430 14590
intro 14591
mp 14243 14277 14592
intro 14593
mp 14276 1724 14594
intro 14595
gen 14596
mp 14262 14269 14597
intro 14598
dne 14599
intro 14600
mp 771 1724 1724
intro 14602
intro 14603
mp 773 1724 14604
intro 14605
dne 14606
mp 771 14601 14607
intro 14608
mp 755 1724 1724
intro 14610
intro 14611
mp 773 1724 14612
intro 14613
dne 14614
mp 755 14609 14615
intro 14616
mp 774 1724 1724
intro 14618
intro 14619
mp 776 1724 14620
intro 14621
dne 14622
mp 774 14617 14623
intro 14624
mp 776 1724 7005
intro 14626
dne 14627
mp 232 14625 14628
intro 14629
mp 777 14630 1724
mp 14246 1724 14631
intro 14632
gen 14633
mp 779 1724 14634
intro 14635
dne 14636
mp 14239 1724 14637
intro 14638
gen 14639
mp 782 1724 14640
intro 14641
dne 14642
intro 14643
gen 14644
gen 14645
gen 14646
mp 809 14238 14647
intro 14648
imp 651 89
all 14650
+ 1032 5
= 14652 17
imp 14653 89
all 14654
imp 14655 89
imp 14656 89
imp 675 14657
imp 14658 89
imp 14659 89
all 14660
imp 14661 89
* 193 5
spec 735 14663 1724
spec 14662 17 14664
imp 683 89
all 14666
imp 14667 89
spec 14666 1 1724
= 14652 252
imp 14670 89
all 14671
imp 14672 89
imp 14673 89
imp 675 14674
imp 14675 89
imp 14676 683
* 958 1
+ 14678 5
= 14679 395
imp 14680 89
all 14681
imp 14682 89
imp 14683 89
imp 6166 14684
imp 14685 89
imp 14686 6175
all 14687
= 644 309
imp 14689 89
all 14690
imp 14691 89
imp 14692 89
imp 242 14693
imp 14694 89
= 309 244
imp 14696 89
all 14697
imp 14698 89
imp 14699 89
imp 242 14700
imp 14701 89
imp 14695 14702
all 14703
all 14704
spec 740 112 1724
spec 14705 17 14706
spec 14688 5 14707
spec 14677 1 14708
mp 651 14709 1724
mp 251 14669 14710
intro 14711
mp 14668 1724 14712
intro 14713
gen 14714
mp 14651 14665 14715
intro 14716
dne 14717
gen 14718
gen 14719
gen 14720
mp 747 14649 14721
intro 14722
mp 242 1724 1724
intro 14724
intro 14725
mp 650 1724 14726
intro 14727
dne 14728
mp 242 1724 14729
mp 648 1724 1724
intro 14731
intro 14732
mp 650 1724 14733
intro 14734
dne 14735
spec 666 1 1724
= 252 1
+ 8546 17
= 14739 42
= 1032 663
spec 66 238 1724
spec 14741 1 14742
refl 644
law 14744
subst 14740 643 243 14743 14745
= 1 14739
subst 14747 644 127 1724 14745
subst 14738 644 244 14746 14748
mp 245 14737 14749
intro 14750
mp 668 1724 14751
intro 14752
gen 14753
mp 647 14736 14754
intro 14755
dne 14756
mp 248 14730 14757
intro 14758
intro 14759
gen 14760
gen 14761
gen 14762
gen 14763
mp 741 14723 14764
intro 14765
= 629 168
imp 14767 89
all 14768
imp 14769 89
imp 14770 89
imp 628 14771
imp 14772 89
imp 14773 89
all 14774
imp 14775 89
imp 734 14776
all 14777
= 7 168
imp 14779 89
all 14780
imp 14781 89
+ 12467 5
= 14783 0
imp 14784 89
all 14785
imp 14786 89
imp 14787 89
imp 14782 14788
imp 14789 89
imp 14790 89
all 14791
imp 14792 89
ind 734
+ 58 0
= 14795 0
imp 14796 89
all 14797
imp 14798 89
imp 14799 89
imp 483 14800
imp 14801 89
spec 14791 0 1724
* 193 0
+ 14804 0
= 14805 0
spec 14797 0 1724
* 6 0
+ 14808 0
= 14809 1
mul0 193
law 14811
add0 14804
law 14813
subst 14810 14804 0 14812 14814
mp 14806 14807 14815
intro 14816
mp 14799 13291 14817
intro 14818
mp 14802 14803 14819
intro 14820
mp 14793 14794 14821
+ 600 5
= 14823 329
imp 14824 89
all 14825
imp 14826 89
imp 14827 89
imp 10761 14828
imp 14829 89
imp 14830 89
all 14831
imp 14832 89
mp 728 1724 1724
intro 14834
intro 14835
mp 730 1724 14836
intro 14837
dne 14838
+ 11874 5
= 14840 420
imp 14841 89
all 14842
imp 14843 89
imp 14844 89
imp 10848 14845
imp 14846 89
imp 14847 89
all 14848
imp 14849 89
= 6 329
imp 14851 89
= 6406 420
imp 14853 89
all 14854
imp 14855 89
+ 600 168
= 14857 329
imp 14858 89
all 14859
imp 14860 89
imp 14861 89
imp 14856 14862
imp 14863 89
spec 14848 6 1724
imp 11697 89
= 1265 5
imp 14867 89
all 14868
imp 14869 89
imp 14866 14870
imp 2618 14871
spec 210 6 1724
spec 14872 329 14873
mp 7787 14874 1724
mp 14852 14875 1724
mp 14856 1724 14876
+ 616 6
= 14878 168
spec 14859 1 1724
+ 421 168
= 14881 1
s 629
+ 421 17
s 14884
= 14885 193
refl 14883
law 14887
subst 14886 629 17 1724 14888
addS 616 5
law 14890
subst 14882 14883 168 14889 14891
mp 14879 14880 14892
intro 14893
mp 14861 14877 14894
intro 14895
mp 14864 14865 14896
intro 14897
mp 14850 1724 14898
intro 14899
+ 600 0
= 14901 329
imp 14902 89
all 14903
imp 14904 89
imp 14905 89
imp 8666 14906
imp 14907 89
spec 14848 0 1724
spec 483 112 1724
mp 8666 1724 14910
* 329 193
+ 14912 0
= 14913 168
spec 14903 193 1724
* 420 6
+ 14916 0
= 14917 1
+ 616 329
+ 421 420
= 14920 1
+ 64 1
+ 64 168
= 14922 14923
= 1 420
subst 13350 6 329 1724 2014
refl 329
law 14927
subst 14925 329 6 14926 14928
+ 58 6
refl 14930
law 14931
subst 14924 6 329 14929 14932
subst 14921 14878 168 14892 14933
mulS 329 1
law 14935
add0 14912
law 14937
subst 14918 14912 14919 14936 14938
subst 14918 14919 168 14934 14939
mp 14914 14915 14940
intro 14941
mp 14905 14911 14942
intro 14943
mp 14908 14909 14944
intro 14945
mp 14850 1724 14946
intro 14947
mp 14852 14900 14948
intro 14949
dne 14950
mp 14850 1724 14951
intro 14952
gen 14953
mp 727 14839 14954
intro 14955
dne 14956
intro 14957
mp 628 1724 1724
intro 14959
intro 14960
mp 730 1724 14961
intro 14962
dne 14963
mp 628 14958 14964
mp 14833 1724 14965
intro 14966
gen 14967
mp 733 1724 14968
intro 14969
dne 14970
intro 14971
gen 14972
mp 14778 14822 14973
gen 14974
mp 736 14766 14975
intro 14976
= 5 51
= 17 51
= 563 6367
imp 14980 89
all 14981
imp 14982 89
+ 6372 127
= 112 14984
imp 14985 89
all 14986
imp 14987 89
imp 14988 89
imp 14983 14989
imp 14990 89
= 112 1
imp 6380 14992
imp 14991 14993
= 169 6329
imp 14995 89
all 14996
imp 14997 89
+ 6334 17
= 127 14999
imp 15000 89
all 15001
imp 15002 89
imp 15003 89
imp 14998 15004
imp 15005 89
= 7 6329
imp 15007 89
all 15008
imp 15009 89
+ 6334 5
= 127 15011
imp 15012 89
all 15013
imp 15014 89
imp 15015 89
imp 15010 15016
imp 15017 89
imp 15018 104
imp 15006 15019
all 15020
= 395 664
imp 15022 89
all 15023
imp 15024 89
imp 15025 89
imp 662 15026
imp 15027 89
= 395 676
imp 15029 89
all 15030
imp 15031 89
imp 15032 89
imp 675 15033
imp 15034 89
imp 15035 104
imp 15028 15036
all 15037
all 15038
all 15039
spec 689 5 1724
spec 15040 1 15041
spec 687 0 15042
spec 15021 17 15043
spec 14994 51 15044
mp 342 15045 1724
mp 232 15046 1724
intro 15047
mp 342 1724 1724
intro 15049
intro 15050
mp 710 1724 15051
intro 15052
dne 15053
mp 342 15048 15054
intro 15055
mp 709 1724 1724
intro 15057
intro 15058
mp 710 1724 15059
intro 15060
dne 15061
mp 709 15056 15062
intro 15063
mp 711 1724 1724
intro 15065
intro 15066
mp 713 1724 15067
intro 15068
dne 15069
mp 711 15064 15070
intro 15071
mp 713 1724 7005
intro 15073
dne 15074
mp 232 15072 15075
intro 15076
mp 714 15077 1724
mp 14979 1724 15078
intro 15079
gen 15080
mp 716 1724 15081
intro 15082
dne 15083
mp 14978 1724 15084
intro 15085
gen 15086
mp 719 1724 15087
intro 15088
dne 15089
intro 15090
gen 15091
gen 15092
mp 724 14977 15093
intro 15094
+ 1032 17
= 15096 252
imp 15097 89
all 15098
imp 15099 89
imp 15100 89
imp 662 15101
imp 15102 89
+ 8719 112
= 15104 395
imp 15105 89
all 15106
imp 15107 89
imp 15108 89
imp 8527 15109
imp 15110 89
= 7 7891
imp 15112 89
all 15113
imp 15114 89
+ 8719 5
= 15116 395
imp 15117 89
all 15118
imp 15119 89
imp 15120 89
imp 15115 15121
imp 15122 89
imp 15123 1955
imp 15111 15124
+ 8731 17
= 15126 309
imp 15127 89
all 15128
imp 15129 89
imp 15130 89
imp 7926 15131
imp 15132 89
= 7 7922
imp 15134 89
all 15135
imp 15136 89
+ 8731 5
= 15138 309
imp 15139 89
all 15140
imp 15141 89
imp 15142 89
imp 15137 15143
imp 15144 89
imp 15145 104
imp 15133 15146
all 15147
= 617 400
imp 15149 89
all 15150
imp 15151 89
imp 15152 89
imp 615 15153
imp 15154 89
= 629 400
imp 15156 89
all 15157
imp 15158 89
imp 15159 89
imp 628 15160
imp 15161 89
imp 15162 104
imp 15155 15163
all 15164
all 15165
spec 641 127 1724
spec 15166 237 15167
spec 15148 5 15168
spec 15125 1 15169
+ 7896 5
= 395 15171
imp 15172 89
all 15173
imp 15174 89
imp 15175 89
imp 15115 15176
imp 15177 89
imp 15178 15123
+ 8753 5
= 15180 309
imp 15181 89
all 15182
imp 15183 89
imp 15184 89
imp 1075 15185
imp 15186 89
imp 1084 15187
all 15188
= 400 244
imp 15190 89
all 15191
imp 15192 89
imp 15193 89
imp 242 15194
imp 15195 89
= 644 400
imp 15197 89
all 15198
imp 15199 89
imp 15200 89
imp 242 15201
imp 15202 89
imp 15196 15203
all 15204
all 15205
spec 655 127 1724
spec 15206 112 15207
spec 15189 17 15208
spec 15179 5 15209
mp 671 15210 1724
mp 15103 15170 15211
spec 15179 1 15209
mp 683 15213 1724
mp 14676 15212 15214
intro 15215
intro 15216
gen 15217
gen 15218
gen 15219
gen 15220
gen 15221
mp 690 15095 15222
intro 15223
mp 250 1724 14726
intro 15225
dne 15226
mp 242 1724 15227
spec 15098 1 1724
= 14739 1
subst 15230 244 127 8468 14746
mp 645 15229 15231
intro 15232
mp 15100 1724 15233
intro 15234
gen 15235
mp 247 8458 15236
intro 15237
dne 15238
mp 648 15228 15239
intro 15240
intro 15241
gen 15242
gen 15243
gen 15244
gen 15245
mp 656 15224 15246
intro 15247
imp 602 89
all 15249
= 598 14884
= 9099 4525
= 127 112
imp 15252 15253
= 4504 13
= 252 5
imp 15255 15256
all 15257
spec 46 112 1724
spec 15258 17 15259
spec 15254 421 15260
+ 12335 127
= 15262 1
= 395 1
+ 11874 112
+ 12335 112
= 15265 15266
= 330 531
imp 15268 89
all 15269
imp 15270 89
= 563 748
imp 15272 89
all 15273
imp 15274 89
+ 532 112
= 15276 395
+ 11874 127
= 15278 395
imp 15279 204
imp 15277 15280
imp 15275 15281
= 1557 2312
imp 15283 89
all 15284
imp 15285 89
+ 1449 127
= 15287 309
* 748 1
+ 15289 252
= 15290 309
imp 15291 204
imp 15288 15292
imp 15286 15293
all 15294
= 1964 2427
imp 15296 89
all 15297
imp 15298 89
+ 2313 252
= 15300 400
* 2312 1
+ 15302 17
= 15303 400
imp 15304 204
imp 15301 15305
imp 15299 15306
all 15307
all 15308
= 563 3086
imp 15310 89
all 15311
imp 15312 89
+ 2670 112
= 15314 511
* 2427 1
+ 15316 17
= 15317 511
imp 15318 204
imp 15315 15319
imp 15313 15320
all 15321
all 15322
all 15323
= 598 1509
= 601 1509
imp 15326 204
imp 15325 15327
imp 597 15328
all 15329
all 15330
all 15331
all 15332
spec 610 252 1724
spec 15333 127 15334
spec 15324 17 15335
spec 15309 112 15336
spec 15295 1 15337
spec 15282 5 15338
mp 15271 15339 1724
mp 602 15340 1724
mp 599 15341 1724
mp 108 2061 15342
= 1557 748
imp 15344 89
all 15345
imp 15346 89
= 15262 395
= 15265 395
imp 15349 451
imp 15348 15350
imp 15347 15351
= 1964 2312
imp 15353 89
all 15354
imp 15355 89
+ 1449 252
= 15357 309
+ 15289 127
= 15359 309
imp 15360 204
imp 15358 15361
imp 15356 15362
all 15363
= 2344 2427
imp 15365 89
all 15366
imp 15367 89
+ 2313 395
= 15369 400
imp 15370 15305
imp 15368 15371
all 15372
all 15373
spec 15324 112 15335
spec 15374 17 15375
spec 15364 5 15376
spec 15352 1 15377
mp 597 15378 1724
mp 599 15379 1724
mp 602 15380 1724
mp 204 15343 15381
subst 1834 5 1 15382 1862
subst 2785 1 5 15383 2855
refl 14884
law 15385
subst 15267 5 1 15384 15386
= 1 15276
refl 601
law 15389
subst 15388 601 252 1724 15390
subst 15264 601 14884 15387 15391
subst 15263 252 14884 15392 1724
mp 15251 15261 15393
mp 5052 1724 15394
intro 15395
gen 15396
mp 15250 1724 15397
intro 15398
dne 15399
mp 37 1724 15400
intro 15401
gen 15402
mp 620 1724 15403
intro 15404
dne 15405
intro 15406
mp 633 1724 1724
intro 15408
intro 15409
mp 635 1724 15410
intro 15411
dne 15412
mp 633 15407 15413
intro 15414
mp 635 1724 14961
intro 15416
dne 15417
mp 628 15415 15418
intro 15419
mp 636 15420 1724
intro 15421
mp 621 1724 1724
intro 15423
intro 15424
mp 623 1724 15425
intro 15426
dne 15427
mp 621 15422 15428
intro 15429
mp 615 1724 1724
intro 15431
intro 15432
mp 623 1724 15433
intro 15434
dne 15435
mp 615 15430 15436
intro 15437
mp 624 15438 1724
intro 15439
intro 15440
gen 15441
gen 15442
gen 15443
gen 15444
mp 642 15248 15445
intro 15446
s 15262
+ 15448 1
= 15449 15262
imp 15450 89
all 15451
imp 15452 89
spec 181 598 1724
+ 15276 1
= 15455 15262
imp 15456 89
all 15457
imp 15458 89
= 15449 15276
imp 15460 89
all 15461
imp 15462 89
+ 14554 252
s 15464
+ 15465 1
+ 14084 127
= 15466 15467
imp 15468 89
all 15469
imp 15470 89
+ 15467 1
= 15472 5
imp 15473 89
all 15474
imp 15475 89
= 15466 5
imp 15477 89
all 15478
imp 15479 89
imp 15476 15480
imp 15471 15481
* 2312 127
+ 15483 395
s 15484
+ 15485 1
= 15486 17
imp 15487 89
all 15488
imp 15489 89
= 15486 5
imp 15491 89
all 15492
imp 15493 89
imp 108 15494
imp 15490 15495
all 15496
s 598
spec 125 15498 1724
spec 15497 601 15499
spec 15482 598 15500
+ 12335 531
+ 15502 1
= 15503 15276
imp 15504 89
all 15505
imp 15506 89
= 15449 15502
imp 15508 89
all 15509
imp 15510 89
+ 14554 748
= 15466 15512
imp 15513 89
all 15514
imp 15515 89
+ 15512 1
= 15517 5
imp 15518 89
all 15519
imp 15520 89
imp 15521 15480
imp 15516 15522
spec 15497 14920 15499
spec 15523 601 15524
+ 12335 420
+ 15526 1
= 15527 15502
imp 15528 89
all 15529
imp 15530 89
= 15449 15526
imp 15532 89
all 15533
imp 15534 89
+ 14554 531
= 15466 15536
imp 15537 89
all 15538
imp 15539 89
+ 15536 1
= 15541 5
imp 15542 89
all 15543
imp 15544 89
imp 15545 15480
imp 15540 15546
+ 421 329
spec 15497 15548 15499
spec 15547 14920 15549
= 15498 15548
= 15448 1
imp 15552 15480
spec 110 15498 1724
spec 15553 15548 15554
= 1 15526
addS 421 112
law 15557
refl 15548
law 15559
subst 15556 15548 15498 15558 15560
mp 15551 15555 15561
mp 15535 15550 15562
+ 12335 1
= 15564 12335
imp 15565 89
all 15566
imp 15567 89
+ 14554 1
= 15569 14554
imp 15570 89
all 15571
imp 15572 89
+ 14554 5
= 15541 15574
imp 15575 89
all 15576
imp 15577 89
imp 2180 15578
imp 15573 15579
+ 15483 1
= 15581 15483
imp 15582 89
all 15583
imp 15584 89
+ 15483 17
+ 15586 1
+ 15483 5
= 15587 15588
imp 15589 89
all 15590
imp 15591 89
imp 108 15592
imp 15585 15593
all 15594
+ 6866 1
= 15596 112
imp 15597 89
all 15598
imp 15599 89
+ 6866 17
+ 15601 1
= 15602 135
imp 15603 89
all 15604
imp 15605 89
imp 108 15606
imp 15600 15607
all 15608
all 15609
spec 144 421 1724
spec 15610 421 15611
spec 15595 329 15612
spec 15580 420 15613
spec 92 421 1724
mp 15568 15614 15615
mp 597 15616 1724
mp 15531 15563 15617
mp 15511 15525 15618
+ 532 1
= 15620 15276
imp 15621 89
all 15622
imp 15623 89
= 15503 532
imp 15625 89
all 15626
imp 15627 89
= 15517 14084
imp 15629 89
all 15630
imp 15631 89
= 14085 5
imp 15633 89
all 15634
imp 15635 89
imp 15636 15521
imp 15632 15637
+ 15483 2312
+ 15639 1
= 15640 17
imp 15641 89
all 15642
imp 15643 89
= 15640 5
imp 15645 89
all 15646
imp 15647 89
imp 108 15648
imp 15644 15649
all 15650
spec 125 14920 1724
spec 15651 600 15652
spec 15638 601 15653
* 531 168
+ 15655 1
= 15656 532
imp 15657 89
all 15658
imp 15659 89
= 15503 15655
imp 15661 89
all 15662
imp 15663 89
* 748 329
= 15517 15665
imp 15666 89
all 15667
imp 15668 89
+ 15665 1
= 15670 5
imp 15671 89
all 15672
imp 15673 89
imp 15674 15521
imp 15669 15675
spec 15651 14916 15652
spec 15676 600 15677
= 14920 14916
= 15502 1
imp 15680 15521
spec 110 14920 1724
spec 15681 14916 15682
= 1 15655
mulS 420 5
law 15685
refl 14916
law 15687
subst 15684 14916 14920 15686 15688
mp 15679 15683 15689
mp 15664 15678 15690
= 15670 1449
imp 15692 89
all 15693
imp 15694 89
imp 2618 15695
imp 14553 15696
= 2344 2312
imp 15698 89
all 15699
imp 15700 89
= 14094 2313
imp 15702 89
all 15703
imp 15704 89
imp 108 15705
imp 15701 15706
all 15707
= 2428 112
imp 15709 89
all 15710
imp 15711 89
* 2427 17
+ 15713 1
= 15714 148
imp 15715 89
all 15716
imp 15717 89
imp 108 15718
imp 15712 15719
all 15720
all 15721
spec 157 420 1724
spec 15722 420 15723
spec 15708 6 15724
spec 15697 1 15725
mp 14549 15726 14587
mp 186 15727 1724
mp 15660 15691 15728
mp 15628 15654 15729
= 601 601
spec 15622 17 1724
mp 15731 15732 15390
intro 15733
mp 15624 15730 15734
mp 15507 15619 15735
mp 15463 15501 15736
= 601 598
= 15276 1
imp 15739 15476
spec 110 601 1724
spec 15740 598 15741
= 1 15262
refl 598
law 15744
subst 15743 598 252 1724 15745
subst 15739 252 598 15746 1724
mp 15738 15742 15747
mp 15459 15737 15748
mp 15453 15454 15749
intro 15750
imp 204 89
spec 486 1 1724
spec 485 5 15753
mp 15752 15754 1724
mp 186 15751 15755
intro 15756
dne 15757
intro 15758
intro 15759
intro 15760
gen 15761
gen 15762
gen 15763
gen 15764
gen 15765
gen 15766
mp 611 15447 15767
intro 15768
imp 2772 1253
imp 1500 15770
spec 5461 112 5462
spec 15771 51 15772
mp 495 15773 1724
mp 503 15774 1724
mp 1653 5456 15775
intro 15776
dne 15777
intro 15778
mp 504 1724 15779
= 113 0
imp 15781 89
all 15782
imp 15783 89
imp 1117 308
imp 945 15785
spec 1743 17 1744
spec 15786 0 15787
mp 499 15788 1724
imp 14992 1117
spec 110 17 1724
spec 15790 0 15791
mp 505 15792 1724
mp 15784 15789 15793
mp 1302 1734 15794
intro 15795
dne 15796
intro 15797
mp 506 1724 15798
spec 574 1 1724
mp 456 7852 1724
intro 15801
mp 459 6081 15802
intro 15803
mp 462 15800 15804
intro 15805
intro 15806
intro 15807
mp 578 15799 15808
intro 15809
mp 581 15780 15810
intro 15811
intro 15812
intro 15813
intro 15814
intro 15815
intro 15816
gen 15817
gen 15818
gen 15819
gen 15820
mp 593 15769 15821
intro 15822
mp 186 1724 15755
intro 15824
dne 15825
intro 15826
gen 15827
gen 15828
mp 491 15823 15829
intro 15830
imp 2785 89
spec 209 5 10966
imp 912 451
spec 206 5 1724
spec 15834 1 15835
mp 200 15836 1724
mp 204 15833 15837
spec 13480 1 13481
subst 2785 1 5 1724 2855
mp 104 15839 15840
mp 108 1724 15841
intro 15842
mp 15832 15838 15843
intro 15844
gen 15845
gen 15846
mp 487 15831 15847
intro 15848
imp 97 483
spec 175 0 1724
spec 15850 1 15851
mp 97 15852 1731
gen 15853
mp 484 15849 15854
intro 15855
mp 470 1724 1724
intro 15857
intro 15858
mp 472 1724 15859
intro 15860
dne 15861
mp 467 1724 1724
intro 15863
intro 15864
mp 469 15862 15865
intro 15866
dne 15867
mp 383 15868 1724
mp 387 15869 1724
intro 15870
intro 15871
intro 15872
gen 15873
gen 15874
gen 15875
mp 479 15856 15876
intro 15877
imp 709 276
imp 15879 89
imp 15880 89
imp 232 15881
imp 15882 89
imp 15883 89
all 15884
imp 15885 89
imp 15886 89
all 15887
imp 15888 89
= 7 6366
imp 15890 89
all 15891
imp 15892 89
imp 15893 89
imp 308 15894
imp 15895 89
imp 15896 89
imp 15889 15897
imp 15898 89
spec 366 51 1724
spec 287 5 1724
mp 15889 1724 15901
= 1 6366
refl 218
law 15904
subst 15903 218 5 10556 15905
subst 186 5 218 15906 1724
mp 15893 7742 15907
intro 15908
mp 15896 15902 15909
intro 15910
mp 15899 15900 15911
intro 15912
intro 15913
intro 15914
mp 370 2040 15915
intro 15916
mp 373 5455 15917
intro 15918
intro 15919
gen 15920
gen 15921
mp 379 15878 15922
intro 15923
= 51 225
imp 15925 89
all 15926
imp 15927 89
imp 15928 89
imp 223 15929
imp 15930 89
= 51 244
imp 15932 89
all 15933
imp 15934 89
imp 15935 89
imp 242 15936
imp 15937 89
s 452
+ 15939 1
= 15940 258
imp 15941 89
all 15942
imp 15943 89
+ 263 452
= 51 15945
imp 15946 89
all 15947
imp 15948 89
imp 15949 89
imp 15944 15950
imp 15951 89
imp 15938 15952
imp 236 15953
all 15954
all 15955
imp 15931 89
imp 15956 15957
imp 15958 89
imp 15959 89
imp 15931 15960
imp 15961 89
imp 15962 89
all 15963
imp 15964 89
spec 285 51 1724
s 11260
= 217 15967
imp 15968 89
all 15969
imp 15970 89
* 1 15967
+ 15972 51
= 51 15973
imp 15974 89
all 15975
imp 15976 89
imp 15977 89
imp 15971 15978
imp 15979 89
* 168 51
s 15981
= 7 15982
imp 15983 89
all 15984
imp 15985 89
* 1 15982
+ 15987 5
= 51 15988
imp 15989 89
all 15990
imp 15991 89
imp 15992 89
imp 15986 15993
imp 15994 89
+ 13938 1
* 256 51
s 15997
= 15996 15998
imp 15999 89
all 16000
imp 16001 89
* 1 15998
+ 16003 355
= 51 16004
imp 16005 89
all 16006
imp 16007 89
imp 16008 89
imp 16002 16009
imp 16010 89
imp 15995 16011
imp 236 16012
all 16013
all 16014
imp 15980 89
imp 16015 16016
imp 16017 89
imp 16018 89
imp 15980 16019
imp 16020 89
spec 15963 51 1724
+ 216 0
= 16023 15967
spec 15969 0 1724
= 16023 1
+ 51 51
= 1 15967
= 15967 1
= 1 16027
= 16027 1
+ 51 0
s 16032
= 16033 193
add0 51
law 16035
refl 16033
law 16037
subst 16034 16032 51 16036 16038
addS 51 0
law 16040
subst 16031 16033 216 16039 16041
refl 16027
law 16043
subst 16030 16027 216 16042 16044
= 15967 193
refl 15967
law 16047
subst 16046 11260 51 11275 16048
subst 16029 216 16027 16045 16049
subst 16028 15967 16027 16050 16048
+ 16027 0
add0 16027
law 16053
= 16023 11732
refl 16023
law 16056
subst 16055 216 16027 16045 16057
subst 16026 16052 16027 16054 16058
subst 16026 16027 15967 16051 16059
mp 16024 16025 16060
intro 16061
mp 15971 1724 16062
* 0 15967
+ 16064 51
= 51 16065
spec 15975 0 1724
= 1 16065
= 16065 1
+ 0 51
spec 3 51 1724
= 16065 11727
= 16064 1
* 0 16027
spec 49 16027 1724
= 16064 48
refl 16064
law 16077
subst 16076 15967 16027 16050 16078
subst 16073 16074 0 16075 16079
refl 16065
law 16081
subst 16072 16064 0 16080 16082
subst 16069 16070 51 16071 16083
subst 16068 16065 51 16084 16082
mp 16066 16067 16085
intro 16086
mp 15977 16063 16087
intro 16088
mp 15980 1724 16089
mp 16015 1724 7847
mp 15980 16091 16089
intro 16092
mp 16018 16090 16093
intro 16094
mp 16021 16022 16095
intro 16096
mp 15965 15966 16097
intro 16098
gen 16099
mp 288 15924 16100
intro 16101
spec 7834 1 7835
spec 10738 5 16103
spec 6689 1 6690
mp 108 16105 1724
mp 187 16106 1724
mp 186 16104 16107
mp 204 16108 1724
mp 7824 7825 16109
intro 16110
dne 16111
intro 16112
intro 16113
gen 16114
gen 16115
mp 215 16102 16116
intro 16117
spec 838 1 1724
+ 420 5
= 16120 1
= 1 133
refl 135
law 16123
subst 16122 135 17 1724 16124
subst 1852 17 135 16125 1854
= 16120 128
+ 51 4525
+ 112 193
+ 127 6
= 1 16130
= 16130 1
+ 127 9311
= 16133 1
+ 51 4578
= 16135 304
spec 9541 1 9542
refl 4557
law 16138
subst 16136 113 4525 16137 16139
+ 127 304
+ 51 128
= 16141 16142
spec 9553 51 9554
spec 16143 1 16144
subst 16134 4557 16128 16140 16145
= 16130 128
refl 16129
law 16148
subst 16147 193 304 11746 16149
subst 16132 4556 16128 16146 16150
subst 16131 16129 16128 16151 16149
+ 4498 1
+ 4554 5
= 16154 1
+ 4554 1
= 16156 16142
spec 11135 112 11136
spec 16157 1 16158
subst 16155 4557 16128 16140 16159
= 16120 13
refl 330
law 16162
subst 16161 329 4498 10143 16163
subst 16121 16153 16128 16160 16164
subst 16121 16128 16129 16152 16165
subst 16127 193 5 5367 16166
subst 16121 135 17 16126 16167
mp 1579 16119 16168
intro 16169
mp 840 1724 16170
intro 16171
gen 16172
mp 196 5339 16173
intro 16174
dne 16175
mp 1582 1724 16176
intro 16177
= 112 113
subst 16179 0 1 3585 4249
subst 14992 25 5 1724 16180
mp 37 1724 16181
intro 16182
dne 16183
mp 1582 1724 16184
intro 16185
mp 192 16178 16186
intro 16187
dne 16188
mp 1582 1724 16189
intro 16190
gen 16191
mp 107 1724 16192
intro 16193
dne 16194
intro 16195
intro 16196
gen 16197
gen 16198
mp 211 16118 16199
intro 16200
= 8 168
imp 16202 89
all 16203
imp 16204 89
imp 488 16205
all 16206
imp 206 16207
all 16208
imp 97 89
imp 16210 1306
all 16211
ind 206
mp 97 1724 1731
intro 16214
dne 16215
intro 16216
gen 16217
mp 16212 16213 16218
= 25 329
imp 16220 89
all 16221
imp 16222 89
spec 175 1 1724
spec 174 17 16224
imp 5394 562
spec 16226 1 1724
= 563 6
imp 16228 89
all 16229
imp 16230 89
imp 1117 16231
spec 175 17 1724
spec 16232 1 16233
mp 121 16234 1724
subst 1586 193 5 5367 16235
mp 1582 1724 16236
intro 16237
mp 912 16227 16238
mp 451 16225 16239
subst 5642 193 5 5367 16240
mp 16223 1724 16241
intro 16242
gen 16243
mp 196 5339 16244
intro 16245
dne 16246
mp 16205 1724 16247
intro 16248
spec 97 6 1724
subst 1263 0 1 3585 16250
mp 16205 1724 16251
intro 16252
mp 192 16249 16253
intro 16254
dne 16255
intro 16256
gen 16257
intro 16258
gen 16259
mp 16209 16219 16260
mp 207 16201 16261
intro 16262
imp 1883 89
imp 1885 89
all 16265
imp 16266 89
imp 16264 16267
imp 198 16268
all 16269
imp 297 89
imp 2031 89
all 16272
imp 16273 89
imp 16271 16274
ind 198
mp 297 1724 1799
intro 16277
dne 16278
intro 16279
mp 16275 16276 16280
= 193 193
spec 16265 1 1724
refl 193
law 16284
mp 16282 16283 16285
intro 16286
intro 16287
intro 16288
gen 16289
mp 16270 16281 16290
mp 199 16263 16291
intro 16292
mp 186 16104 1724
spec 110 1 1724
spec 109 5 16295
subst 1834 5 1 1724 1862
mp 2785 16296 16297
mp 204 16294 16298
mp 7824 7825 16299
intro 16300
intro 16301
gen 16302
gen 16303
mp 190 16293 16304
intro 16305
nz 1
law 16307
+ 5 193
= 16309 11702
+ 1 6
= 16311 11732
imp 16312 1254
+ 1 168
= 16314 13
= 168 5
imp 16315 16316
all 16317
spec 46 193 1724
spec 16318 0 16319
spec 16313 5 16320
+ 17 6
= 16322 1
= 1 4242
refl 11702
law 16325
subst 16324 11702 5 11706 16326
subst 11682 5 11702 16327 1724
+ 17 9311
= 16329 1
+ 17 304
= 16331 11691
spec 9395 51 9396
spec 16332 1 16333
subst 16330 10598 11679 11689 16334
= 16322 25
refl 16309
law 16337
subst 16336 193 304 11746 16338
subst 16323 10597 11679 16335 16339
subst 16323 11679 7 11721 16340
subst 16323 7 11702 16328 16341
mp 16310 16321 16342
mp 1883 16308 16343
mp 89 1724 16344
intro 16345
gen 16346
mp 179 1724 16347
intro 16348
dne 16349
intro 16350
gen 16351
mp 182 16306 16352
intro 16353
spec 13589 1 1724
+ 329 5
= 16356 193
= 1 135
refl 25
law 16359
subst 16358 25 5 1724 16360
subst 1834 5 25 16361 1862
= 16356 1
+ 51 42
s 25
s 135
= 1 16366
= 16366 1
+ 42 51
+ 5 112
+ 16370 51
= 16371 1
+ 1 4496
spec 10599 17 10601
+ 1 4524
+ 5 4529
= 16376 8
refl 16375
law 16378
subst 16377 4524 4496 4528 16379
+ 16370 1
= 16381 9393
spec 22 17 9095
spec 16382 51 16383
subst 16372 16375 16373 16380 16384
subst 16372 16373 16364 16374 16385
s 42
= 1 16371
+ 42 0
s 16389
+ 16370 0
s 16391
= 16392 193
add0 42
law 16394
refl 16390
law 16396
subst 16393 16389 42 16395 16397
addS 42 0
law 16399
subst 16372 16390 16387 16398 16400
refl 16369
law 16402
subst 16388 16369 16387 16401 16403
= 16366 193
spec 4526 1 4527
refl 16365
law 16407
subst 16405 25 42 16406 16408
subst 16368 16387 16369 16404 16409
subst 16368 16369 16364 16386 16410
subst 16367 16365 16364 16411 16408
+ 4498 5
= 16413 1
+ 51 135
= 16415 304
refl 11691
law 16417
subst 16416 25 42 16406 16418
= 16153 4557
spec 11135 17 11136
spec 16420 1 16421
subst 16414 11691 16364 16419 16422
= 16356 13
refl 169
law 16425
subst 16424 168 4496 4544 16426
subst 16363 11690 16364 16423 16427
subst 16363 16364 16365 16412 16428
subst 16357 25 5 16362 16429
mp 170 16355 16430
intro 16431
mp 13591 1724 16432
intro 16433
gen 16434
mp 107 1724 16435
intro 16436
dne 16437
intro 16438
gen 16439
gen 16440
mp 176 16354 16441
intro 16442
spec 130 1 1724
+ 113 5
= 16445 18
= 4579 113
= 4578 112
imp 16447 16448
= 7267 8
= 7266 5
imp 16450 16451
all 16452
spec 40 113 1724
spec 16453 17 16454
spec 16449 5 16455
+ 4578 17
= 16457 1
+ 1 16370
+ 133 5
= 1 16460
= 16460 1
+ 4491 5
= 16463 1
+ 5 4525
spec 32 112 9411
+ 17 4578
= 16467 25
refl 9393
law 16469
subst 16468 113 4525 16137 16470
+ 4491 1
+ 17 128
= 16472 16473
spec 9053 112 9054
spec 16474 1 16475
subst 16464 9393 16465 16471 16476
subst 16464 16465 16459 16466 16477
= 16460 13
spec 9541 5 9542
refl 159
law 16481
subst 16479 135 16370 16480 16482
subst 16462 16381 16459 16478 16483
subst 16461 159 16459 16484 16482
+ 4525 5
+ 5 127
+ 16487 17
= 16488 1
+ 1 135
+ 5 133
= 16491 8
refl 16490
law 16493
subst 16492 135 16370 16480 16494
+ 16487 1
= 16496 4560
spec 22 112 9095
spec 16497 5 16498
subst 16489 16490 16459 16495 16499
= 16457 42
refl 16445
law 16502
subst 16501 113 4525 16137 16503
subst 16458 16486 16459 16500 16504
subst 16458 16459 159 16485 16505
subst 16458 159 18 1724 16506
mp 16446 16456 16507
mp 114 16444 16508
intro 16509
mp 132 1724 16510
intro 16511
gen 16512
mp 162 1724 16513
intro 16514
dne 16515
intro 16516
gen 16517
gen 16518
gen 16519
mp 167 16443 16520
intro 16521
= 14008 146
imp 16523 89
all 16524
imp 16525 89
= 14020 1403
imp 16527 89
all 16528
imp 16529 89
+ 355 3607
+ 1403 16531
= 16532 146
spec 16528 16531 1724
+ 6201 64
+ 4341 16535
= 16536 798
= 1 8941
refl 1037
law 16539
subst 16538 1037 127 1724 16540
subst 8465 127 1037 16541 8467
* 8941 5
+ 6201 16543
+ 4341 16544
* 8941 1
= 16545 16546
= 1 4578
refl 113
law 16549
subst 16548 113 17 1724 16550
subst 1852 17 113 16551 1854
= 16545 1
+ 355 1219
+ 3028 16554
+ 64 16555
* 1037 113
* 8941 4578
= 1 16558
= 16558 1
+ 5 252
* 16561 4525
+ 17 395
* 16563 16487
= 16564 1
+ 64 355
+ 3028 1219
+ 16566 16567
+ 1307 6201
+ 691 6109
+ 16569 16570
= 16571 1
+ 355 16567
+ 64 16573
+ 6201 16570
+ 1307 16575
= 16576 9806
+ 6201 3004
+ 691 11120
= 16578 16579
spec 12154 3028 12155
spec 16580 1219 16581
refl 16574
law 16583
subst 16577 16573 16555 16582 16584
+ 16569 1
+ 1307 11120
= 16586 16587
spec 9916 355 9917
spec 16588 16567 16589
subst 16572 16574 16556 16585 16590
* 5 4525
* 252 4525
+ 16592 16593
* 17 16487
* 395 16487
+ 16595 16596
= 16597 1
+ 16566 16593
+ 16569 16596
= 16600 16586
= 16596 1
+ 3612 1403
+ 9618 4341
= 16604 1
+ 3028 1403
+ 691 4341
= 16607 3004
spec 9625 112 9626
refl 16606
law 16610
subst 16608 1403 1219 16609 16611
+ 1 4341
= 16604 16613
refl 16603
law 16615
subst 16614 3612 3028 9627 16616
subst 16605 16606 16567 16612 16617
* 395 8
+ 9618 9624
= 16619 16620
* 309 8
* 309 5
+ 16623 12298
= 16622 16624
all 16625
spec 74 252 1724
spec 16626 1 16627
spec 16621 112 16628
subst 16602 16603 16567 16618 16629
refl 16599
law 16631
subst 16601 16593 16567 16630 16632
+ 1 16596
= 16597 16634
= 16595 1
+ 59 355
+ 69 6201
= 16638 11991
refl 16637
law 16640
subst 16639 59 64 11180 16641
spec 9164 1 9165
spec 72 112 16643
subst 16636 16637 16566 16642 16644
refl 16594
law 16646
subst 16635 16592 16566 16645 16647
subst 16598 16599 16568 16633 16648
* 16563 1
+ 70 9624
= 16650 16651
* 135 1
+ 882 59
= 16653 16654
all 16655
spec 80 5 1724
spec 16656 252 16657
spec 16652 4525 16658
subst 16565 16594 16568 16649 16659
subst 16565 16568 16556 16591 16660
* 16561 113
* 16563 4578
= 16663 16650
refl 16662
law 16665
subst 16664 113 4525 16137 16666
* 1 4578
= 16558 16668
spec 9256 5 9257
refl 16557
law 16671
subst 16669 1037 16561 16670 16672
subst 16560 16662 16562 16667 16673
subst 16560 16562 16556 16661 16674
subst 16559 16557 16556 16675 16672
+ 3028 355
+ 64 16677
+ 1219 16678
+ 691 6201
+ 1307 16680
+ 6109 16681
= 16682 1
+ 1219 16677
+ 64 16684
+ 6109 16680
+ 1307 16686
= 16687 9806
= 16686 1
+ 1219 355
+ 3028 16690
+ 6109 6201
+ 691 16692
= 16693 3004
+ 6109 1
+ 1 6109
= 16695 16696
spec 15 1219 1724
spec 16697 355 16698
refl 16691
law 16700
subst 16694 16690 16554 16699 16701
+ 6109 3004
+ 691 16695
= 16703 16704
+ 6136 8
+ 6136 1
+ 5 16707
= 16706 16708
all 16709
spec 34 1219 1724
spec 16710 3028 16711
spec 16705 355 16712
subst 16689 16691 16555 16702 16713
refl 16685
law 16715
subst 16688 16684 16555 16714 16716
+ 6109 9806
+ 1307 16695
= 16718 16719
spec 16710 64 16711
spec 16720 16677 16721
subst 16683 16685 16556 16717 16722
* 1037 1
+ 355 16724
+ 1219 16725
+ 6109 16544
= 16727 16695
= 16544 1
+ 64 3028
+ 355 16730
+ 1307 691
+ 6201 16732
= 16733 1
+ 355 3028
+ 64 16735
+ 6201 691
+ 1307 16737
= 16738 9806
spec 11992 3028 11993
refl 16736
law 16741
subst 16739 16735 16677 16740 16742
+ 6201 9806
= 16744 16587
spec 12154 64 12155
spec 16745 3028 16746
subst 16734 16736 16678 16743 16747
= 16544 11120
= 16543 1
* 16561 1
* 16563 5
= 16752 1
+ 59 3612
+ 69 9618
= 16755 1
+ 64 3612
+ 1307 9618
= 16758 9806
refl 16757
law 16760
subst 16759 3612 3028 9627 16761
= 16755 9631
refl 16754
law 16764
subst 16763 59 64 11180 16765
subst 16756 16757 16730 16762 16766
spec 16652 1 16658
subst 16753 16754 16730 16767 16768
= 16543 64
refl 16724
law 16771
subst 16770 1037 16561 16670 16772
subst 16750 16751 16730 16769 16773
refl 16725
law 16775
subst 16749 16724 16730 16774 16776
subst 16729 16731 16678 16748 16777
refl 16726
law 16779
subst 16728 16725 16678 16778 16780
+ 1 16544
= 16545 16782
+ 1403 16725
refl 16784
law 16785
subst 16783 1403 1219 16609 16786
subst 16553 16726 16679 16781 16787
subst 16553 16679 16556 16723 16788
subst 16553 16556 16557 16676 16789
subst 16547 113 17 16552 16790
subst 16537 1037 127 16542 16791
mp 16533 16534 16792
intro 16793
mp 16530 1724 16794
intro 16795
gen 16796
mp 116 1724 16797
intro 16798
dne 16799
mp 16526 1724 16800
intro 16801
gen 16802
mp 131 1724 16803
intro 16804
dne 16805
intro 16806
intro 16807
gen 16808
gen 16809
gen 16810
gen 16811
mp 158 16522 16812
intro 16813
+ 4488 1
= 16815 133
imp 16816 89
all 16817
imp 16818 89
+ 1406 1
= 16820 4488
imp 16821 89
all 16822
imp 16823 89
+ 4488 8
= 16825 133
spec 16822 8 1724
+ 1406 18
= 16828 4525
+ 8941 1
= 16828 16830
= 16828 1
+ 5 4551
+ 1 16833
+ 1037 113
+ 8941 4578
= 1 16836
= 16836 1
+ 16561 4525
+ 16563 16487
= 16840 1
+ 1 4551
+ 5 16842
spec 32 4551 9411
+ 252 4525
+ 5 16845
+ 395 16487
+ 17 16847
= 16848 25
= 16847 1
+ 1 4488
+ 5 1406
= 16852 8
spec 9256 112 9257
refl 16851
law 16855
subst 16853 4488 4551 16854 16856
+ 309 8
+ 5 2280
= 16858 16859
all 16860
spec 34 252 1724
spec 16861 1 16862
spec 4516 112 16863
subst 16850 16851 16842 16857 16864
refl 16846
law 16866
subst 16849 16845 16842 16865 16867
+ 16563 1
+ 17 2100
= 16869 16870
spec 9053 252 9054
spec 16871 4525 16872
subst 16841 16846 16843 16868 16873
subst 16841 16843 16834 16844 16874
+ 16561 113
+ 16563 4578
= 16877 16869
refl 16876
law 16879
subst 16878 113 4525 16137 16880
+ 1 4578
= 16836 16882
refl 16835
law 16884
subst 16883 1037 16561 16670 16885
subst 16838 16876 16839 16881 16886
subst 16838 16839 16834 16875 16887
subst 16837 16835 16834 16888 16885
+ 4551 13
+ 127 395
+ 16891 9105
= 16892 1
+ 1 16561
+ 112 16894
+ 5 16563
+ 127 16896
= 16897 1
+ 112 16561
+ 1 16899
+ 127 16563
+ 5 16901
= 16902 8
+ 127 25
= 16904 16473
spec 9553 5 9554
spec 16905 252 16906
refl 16900
law 16908
subst 16903 16899 16833 16907 16909
spec 4561 16561 9561
subst 16898 16900 16834 16910 16911
+ 252 13
+ 112 16913
+ 395 9105
+ 127 16915
= 16916 128
= 16915 1
+ 1 1037
+ 5 8941
= 16920 8
refl 16919
law 16922
subst 16921 1037 16561 16670 16923
spec 4516 5 16863
subst 16918 16919 16894 16924 16925
refl 16914
law 16927
subst 16917 16913 16894 16926 16928
+ 16891 1
+ 127 2100
= 16930 16931
+ 1037 1
= 16933 9550
all 16934
spec 23 112 1724
spec 16935 252 16936
spec 16932 13 16937
subst 16893 16914 16895 16929 16938
subst 16893 16895 16834 16912 16939
+ 4551 8
+ 16891 18
= 16942 16930
refl 16941
law 16944
subst 16943 8 13 9353 16945
+ 1 18
= 16828 16947
refl 16825
law 16949
subst 16948 4488 4551 16854 16950
subst 16832 16941 16890 16946 16951
subst 16832 16890 16834 16940 16952
subst 16832 16834 16835 16889 16953
subst 16831 113 17 16552 16954
subst 16829 1037 127 16542 16955
mp 16826 16827 16956
intro 16957
mp 16824 1724 16958
intro 16959
gen 16960
mp 116 1724 16961
intro 16962
dne 16963
mp 16819 1724 16964
intro 16965
gen 16966
mp 131 1724 16967
intro 16968
dne 16969
intro 16970
intro 16971
gen 16972
gen 16973
gen 16974
gen 16975
mp 145 16814 16976
intro 16977
= 4559 17
spec 13503 8 1724
+ 252 18
= 16981 1
= 16981 13
= 1 7266
subst 16984 4578 112 1724 7400
refl 112
law 16986
subst 10926 112 4578 16985 16987
+ 1 16487
+ 7266 5
= 1 16990
= 16990 1
+ 7576 5
= 16993 1
+ 5 9099
spec 32 127 9411
+ 17 1037
= 16997 25
spec 4505 1 4506
refl 4560
law 17000
subst 16998 128 9099 16999 17001
+ 7576 1
+ 17 1501
= 17003 17004
spec 9053 127 9054
spec 17005 1 17006
subst 16994 4560 16995 17002 17007
subst 16994 16995 16989 16996 17008
= 16990 13
spec 4505 5 4506
refl 4579
law 17012
subst 17010 4578 16487 17011 17013
subst 16992 16496 16989 17009 17014
subst 16991 4579 16989 17015 17013
+ 127 13
+ 252 9105
= 17018 1
+ 5 7266
= 17020 8
refl 16882
law 17022
subst 17021 4578 16487 17011 17023
spec 4517 1 4518
spec 9552 5 17025
subst 17019 16882 16989 17024 17026
= 16981 1501
refl 4559
law 17029
subst 17028 8 13 9353 17030
subst 16982 17017 16989 17027 17031
subst 16982 16989 4579 17016 17032
subst 16983 4578 112 16988 17033
subst 16982 113 17 16552 17034
mp 16979 16980 17035
intro 17036
mp 13505 1724 17037
intro 17038
gen 17039
mp 116 1724 17040
intro 17041
dne 17042
mp 8609 1724 17043
intro 17044
gen 17045
mp 116 1724 17046
intro 17047
dne 17048
intro 17049
intro 17050
gen 17051
gen 17052
gen 17053
mp 126 16978 17054
intro 17055
= 11702 1
spec 106 0 1724
= 4242 1
subst 17059 5 1 1724 11706
mp 17057 17058 17060
intro 17061
intro 17062
gen 17063
gen 17064
mp 111 17056 17065
intro 17066
= 11727 193
spec 100 51 1724
= 1 6
subst 17070 193 304 11746 16285
subst 11731 304 193 17071 11729
mp 17068 17069 17072
intro 17073
gen 17074
mp 103 17067 17075
intro 17076
spec 95 1 1724
spec 3 1 1724
mp 3 17078 17079
intro 17080
gen 17081
mp 98 17077 17082
intro 17083
= 11732 1
spec 90 0 1724
mp 17085 17086 11736
intro 17087
gen 17088
mp 93 17084 17089
intro 17090
* 69 193
* 5 193
* 17 17093
= 17092 17094
imp 84 17095
all 17096
* 59 0
* 1 0
* 5 17099
= 17098 17100
ind 84
* 69 0
= 17103 1
* 5 0
= 5311 70
= 1 17105
mul0 1
law 17108
refl 17099
law 17110
subst 17107 17099 0 17109 17111
refl 17105
law 17113
subst 17106 0 17099 17112 17114
= 1 5311
mul0 5
law 17117
subst 17116 17105 0 17118 17114
subst 1725 17105 17100 17115 17119
mul0 59
law 17121
subst 17104 0 17100 17120 17122
mp 17101 17102 17123
* 934 6
= 17125 1
+ 82 69
* 934 5
+ 17128 934
= 17129 1
+ 83 69
+ 12406 934
= 17132 1
+ 59 5
* 17 17134
+ 69 17
* 112 17136
= 17137 882
* 17 6
= 1 17139
mulS 5 1
law 17141
refl 17093
law 17143
subst 17140 17093 17134 17142 17144
refl 17135
law 17146
subst 17138 17134 17093 17145 17147
= 1 17137
+ 69 1
* 112 17150
+ 12406 882
= 17151 17152
spec 9982 59 9983
spec 17153 5 17154
subst 17149 17135 17131 17155 17147
subst 17133 17135 17094 17148 17156
= 17129 11485
refl 17127
law 17159
subst 17158 82 83 1724 17160
subst 17130 17131 17094 17157 17161
mulS 69 1
law 17163
subst 17126 17127 17094 17162 17164
intro 17165
gen 17166
mp 17097 17124 17167
gen 17168
gen 17169
mp 87 17091 17170
intro 17171
+ 112 17
* 17173 5
= 17174 1
* 1 18
* 5 17173
= 17177 1
+ 5186 64
+ 355 1307
= 17180 1
+ 70 64
+ 148 1307
= 17183 5263
spec 66 1 1724
spec 65 5 17185
refl 17182
law 17187
subst 17184 64 59 17186 17188
+ 1 1307
= 17180 17190
spec 65 17 17185
refl 17179
law 17193
subst 17191 5186 70 17192 17194
subst 17181 17182 77 17189 17195
* 5 113
+ 355 59
= 17197 17198
spec 73 17 9200
spec 17199 5 17200
subst 17178 17179 77 17196 17201
* 17173 1
* 1 17173
= 17203 17204
spec 66 18 1724
spec 17205 1 17206
subst 17175 17176 77 17202 17207
gen 17208
gen 17209
gen 17210
mp 81 17172 17211
intro 17212
* 17 16309
* 17 193
+ 69 17215
= 17214 17216
imp 72 17217
all 17218
* 5 11732
+ 59 17105
= 17220 17221
ind 72
* 17 11702
= 17224 1
= 69 1
+ 59 0
+ 69 0
= 17228 17150
refl 17227
law 17230
subst 17229 0 17105 17119 17231
= 1 17228
add0 59
law 17234
subst 17233 17227 59 17235 17231
subst 17226 17227 17221 17232 17236
= 17224 70
refl 17220
law 17239
subst 17238 11732 1 11736 17240
subst 17225 59 17221 17237 17241
mp 17222 17223 17242
* 112 16322
= 17244 1
* 17 9
s 18
* 112 17247
= 17248 1
+ 68 17
* 112 18
+ 17251 112
= 17252 1
+ 71 17
+ 934 148
+ 17255 112
= 17256 1
+ 70 17
+ 69 17258
+ 148 112
+ 934 17260
+ 934 1
= 17261 17262
* 112 6
= 1 17264
mulS 17 1
law 17266
refl 17215
law 17268
subst 17265 17215 17258 17267 17269
refl 17259
law 17271
subst 17263 17258 17215 17270 17272
+ 17255 1
+ 934 5263
= 17274 17275
+ 4117 5
+ 17277 1
+ 4117 8
= 17278 17279
all 17280
spec 23 69 1724
spec 17281 70 17282
spec 17276 17 17283
subst 17257 17259 17216 17273 17284
= 17252 4525
refl 17250
law 17287
subst 17286 68 71 1724 17288
subst 17253 17254 17216 17285 17289
mulS 17 8
law 17291
subst 17249 17250 17216 17290 17292
= 17244 882
addS 5 1
law 17295
refl 17214
law 17297
subst 17294 16309 9 17296 17298
subst 17245 17246 17216 17293 17299
intro 17300
gen 17301
mp 17219 17243 17302
gen 17303
gen 17304
mp 75 17213 17305
intro 17306
= 17093 14663
imp 65 17308
all 17309
= 17099 48
ind 65
= 17105 1
* 0 5
= 1 17314
spec 49 1 1724
refl 48
law 17317
subst 17315 48 0 17316 17318
subst 17313 0 48 17319 17109
mp 17311 17312 17320
= 17139 1
= 17136 1
+ 64 5
* 6 17
= 1 17325
spec 62 1 1724
spec 61 5 17327
refl 14663
law 17329
subst 17326 14663 17324 17328 17330
= 17136 42
refl 17134
law 17333
subst 17332 59 64 1724 17334
subst 17323 17324 14663 17331 17335
subst 17322 17134 14663 17336 17142
intro 17337
gen 17338
mp 17310 17321 17339
gen 17340
mp 67 17307 17341
intro 17342
* 6 193
+ 17093 193
= 17344 17345
imp 61 17346
all 17347
+ 17099 0
= 14804 17349
ind 61
= 14808 1
+ 17105 0
= 1 17353
add0 17099
law 17355
refl 17349
law 17357
subst 17354 17349 17099 17356 17358
subst 1725 17099 17349 17359 17112
subst 17352 0 17349 17360 14812
mp 17350 17351 17361
* 168 6
= 17363 1
+ 11956 168
= 17365 1
+ 60 6
+ 69 5
+ 17368 168
= 17369 1
+ 60 5
s 17371
+ 17368 17
s 17373
= 17374 1
+ 17134 1
s 17376
+ 17136 5
s 17378
= 17379 1
+ 17134 193
+ 17136 6
= 17382 16311
refl 17381
law 17384
subst 17383 17134 17093 17145 17385
= 1 17382
addS 17134 1
law 17388
subst 17387 17381 17377 17389 17385
subst 17380 17381 17345 17386 17390
= 17374 193
+ 17368 1
+ 17150 5
= 17393 17394
+ 1020 1
+ 17262 5
= 17396 17397
all 17398
spec 29 59 1724
spec 17399 1 17400
spec 17395 5 17401
refl 17372
law 17403
subst 17392 17371 17376 17402 17404
subst 17375 17377 17345 17391 17405
addS 60 5
law 17407
subst 17370 17372 17345 17406 17408
= 17365 16314
subst 17410 58 60 1724 14932
subst 17366 17367 17345 17409 17411
mulS 6 1
law 17413
subst 17364 14930 17345 17412 17414
intro 17415
gen 17416
mp 17348 17362 17417
gen 17418
mp 63 17343 17419
intro 17420
* 51 193
= 17422 193
imp 56 17423
all 17424
* 51 0
= 17426 0
ind 56
mul0 51
law 17429
mp 17427 17428 17430
* 51 6
= 17432 1
+ 55 51
+ 218 51
= 17435 1
+ 55 0
s 17437
+ 218 0
s 17439
= 17440 1
subst 13778 55 1 1724 13780
= 17440 193
add0 55
law 17444
refl 17438
law 17446
subst 17443 17437 55 17445 17447
subst 17441 13771 193 17442 17448
addS 55 0
law 17450
subst 17436 17438 193 17449 17451
mulS 51 1
law 17453
subst 17433 17434 193 17452 17454
intro 17455
gen 17456
mp 17425 17431 17457
mp 57 17421 17458
intro 17459
= 9147 1
+ 17099 1
+ 17105 5
= 17463 1
= 17463 13
refl 17462
law 17466
subst 17465 17099 0 17109 17467
subst 17464 2 1 17079 17468
mulS 1 0
law 17470
subst 17461 17462 1 17469 17471
gen 17472
mp 54 17460 17473
intro 17474
* 0 193
= 17476 0
imp 49 17477
all 17478
* 0 0
= 17480 0
ind 49
mul0 0
law 17483
mp 17481 17482 17484
* 0 6
= 17486 1
+ 48 0
+ 17314 0
= 17489 1
add0 48
law 17491
subst 17490 48 0 1724 17492
mulS 0 1
law 17494
subst 17487 17488 0 17493 17495
intro 17496
gen 17497
mp 17479 17485 17498
mp 50 17475 17499
intro 17500
= 113 25
imp 17502 5052
= 128 8
= 127 5
imp 17504 17505
all 17506
spec 40 17 1724
spec 17507 5 17508
spec 17503 1 17509
= 135 1
= 16370 1
spec 14 5 11728
subst 17512 13 8 17513 1724
subst 17511 42 8 17514 16406
mp 36 17510 17515
intro 17516
gen 17517
gen 17518
gen 17519
mp 47 17501 17520
intro 17521
+ 17 193
= 17523 16309
imp 17524 37
imp 38 17525
all 17526
= 11702 11732
imp 17528 104
ind 38
subst 17059 11732 1 11736 1724
subst 1955 11702 1 17531 16327
intro 17532
mp 17529 17530 17533
= 16365 9
inj 25 8
law 17536
+ 112 6
= 17538 1
subst 17539 16309 9 17296 1724
= 1 17538
addS 17 1
law 17542
refl 17523
law 17544
subst 17541 17523 16365 17543 17545
subst 16368 17523 9 17540 17546
mp 17535 17537 17547
mp 36 1724 17548
intro 17549
intro 17550
gen 17551
mp 17527 17534 17552
gen 17553
gen 17554
mp 41 17522 17555
intro 17556
+ 112 18
= 17558 1
+ 17173 5
= 17560 1
+ 9105 1
+ 17 112
+ 17563 1
= 17564 9833
spec 9053 17 9054
spec 17565 1 17566
= 17560 13
spec 4526 5 4527
refl 19
law 17570
subst 17568 18 9105 17569 17571
subst 17561 17562 31 17567 17572
= 1 17560
+ 17173 1
= 17575 9832
spec 4581 5 4582
spec 17576 1 17577
subst 17574 19 20 17578 17571
subst 17559 19 31 17573 17579
gen 17580
gen 17581
gen 17582
mp 35 17557 17583
intro 17584
+ 17 13
+ 135 17
= 1 17587
spec 4581 1 4582
spec 9052 5 17589
refl 26
law 17591
subst 17588 26 17586 17590 17592
= 17558 113
refl 20
law 17595
subst 17594 8 13 9353 17596
subst 17559 17586 26 17593 17597
subst 17561 20 26 17598 17578
gen 17599
gen 17600
gen 17601
mp 30 17585 17602
intro 17603
+ 18 193
+ 17 16309
= 17605 17606
imp 21 17607
all 17608
+ 8 0
+ 5 11732
= 17610 17611
ind 21
+ 18 0
= 17614 1
= 18 25
= 1 11702
refl 11732
law 17618
subst 17617 11732 1 11736 17619
refl 8
law 17621
subst 17616 1 11732 17620 17622
add0 8
law 17624
subst 17615 8 17611 17623 17625
mp 17612 17613 17626
+ 17173 6
= 17628 1
s 19
s 17560
= 17631 1
s 20
s 17558
= 17634 1
+ 17 9
+ 112 17247
= 17637 113
= 1 16322
subst 17639 16309 9 17296 16338
refl 17636
law 17641
subst 17638 9 16309 17640 17642
= 1 17637
addS 17 8
law 17645
subst 17644 17636 17633 17646 17642
subst 17635 17636 17606 17643 17647
= 17631 193
refl 17630
law 17650
subst 17649 19 20 1724 17651
subst 17632 17633 17606 17648 17652
addS 18 1
law 17654
subst 17629 17630 17606 17653 17655
intro 17656
gen 17657
mp 17609 17627 17658
gen 17659
gen 17660
mp 24 17604 17661
intro 17662
= 16309 11674
imp 14 17664
all 17665
= 11732 2
ind 14
+ 0 5
= 1 17669
refl 2
law 17671
subst 17670 2 1 17079 17672
subst 17057 1 2 17673 11736
mp 17667 17668 17674
= 17247 1
s 13
= 1 11677
spec 11 1 1724
spec 10 5 17679
subst 17678 11674 17677 17680 11748
= 17247 193
refl 9
law 17683
subst 17682 8 13 1724 17684
subst 17676 17677 11674 17681 17685
subst 16323 9 11674 17686 17296
intro 17687
gen 17688
mp 17666 17675 17689
gen 17690
mp 16 17663 17691
intro 17692
+ 6 193
s 16309
= 17694 17695
imp 10 17696
all 17697
+ 193 0
= 17699 11733
ind 10
+ 6 0
= 17702 1
subst 1885 1 11732 17620 16285
add0 193
law 17705
subst 17703 193 11733 17704 17706
mp 17700 17701 17707
+ 168 6
= 17709 1
s 7
s 11680
= 17712 1
s 9
s 17247
= 17715 193
refl 17714
law 17717
subst 17716 9 16309 17640 17718
= 17712 193
refl 17711
law 17721
subst 17720 7 9 1724 17722
subst 17713 17714 17695 17719 17723
addS 6 1
law 17725
subst 17710 17711 17695 17724 17726
intro 17727
gen 17728
mp 17698 17708 17729
gen 17730
mp 12 17693 17731
intro 17732
+ 0 193
= 17734 193
imp 3 17735
all 17736
+ 0 0
= 17738 0
ind 3
add0 0
law 17741
mp 17739 17740 17742
+ 0 6
= 17744 1
s 2
s 17669
= 17747 193
refl 17746
law 17749
subst 17748 2 1 1724 17750
addS 0 1
law 17752
subst 17745 17746 193 17751 17753
intro 17754
gen 17755
mp 17737 17743 17756
mp 4 17733 17757"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 15
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 11
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 7
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 2
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 3
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 4
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 10
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 5
theorem result10 : part10.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part10.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 15 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 7 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 3 result7
    (link Peanis.Theory.pa target part7.rest 4 result8
    (link Peanis.Theory.pa target part8.rest 10 result9
    (link Peanis.Theory.pa target part9.rest 5 result10 bodyOk)))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, ((((∀ n1 : Nat, (((((n0 = 0) → (n1 = 0)) → ((((n0 = 0) → False) → (∀ n2 : Nat, ((((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → (((((n0 = 0) → (n2 = 0)) → ((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * (Nat.succ (Nat.succ 0)))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n4 : Nat, (((n3 + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n0) + n4) = (n3 * (Nat.succ (Nat.succ 0)))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → (n1 = (Nat.succ n2))))) → False)) → False) → ((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n1) → False)) → False))) → ((∀ n1 : Nat, ((((Nat.succ 0) + n1) = n0) → False)) → False)) → ((((∀ n1 : Nat, ((((Nat.succ 0) + n1) = n0) → False)) → False) → (∀ n1 : Nat, (((((n0 = 0) → (n1 = 0)) → ((((n0 = 0) → False) → (∀ n2 : Nat, ((((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → (((((n0 = 0) → (n2 = 0)) → ((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * (Nat.succ (Nat.succ 0)))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n4 : Nat, (((n3 + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n0) + n4) = (n3 * (Nat.succ (Nat.succ 0)))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → (n1 = (Nat.succ n2))))) → False)) → False) → ((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n1) → False)) → False)))) → False)) → False)) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (((∀ n1 : Nat, ((((n0 = 0) → (n1 = 0)) ∧ (((n0 = 0) → False) → (∀ n2 : Nat, ((((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ 0))) → (n2 = 0)) ∧ (((n0 = 0) → (n2 = 0)) ∧ ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ (Nat.succ 0)))) → ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n0)) → (∃ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * (Nat.succ (Nat.succ 0)))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) ∧ ((∃ n4 : Nat, ((n3 + n4) = n0)) ∧ (∃ n4 : Nat, (((Nat.succ n0) + n4) = (n3 * (Nat.succ (Nat.succ 0)))))))))))) → (n1 = (Nat.succ n2)))))) → (∃ n2 : Nat, (((Nat.succ 0) + n2) = n1)))) → (∃ n1 : Nat, (((Nat.succ 0) + n1) = n0))) ∧ ((∃ n1 : Nat, (((Nat.succ 0) + n1) = n0)) → (∀ n1 : Nat, ((((n0 = 0) → (n1 = 0)) ∧ (((n0 = 0) → False) → (∀ n2 : Nat, ((((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ 0))) → (n2 = 0)) ∧ (((n0 = 0) → (n2 = 0)) ∧ ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ (Nat.succ 0)))) → ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n0)) → (∃ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * (Nat.succ (Nat.succ 0)))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) ∧ ((∃ n4 : Nat, ((n3 + n4) = n0)) ∧ (∃ n4 : Nat, (((Nat.succ n0) + n4) = (n3 * (Nat.succ (Nat.succ 0)))))))))))) → (n1 = (Nat.succ n2)))))) → (∃ n2 : Nat, (((Nat.succ 0) + n2) = n1))))))) :=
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
