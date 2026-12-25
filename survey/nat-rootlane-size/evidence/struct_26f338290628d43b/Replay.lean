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
  peanis_table% "z
s 0
s 1
v n0
+ 2 3
v n1
* 1 5
s 6
= 4 7
bot
imp 8 9
all 10
imp 11 9
v n2
* 3 7
+ 14 1
= 13 15
imp 16 9
all 17
imp 18 9
imp 19 9
imp 12 20
imp 21 9
s 13
+ 23 3
v n7
= 24 25
imp 26 9
all 27
imp 28 9
s 5
+ 30 3
v n3
* 23 32
s 33
= 31 34
imp 35 9
all 36
imp 37 9
v n4
* 3 34
+ 40 5
= 39 41
imp 42 9
all 43
imp 44 9
imp 45 9
imp 38 46
imp 47 9
* 5 2
s 49
+ 50 3
s 23
* 52 32
s 53
= 51 54
imp 55 9
all 56
imp 57 9
* 3 54
+ 59 49
= 39 60
imp 61 9
all 62
imp 63 9
imp 64 9
imp 58 65
imp 66 9
imp 48 67
imp 29 68
all 69
all 70
s 39
+ 72 3
v n5
s 74
* 75 5
s 76
= 73 77
imp 78 9
all 79
imp 80 9
* 3 77
+ 82 39
= 13 83
imp 84 9
all 85
imp 86 9
imp 87 9
imp 81 88
imp 89 9
imp 90 9
imp 71 91
imp 92 9
imp 93 9
imp 22 94
imp 95 9
imp 96 9
all 97
imp 98 9
imp 99 9
all 100
imp 101 9
= 5 0
= 3 0
imp 103 104
imp 103 9
= 4 1
imp 107 9
all 108
imp 109 9
imp 110 104
= 13 0
imp 112 104
= 4 2
imp 114 9
all 115
imp 116 9
+ 1 3
= 118 32
imp 119 9
all 120
imp 121 9
v n6
= 24 123
imp 124 9
all 125
imp 126 9
imp 127 68
all 128
all 129
s 32
+ 131 3
* 72 5
s 133
= 132 134
imp 135 9
all 136
imp 137 9
* 3 134
+ 139 32
= 13 140
imp 141 9
all 142
imp 143 9
imp 144 9
imp 138 145
imp 146 9
imp 147 9
imp 130 148
imp 149 9
imp 150 9
imp 22 151
imp 152 9
imp 153 9
all 154
imp 155 9
imp 156 9
all 157
imp 158 9
+ 5 3
= 160 39
imp 161 9
all 162
imp 163 9
= 73 49
imp 165 9
all 166
imp 167 9
imp 168 9
imp 164 169
imp 170 9
imp 171 9
imp 159 172
imp 173 9
imp 174 9
all 175
imp 176 9
imp 122 177
imp 117 178
imp 179 9
imp 113 180
imp 181 9
imp 182 9
imp 111 183
imp 184 9
s 3
= 5 186
imp 185 187
all 188
imp 106 189
imp 190 9
imp 105 191
imp 192 9
+ 13 1
= 3 194
imp 193 195
imp 102 196
all 197
all 198
all 199"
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
= 330 253
imp 1649 89
all 1650
imp 1651 89
imp 1652 89
imp 451 1653
imp 1654 89
imp 1655 89
imp 1394 1656
imp 1657 89
imp 1658 89
all 1659
imp 1660 89
imp 387 1661
imp 495 1662
imp 1663 89
imp 394 1664
imp 1665 89
imp 1666 89
imp 1628 1667
imp 1668 89
= 1 17
imp 1669 1670
imp 1374 1671
all 1672
all 1673
all 1674
imp 1253 1675
all 1676
= 217 51
imp 1678 89
all 1679
imp 1680 89
imp 1681 191
= 217 216
imp 1683 89
all 1684
imp 1685 89
* 5 216
s 1687
+ 1688 1
= 1689 258
imp 1690 89
all 1691
imp 1692 89
+ 263 1687
= 127 1694
imp 1695 89
all 1696
imp 1697 89
imp 1698 89
imp 1693 1699
imp 1700 89
imp 251 1701
imp 399 1702
all 1703
all 1704
imp 1705 436
imp 1706 89
imp 1707 89
imp 232 1708
imp 1709 89
imp 1710 89
all 1711
imp 1712 89
imp 1713 89
all 1714
imp 1715 89
= 563 1687
imp 1717 89
all 1718
imp 1719 89
imp 1720 89
imp 562 1721
imp 1722 89
imp 1723 89
imp 1716 1724
imp 1725 89
imp 1726 89
all 1727
imp 1728 89
imp 499 1729
imp 1686 1730
imp 1731 89
imp 1629 1732
imp 1733 89
imp 1734 89
imp 1682 1735
imp 1736 89
imp 1737 89
all 1738
= 330 1687
imp 1740 89
all 1741
imp 1742 89
imp 1743 89
imp 451 1744
imp 1745 89
imp 1746 89
imp 1716 1747
imp 1748 89
imp 1749 89
all 1750
imp 1751 89
imp 387 1752
imp 1686 1753
imp 1754 89
imp 394 1755
imp 1756 89
imp 1757 89
imp 1682 1758
imp 1759 89
imp 1760 89
all 1761
imp 1762 89
hyp
spec 1336 216 1764
spec 1763 5 1765
+ 112 51
= 5 1767
= 17 1
= 6 1
= 420 1
+ 51 112
+ 127 51
= 1 1773
+ 1 127
= 128 1775
spec 15 112 1764
spec 1776 51 1777
refl 1767
law 1779
subst 1774 1767 1772 1778 1780
= 1773 1
+ 112 0
s 1783
+ 127 0
s 1785
= 1786 193
add0 112
law 1788
refl 1784
law 1790
subst 1787 1783 112 1789 1791
addS 112 0
law 1793
subst 1782 1784 329 1792 1794
subst 1774 1767 329 1795 1780
subst 1771 1767 1772 1778 1796
subst 1771 1772 1767 1781 1797
= 6 193
imp 1445 1702
all 1800
all 1801
= 1557 1450
imp 1803 89
all 1804
imp 1805 89
+ 1455 252
= 17 1807
imp 1808 89
all 1809
imp 1810 89
imp 1811 89
imp 1806 1812
imp 1813 89
imp 1814 89
imp 1802 1815
imp 1816 89
imp 1817 89
imp 232 1818
imp 1819 89
imp 1820 89
all 1821
imp 1822 89
imp 1823 89
all 1824
imp 1825 89
= 169 511
imp 1827 89
all 1828
imp 1829 89
imp 1830 1702
all 1831
all 1832
+ 748 1
s 309
* 1835 5
s 1836
= 1834 1837
imp 1838 89
all 1839
imp 1840 89
* 1 1837
+ 1842 395
= 17 1843
imp 1844 89
all 1845
imp 1846 89
imp 1847 89
imp 1841 1848
imp 1849 89
imp 1850 89
imp 1833 1851
imp 1852 89
imp 1853 89
imp 232 1854
imp 1855 89
imp 1856 89
all 1857
imp 1858 89
imp 1859 89
all 1860
imp 1861 89
imp 1507 191
= 1557 1687
imp 1864 89
all 1865
imp 1866 89
imp 1867 89
imp 1556 1868
imp 1869 89
imp 1870 89
imp 1716 1871
imp 1872 89
imp 1873 89
all 1874
imp 1875 89
imp 945 1876
imp 1686 1877
imp 1878 89
imp 1863 1879
imp 1880 89
imp 1881 89
imp 1682 1882
imp 1883 89
= 1 127
imp 1884 1885
imp 1862 1886
= 169 1509
imp 1888 89
all 1889
imp 1890 89
imp 1891 1702
all 1892
all 1893
s 400
* 1895 5
s 1896
= 563 1897
imp 1898 89
all 1899
imp 1900 89
* 1 1897
+ 1902 127
= 17 1903
imp 1904 89
all 1905
imp 1906 89
imp 1907 89
imp 1901 1908
imp 1909 89
imp 1910 89
imp 1894 1911
imp 1912 89
imp 1913 89
imp 232 1914
imp 1915 89
imp 1916 89
all 1917
imp 1918 89
imp 1919 89
all 1920
imp 1921 89
= 1 252
imp 1760 1923
imp 1922 1924
all 1925
imp 510 1702
all 1927
all 1928
imp 1929 1363
imp 1930 89
imp 1931 89
imp 232 1932
imp 1933 89
imp 1934 89
all 1935
imp 1936 89
imp 1937 89
all 1938
imp 1939 89
imp 1760 1670
imp 1940 1941
all 1942
all 1943
spec 1676 216 1764
spec 92 216 1764
mp 1686 1945 1946
spec 1944 112 1947
spec 1926 17 1948
spec 1887 1 1949
mp 1826 1950 1764
mp 1737 1951 1764
refl 193
law 1953
subst 1799 1 112 1952 1954
subst 1770 329 1767 1798 1955
= 17 193
imp 1884 1957
imp 505 89
all 1958
imp 1959 1960
imp 1961 89
imp 506 1962
mp 1961 1764 1764
intro 1964
intro 1965
mp 1963 1764 1966
intro 1967
dne 1968
= 0 17
= 0 1
imp 1971 89
imp 308 1972
spec 189 0 1764
spec 1973 17 1974
= 330 1837
imp 1976 89
all 1977
imp 1978 89
+ 1842 112
= 17 1980
imp 1981 89
all 1982
imp 1983 89
imp 1984 89
imp 1979 1985
imp 1986 89
imp 1987 89
imp 1833 1988
imp 1989 89
imp 1990 89
imp 232 1991
imp 1992 89
imp 1993 89
all 1994
imp 1995 89
imp 1996 89
all 1997
imp 1998 89
imp 1999 308
imp 1716 308
all 2001
= 304 216
imp 2003 89
all 2004
imp 2005 89
spec 835 216 1764
spec 483 51 1764
mp 2006 2007 2008
spec 2002 112 2009
spec 2000 17 2010
mp 1826 2011 1764
mp 499 1975 2012
= 1 112
refl 17
law 2015
subst 2014 17 0 1764 2016
mp 1970 2013 2017
intro 2018
mp 1959 1969 2019
spec 1958 1 2020
mp 1737 2021 1764
subst 1769 193 1767 1956 2022
mp 1768 1764 2023
intro 2024
gen 2025
mp 1739 1766 2026
intro 2027
dne 2028
intro 2029
intro 2030
gen 2031
gen 2032
gen 2033
intro 2034
imp 503 505
imp 393 505
imp 1448 1541
imp 2038 89
imp 2039 89
imp 232 2040
imp 2041 89
imp 2042 89
all 2043
imp 2044 89
imp 2045 89
all 2046
imp 2047 89
imp 2048 1656
imp 2049 89
imp 2050 89
all 2051
imp 2052 89
imp 387 2053
imp 495 2054
imp 2055 89
imp 2037 2056
imp 2057 89
imp 2058 89
imp 2036 2059
imp 2060 89
imp 1505 393
imp 510 1525
all 2063
all 2064
imp 2065 547
imp 2066 89
imp 2067 89
imp 232 2068
imp 2069 89
imp 2070 89
all 2071
imp 2072 89
imp 2073 89
all 2074
imp 2075 89
= 563 691
imp 2077 89
all 2078
imp 2079 89
imp 2080 89
imp 562 2081
imp 2082 89
imp 2083 89
imp 2076 2084
imp 2085 89
imp 2086 89
all 2087
imp 2088 89
imp 499 2089
imp 1500 2090
imp 2091 89
imp 506 2092
imp 2093 89
imp 2094 89
imp 2062 2095
imp 2096 89
imp 1505 191
imp 399 1525
all 2099
all 2100
imp 2101 436
imp 2102 89
imp 2103 89
imp 232 2104
imp 2105 89
imp 2106 89
all 2107
imp 2108 89
imp 2109 89
all 2110
imp 2111 89
imp 2112 2084
imp 2113 89
imp 2114 89
all 2115
imp 2116 89
imp 499 2117
imp 1500 2118
imp 2119 89
imp 1629 2120
imp 2121 89
imp 2122 89
imp 2098 2123
imp 2124 89
imp 2125 104
imp 2097 2126
+ 395 1
= 2128 51
imp 2129 89
all 2130
imp 2131 89
imp 2132 393
imp 1507 393
= 217 395
imp 2135 89
all 2136
imp 2137 89
v n11
* 5 2139
s 2140
+ 2141 1
= 2142 258
imp 2143 89
all 2144
imp 2145 89
+ 263 2140
= 127 2147
imp 2148 89
all 2149
imp 2150 89
imp 2151 89
imp 2146 2152
imp 2153 89
imp 251 2154
imp 510 2155
all 2156
all 2157
imp 2158 547
imp 2159 89
imp 2160 89
imp 232 2161
imp 2162 89
imp 2163 89
all 2164
imp 2165 89
imp 2166 89
all 2167
imp 2168 89
= 1557 310
imp 2170 89
all 2171
imp 2172 89
imp 2173 89
imp 1556 2174
imp 2175 89
imp 2176 89
imp 2169 2177
imp 2178 89
imp 2179 89
all 2180
imp 2181 89
imp 945 2182
imp 2138 2183
imp 2184 89
imp 2134 2185
imp 2186 89
imp 2187 89
imp 2133 2188
imp 2189 89
imp 2132 191
imp 399 2155
all 2192
all 2193
imp 2194 436
imp 2195 89
imp 2196 89
imp 232 2197
imp 2198 89
imp 2199 89
all 2200
imp 2201 89
imp 2202 89
all 2203
imp 2204 89
imp 2205 2177
imp 2206 89
imp 2207 89
all 2208
imp 2209 89
imp 945 2210
imp 2138 2211
imp 2212 89
imp 1863 2213
imp 2214 89
imp 2215 89
imp 2191 2216
imp 2217 89
imp 2218 104
imp 2190 2219
all 2220
+ 309 1
= 2222 51
imp 2223 89
all 2224
imp 2225 89
imp 2226 393
= 217 309
imp 2228 89
all 2229
imp 2230 89
v n12
* 5 2232
s 2233
+ 2234 1
= 2235 258
imp 2236 89
all 2237
imp 2238 89
+ 263 2233
= 127 2240
imp 2241 89
all 2242
imp 2243 89
imp 2244 89
imp 2239 2245
imp 2246 89
imp 251 2247
imp 510 2248
all 2249
all 2250
imp 2251 547
imp 2252 89
imp 2253 89
imp 232 2254
imp 2255 89
imp 2256 89
all 2257
imp 2258 89
imp 2259 89
all 2260
imp 2261 89
= 563 401
imp 2263 89
all 2264
imp 2265 89
imp 2266 89
imp 562 2267
imp 2268 89
imp 2269 89
imp 2262 2270
imp 2271 89
imp 2272 89
all 2273
imp 2274 89
imp 499 2275
imp 2231 2276
imp 2277 89
imp 506 2278
imp 2279 89
imp 2280 89
imp 2227 2281
imp 2282 89
imp 2226 191
imp 399 2248
all 2285
all 2286
imp 2287 436
imp 2288 89
imp 2289 89
imp 232 2290
imp 2291 89
imp 2292 89
all 2293
imp 2294 89
imp 2295 89
all 2296
imp 2297 89
imp 2298 2270
imp 2299 89
imp 2300 89
all 2301
imp 2302 89
imp 499 2303
imp 2231 2304
imp 2305 89
imp 1629 2306
imp 2307 89
imp 2308 89
imp 2284 2309
imp 2310 89
imp 2311 104
imp 2283 2312
all 2313
all 2314
spec 1647 112 1764
spec 2315 5 2316
spec 2221 1 2317
spec 2127 17 2318
mp 1669 2319 1764
imp 1505 1507
imp 191 1507
imp 1830 1525
all 2323
all 2324
imp 2325 1988
imp 2326 89
imp 2327 89
imp 232 2328
imp 2329 89
imp 2330 89
all 2331
imp 2332 89
imp 2333 89
all 2334
imp 2335 89
= 169 691
imp 2337 89
all 2338
imp 2339 89
imp 2340 89
imp 204 2341
imp 2342 89
imp 2343 89
imp 2336 2344
imp 2345 89
imp 2346 89
all 2347
imp 2348 89
imp 308 2349
imp 1500 2350
imp 2351 89
imp 2322 2352
imp 2353 89
imp 2354 89
imp 2321 2355
imp 2356 89
imp 2048 2357
imp 1500 2358
= 169 310
imp 2360 89
all 2361
imp 2362 89
imp 2363 89
imp 204 2364
imp 2365 89
imp 2366 89
imp 2169 2367
imp 2368 89
imp 2369 89
all 2370
imp 2371 89
imp 308 2372
imp 2138 2373
imp 2374 89
imp 855 2375
imp 2376 89
imp 2377 89
imp 2133 2378
imp 2379 89
imp 2112 2380
imp 2138 2381
all 2382
spec 880 112 1764
spec 2383 17 2384
spec 2359 5 2385
mp 495 2386 1764
mp 1374 2387 1764
mp 2061 2320 2388
intro 2389
intro 2390
gen 2391
gen 2392
gen 2393
intro 2394
gen 2395
mp 1677 2035 2396
intro 2397
imp 503 89
imp 451 1769
imp 121 2400
spec 214 5 1764
spec 2401 1 2402
imp 292 89
spec 490 1 1764
spec 489 5 2405
imp 2112 1565
imp 2407 89
imp 2408 89
all 2409
imp 2410 89
imp 945 2411
imp 1500 2412
imp 2413 89
imp 1863 2414
imp 2415 89
imp 2416 89
imp 2098 2417
imp 2418 89
imp 2419 2411
imp 945 2420
imp 1500 2421
= 330 310
imp 2423 89
all 2424
imp 2425 89
imp 2426 89
imp 451 2427
imp 2428 89
imp 2429 89
imp 2205 2430
imp 2431 89
imp 2432 89
all 2433
imp 2434 89
imp 387 2435
imp 2138 2436
imp 2437 89
imp 394 2438
imp 2439 89
imp 2440 89
imp 2191 2441
imp 2442 89
imp 2443 2435
imp 387 2444
imp 2138 2445
all 2446
spec 478 112 1764
spec 2447 17 2448
spec 2422 5 2449
mp 495 2450 1764
mp 499 2451 1764
mp 584 2452 1764
= 563 127
imp 2454 89
all 2455
imp 2456 89
spec 181 112 1764
= 1557 17
imp 2459 89
all 2460
imp 2461 89
= 1557 5
imp 2463 89
all 2464
imp 2465 89
imp 108 2466
imp 2462 2467
= 1834 17
imp 2469 89
all 2470
imp 2471 89
= 1834 5
imp 2473 89
all 2474
imp 2475 89
imp 108 2476
imp 2472 2477
all 2478
spec 125 329 1764
spec 2479 1 2480
spec 2468 112 2481
imp 2076 1565
imp 2483 89
imp 2484 89
all 2485
imp 2486 89
imp 945 2487
imp 1500 2488
imp 2489 89
imp 2134 2490
imp 2491 89
imp 2492 89
imp 2062 2493
imp 2494 89
imp 2132 505
= 127 0
imp 2497 505
imp 1445 2155
all 2499
all 2500
imp 2501 1541
imp 2502 89
imp 2503 89
imp 232 2504
imp 2505 89
imp 2506 89
all 2507
imp 2508 89
imp 2509 89
all 2510
imp 2511 89
= 8 395
imp 2513 89
all 2514
imp 2515 89
= 1834 310
imp 2517 89
all 2518
imp 2519 89
imp 2520 89
imp 2516 2521
imp 2522 89
imp 2523 89
imp 2512 2524
imp 2525 89
imp 2526 89
all 2527
imp 2528 89
imp 1487 2529
imp 2138 2530
imp 2531 89
imp 2498 2532
imp 2533 89
imp 2534 89
imp 2496 2535
imp 2536 89
= 330 127
imp 2538 89
all 2539
imp 2540 89
imp 1552 2466
imp 2541 2542
imp 2537 2543
imp 1487 2544
imp 2138 2545
= 304 395
imp 2547 89
all 2548
imp 2549 89
imp 2226 1507
= 252 0
imp 2552 1507
imp 1830 2248
all 2554
all 2555
imp 2556 1988
imp 2557 89
imp 2558 89
imp 232 2559
imp 2560 89
imp 2561 89
all 2562
imp 2563 89
imp 2564 89
all 2565
imp 2566 89
= 8 309
imp 2568 89
all 2569
imp 2570 89
+ 1835 1
= 2572 401
imp 2573 89
all 2574
imp 2575 89
imp 2576 89
imp 2571 2577
imp 2578 89
imp 2579 89
imp 2567 2580
imp 2581 89
imp 2582 89
all 2583
imp 2584 89
imp 2550 2585
imp 2231 2586
imp 2587 89
imp 2553 2588
imp 2589 89
imp 2590 89
imp 2551 2591
imp 2592 89
= 563 17
imp 2594 89
all 2595
imp 2596 89
imp 2205 2476
imp 2597 2598
imp 2593 2599
imp 2550 2600
imp 2231 2601
all 2602
= 217 400
imp 2604 89
all 2605
imp 2606 89
= 304 309
imp 2608 89
all 2609
imp 2610 89
+ 400 1
= 2612 51
imp 2613 89
all 2614
imp 2615 89
imp 2616 505
= 395 0
imp 2618 505
v n13
* 5 2620
s 2621
+ 2622 1
= 2623 258
imp 2624 89
all 2625
imp 2626 89
+ 263 2621
= 127 2628
imp 2629 89
all 2630
imp 2631 89
imp 2632 89
imp 2627 2633
imp 2634 89
imp 251 2635
imp 1445 2636
all 2637
all 2638
imp 2639 1541
imp 2640 89
imp 2641 89
imp 232 2642
imp 2643 89
imp 2644 89
all 2645
imp 2646 89
imp 2647 89
all 2648
imp 2649 89
= 8 400
imp 2651 89
all 2652
imp 2653 89
+ 1895 1
= 2655 512
imp 2656 89
all 2657
imp 2658 89
imp 2659 89
imp 2654 2660
imp 2661 89
imp 2662 89
imp 2650 2663
imp 2664 89
imp 2665 89
all 2666
imp 2667 89
imp 2611 2668
imp 2607 2669
imp 2670 89
imp 2619 2671
imp 2672 89
imp 2673 89
imp 2617 2674
imp 2675 89
= 2572 5
imp 2677 89
all 2678
imp 2679 89
imp 2298 2680
imp 1582 2681
imp 2676 2682
imp 2611 2683
imp 2607 2684
all 2685
all 2686
= 217 511
imp 2688 89
all 2689
imp 2690 89
+ 511 1
= 2692 51
imp 2693 89
all 2694
imp 2695 89
imp 2696 505
v n14
* 5 2698
s 2699
+ 2700 1
= 2701 258
imp 2702 89
all 2703
imp 2704 89
+ 263 2699
= 127 2706
imp 2707 89
all 2708
imp 2709 89
imp 2710 89
imp 2705 2711
imp 2712 89
imp 251 2713
imp 1445 2714
all 2715
all 2716
imp 2717 1541
imp 2718 89
imp 2719 89
imp 232 2720
imp 2721 89
imp 2722 89
all 2723
imp 2724 89
imp 2725 89
all 2726
imp 2727 89
= 1557 1510
imp 2729 89
all 2730
imp 2731 89
imp 2732 89
imp 1556 2733
imp 2734 89
imp 2735 89
imp 2728 2736
imp 2737 89
imp 2738 89
all 2739
imp 2740 89
imp 945 2741
imp 2691 2742
imp 2743 89
imp 1508 2744
imp 2745 89
imp 2746 89
imp 2697 2747
imp 2748 89
imp 399 2636
all 2750
all 2751
imp 2752 436
imp 2753 89
imp 2754 89
imp 232 2755
imp 2756 89
imp 2757 89
all 2758
imp 2759 89
imp 2760 89
all 2761
imp 2762 89
imp 2763 1586
imp 1582 2764
imp 2749 2765
imp 945 2766
imp 2691 2767
all 2768
all 2769
all 2770
spec 1595 127 1764
spec 2771 112 2772
spec 2687 5 2773
spec 2603 17 2774
spec 2546 1 2775
mp 1500 2776 1764
mp 945 2777 1764
mp 2495 2778 1764
mp 1201 2779 1764
mp 558 2780 1764
mp 1586 2482 2781
mp 562 2782 1764
mp 2457 2458 2783
intro 2784
mp 567 1764 1764
intro 2786
intro 2787
mp 569 1764 2788
intro 2789
dne 2790
mp 567 2785 2791
intro 2792
mp 562 1764 1764
intro 2794
intro 2795
mp 569 1764 2796
intro 2797
dne 2798
mp 562 2793 2799
intro 2800
mp 570 1764 1764
intro 2802
intro 2803
mp 572 1764 2804
intro 2805
dne 2806
mp 570 2801 2807
intro 2808
mp 558 1764 1764
intro 2810
intro 2811
mp 572 1764 2812
intro 2813
dne 2814
mp 558 2809 2815
intro 2816
mp 573 2817 1764
mp 89 1764 2818
intro 2819
gen 2820
mp 575 2453 2821
intro 2822
dne 2823
intro 2824
mp 2404 2406 2825
mp 108 2403 2826
= 330 5
imp 2828 89
all 2829
imp 2830 89
imp 2831 89
imp 2832 451
spec 490 5 1764
spec 2833 1 2834
spec 2422 1 2449
mp 495 2836 1764
mp 499 2837 1764
mp 1642 2838 1764
imp 2132 1507
imp 2497 1507
imp 1830 2155
all 2842
all 2843
imp 2844 1988
imp 2845 89
imp 2846 89
imp 232 2847
imp 2848 89
imp 2849 89
all 2850
imp 2851 89
imp 2852 89
all 2853
imp 2854 89
imp 2855 2524
imp 2856 89
imp 2857 89
all 2858
imp 2859 89
imp 1487 2860
imp 2138 2861
imp 2862 89
imp 2841 2863
imp 2864 89
imp 2865 89
imp 2840 2866
imp 2867 89
imp 2076 2466
imp 840 2869
imp 2868 2870
imp 1487 2871
imp 2138 2872
imp 2226 2497
imp 2552 2497
imp 1891 2248
all 2876
all 2877
= 330 1897
imp 2879 89
all 2880
imp 2881 89
+ 1902 112
= 17 2883
imp 2884 89
all 2885
imp 2886 89
imp 2887 89
imp 2882 2888
imp 2889 89
imp 2890 89
imp 2878 2891
imp 2892 89
imp 2893 89
imp 232 2894
imp 2895 89
imp 2896 89
all 2897
imp 2898 89
imp 2899 89
all 2900
imp 2901 89
imp 2902 2580
imp 2903 89
imp 2904 89
all 2905
imp 2906 89
imp 2550 2907
imp 2231 2908
imp 2909 89
imp 2875 2910
imp 2911 89
imp 2912 89
imp 2874 2913
imp 2914 89
imp 2462 2598
imp 2915 2916
imp 2550 2917
imp 2231 2918
all 2919
spec 2687 17 2773
spec 2920 5 2921
spec 2873 1 2922
mp 1500 2923 1764
mp 945 2924 1764
mp 1578 2925 1764
mp 1582 2926 1764
mp 1394 2927 1764
mp 1586 2482 2928
mp 562 2929 1764
mp 2457 2458 2930
intro 2931
mp 567 2932 2791
intro 2933
mp 562 2934 2799
intro 2935
mp 1630 1764 2804
intro 2937
dne 2938
mp 570 2936 2939
intro 2940
mp 1394 1764 1764
intro 2942
intro 2943
mp 1630 1764 2944
intro 2945
dne 2946
mp 1394 2941 2947
intro 2948
mp 1631 2949 1764
mp 89 1764 2950
intro 2951
gen 2952
mp 1633 2839 2953
intro 2954
dne 2955
intro 2956
mp 488 2835 2957
mp 204 2827 2958
intro 2959
imp 1970 89
= 2 112
imp 2962 89
all 2963
imp 2964 89
imp 1972 308
imp 97 2966
spec 210 0 1764
spec 2967 17 2968
spec 97 17 1764
mp 2965 2969 2970
refl 0
law 2972
subst 191 0 17 1764 2973
mp 505 1764 2974
intro 2975
mp 2961 2971 2976
mp 499 2960 2977
intro 2978
= 1501 5
imp 2980 89
all 2981
imp 2982 89
imp 2983 89
= 7 252
imp 2985 89
all 2986
imp 2987 89
imp 2984 2988
spec 486 112 1764
spec 2989 51 2990
mp 2399 2991 1764
mp 495 2979 2992
mp 104 1764 2993
intro 2994
= 1 5
= 304 253
imp 2997 89
all 2998
imp 2999 89
imp 3000 89
imp 1306 3001
imp 3002 89
imp 3003 89
imp 1394 3004
imp 3005 89
imp 3006 89
all 3007
imp 3008 89
imp 1302 3009
imp 495 3010
imp 3011 89
imp 1598 3012
imp 3013 89
imp 3014 89
imp 1628 3015
imp 3016 89
= 304 691
imp 3018 89
all 3019
imp 3020 89
imp 3021 89
imp 1306 3022
imp 3023 89
imp 3024 89
imp 2112 3025
imp 3026 89
imp 3027 89
all 3028
imp 3029 89
imp 1302 3030
imp 1500 3031
imp 3032 89
imp 1598 3033
imp 3034 89
imp 3035 89
imp 2098 3036
imp 3037 89
imp 3038 191
spec 1621 112 1764
spec 3039 1 3040
imp 2076 2344
imp 3042 89
imp 3043 89
all 3044
imp 3045 89
imp 308 3046
imp 1500 3047
imp 3048 89
imp 855 3049
imp 3050 89
imp 3051 89
imp 2062 3052
imp 3053 89
subst 3054 17 0 1764 1764
mp 3017 3041 3055
refl 1
law 3057
subst 2996 1 0 3056 3058
imp 297 393
imp 558 3004
imp 3061 89
imp 3062 89
all 3063
imp 3064 89
imp 1302 3065
imp 495 3066
imp 3067 89
imp 3060 3068
imp 3069 89
imp 3070 89
imp 504 3071
imp 3072 89
spec 3039 5 3040
imp 191 505
imp 1552 2344
imp 3076 89
imp 3077 89
all 3078
imp 3079 89
imp 308 3080
imp 1500 3081
imp 3082 89
imp 3075 3083
imp 3084 89
imp 3085 89
imp 1506 3086
imp 3087 89
subst 3088 17 0 1764 1764
mp 3073 3074 3089
subst 1769 0 1 3059 3090
mp 104 1764 3091
intro 3092
mp 1959 2995 3093
intro 3094
dne 3095
mp 104 1764 3096
intro 3097
imp 2419 191
imp 1505 3099
imp 2443 191
imp 2132 3101
all 3102
spec 1626 112 1764
spec 3103 17 3104
spec 3100 1 3105
mp 503 3106 1764
mp 1642 3107 1764
subst 2996 1 0 3108 3058
spec 3100 5 3105
mp 503 3110 1764
mp 584 3111 1764
subst 1769 0 1 3109 3112
mp 104 1764 3113
intro 3114
mp 2399 3098 3115
intro 3116
dne 3117
intro 3118
intro 3119
gen 3120
gen 3121
gen 3122
gen 3123
mp 1648 2398 3124
intro 3125
mp 392 1764 1764
intro 3127
intro 3128
mp 472 1764 3129
intro 3130
dne 3131
mp 391 3132 1764
intro 3133
intro 3134
gen 3135
gen 3136
gen 3137
mp 1627 3126 3138
intro 3139
mp 1616 1764 1764
intro 3141
intro 3142
mp 1618 1764 3143
intro 3144
dne 3145
mp 1598 1764 1764
intro 3147
intro 3148
mp 1615 3146 3149
intro 3150
dne 3151
mp 297 3152 2973
intro 3153
gen 3154
gen 3155
mp 1622 3140 3156
intro 3157
imp 2497 191
imp 2205 2524
imp 3160 89
imp 3161 89
all 3162
imp 3163 89
imp 1487 3164
imp 2138 3165
imp 3166 89
imp 3159 3167
imp 3168 89
imp 3169 89
imp 2191 3170
imp 3171 89
imp 3172 3164
imp 1487 3173
imp 2138 3174
= 330 401
imp 3176 89
all 3177
imp 3178 89
imp 3179 89
imp 451 3180
imp 3181 89
imp 3182 89
imp 2298 3183
imp 3184 89
imp 3185 89
all 3186
imp 3187 89
imp 387 3188
imp 2231 3189
imp 3190 89
imp 394 3191
imp 3192 89
imp 3193 89
imp 2284 3194
imp 3195 89
imp 3196 3188
imp 387 3197
imp 2231 3198
all 3199
spec 478 127 1764
spec 3200 112 3201
spec 3175 17 3202
mp 1500 3203 1764
mp 945 3204 1764
mp 1578 3205 1764
+ 691 1
= 3207 17
imp 3208 89
all 3209
imp 3210 89
* 17 309
= 1834 3212
imp 3213 89
all 3214
imp 3215 89
+ 3212 1
= 3217 5
imp 3218 89
all 3219
imp 3220 89
imp 3221 2476
imp 3216 3222
= 2572 17
imp 3224 89
all 3225
imp 3226 89
imp 108 2680
imp 3227 3228
all 3229
* 1 252
spec 125 420 1764
spec 3230 3231 3232
spec 3223 5 3233
mp 1561 3234 1764
imp 2065 1363
imp 3236 89
imp 3237 89
imp 232 3238
imp 3239 89
imp 3240 89
all 3241
imp 3242 89
imp 3243 89
all 3244
imp 3245 89
= 169 1895
imp 3247 89
all 3248
imp 3249 89
imp 3250 1525
all 3251
all 3252
* 112 400
s 3254
+ 3255 1
s 748
* 3257 5
s 3258
= 3256 3259
imp 3260 89
all 3261
imp 3262 89
* 1 3259
+ 3264 3254
= 17 3265
imp 3266 89
all 3267
imp 3268 89
imp 3269 89
imp 3263 3270
imp 3271 89
imp 3272 89
imp 3253 3273
imp 3274 89
imp 3275 89
imp 232 3276
imp 3277 89
imp 3278 89
all 3279
imp 3280 89
imp 3281 89
all 3282
imp 3283 89
= 1557 127
imp 3285 89
all 3286
imp 3287 89
s 511
= 169 3289
imp 3290 89
all 3291
imp 3292 89
imp 3293 2155
all 3294
all 3295
* 127 511
s 3297
+ 3298 1
s 1835
* 3300 5
s 3301
= 3299 3302
imp 3303 89
all 3304
imp 3305 89
* 1 3302
+ 3307 3297
= 17 3308
imp 3309 89
all 3310
imp 3311 89
imp 3312 89
imp 3306 3313
imp 3314 89
imp 3315 89
imp 3296 3316
imp 3317 89
imp 3318 89
imp 232 3319
imp 3320 89
imp 3321 89
all 3322
imp 3323 89
imp 3324 89
all 3325
imp 3326 89
imp 2512 3221
imp 3327 3328
imp 3288 3329
imp 2611 3330
= 304 400
imp 3332 89
all 3333
imp 3334 89
= 1834 252
imp 3336 89
all 3337
imp 3338 89
s 1509
= 169 3340
imp 3341 89
all 3342
imp 3343 89
imp 3344 2248
all 3345
all 3346
s 1895
* 3348 5
s 3349
= 563 3350
imp 3351 89
all 3352
imp 3353 89
* 1 3350
+ 3355 127
= 17 3356
imp 3357 89
all 3358
imp 3359 89
imp 3360 89
imp 3354 3361
imp 3362 89
imp 3363 89
imp 3347 3364
imp 3365 89
imp 3366 89
imp 232 3367
imp 3368 89
imp 3369 89
all 3370
imp 3371 89
imp 3372 89
all 3373
imp 3374 89
imp 2567 108
imp 3375 3376
imp 3339 3377
imp 3335 3378
all 3379
= 304 511
imp 3381 89
all 3382
imp 3383 89
= 2572 112
imp 3385 89
all 3386
imp 3387 89
s 2139
= 169 3389
imp 3390 89
all 3391
imp 3392 89
imp 3393 2636
all 3394
all 3395
s 3289
* 3397 5
s 3398
= 563 3399
imp 3400 89
all 3401
imp 3402 89
* 1 3399
+ 3404 127
= 17 3405
imp 3406 89
all 3407
imp 3408 89
imp 3409 89
imp 3403 3410
imp 3411 89
imp 3412 89
imp 3396 3413
imp 3414 89
imp 3415 89
imp 232 3416
imp 3417 89
imp 3418 89
all 3419
imp 3420 89
imp 3421 89
all 3422
imp 3423 89
imp 510 2636
all 3425
all 3426
imp 3427 547
imp 3428 89
imp 3429 89
imp 232 3430
imp 3431 89
imp 3432 89
all 3433
imp 3434 89
imp 3435 89
all 3436
imp 3437 89
imp 3438 108
imp 3424 3439
imp 3388 3440
imp 3384 3441
all 3442
all 3443
= 304 1509
imp 3445 89
all 3446
imp 3447 89
imp 2717 1464
imp 3449 89
imp 3450 89
imp 232 3451
imp 3452 89
imp 3453 89
all 3454
imp 3455 89
imp 3456 89
all 3457
imp 3458 89
imp 510 2714
all 3460
all 3461
imp 3462 547
imp 3463 89
imp 3464 89
imp 232 3465
imp 3466 89
imp 3467 89
all 3468
imp 3469 89
imp 3470 89
all 3471
imp 3472 89
imp 3473 108
imp 3459 3474
imp 132 3475
imp 3448 3476
all 3477
all 3478
all 3479
spec 1495 252 1764
spec 3480 329 3481
spec 3444 17 3482
spec 3380 3231 3483
spec 3331 5 3484
imp 1253 308
imp 2006 3486
imp 108 308
imp 387 3488
all 3489
spec 125 51 1764
spec 3490 216 3491
spec 3487 252 3492
spec 102 51 1764
mp 2006 3493 3494
mp 2138 3495 1764
mp 2550 3485 3496
mp 840 3497 1764
* 112 511
s 3499
+ 3500 1
= 3501 3302
imp 3502 89
all 3503
imp 3504 89
+ 3307 3499
= 17 3506
imp 3507 89
all 3508
imp 3509 89
imp 3510 89
imp 3505 3511
imp 3512 89
imp 3513 89
imp 3296 3514
imp 3515 89
imp 3516 89
imp 232 3517
imp 3518 89
imp 3519 89
all 3520
imp 3521 89
imp 3522 89
all 3523
imp 3524 89
imp 2855 3525
imp 752 2248
all 3527
all 3528
* 112 1509
s 3530
+ 3531 1
= 3532 758
imp 3533 89
all 3534
imp 3535 89
+ 763 3530
= 17 3537
imp 3538 89
all 3539
imp 3540 89
imp 3541 89
imp 3536 3542
imp 3543 89
imp 3544 89
imp 3529 3545
imp 3546 89
imp 3547 89
imp 232 3548
imp 3549 89
imp 3550 89
all 3551
imp 3552 89
imp 3553 89
all 3554
imp 3555 89
imp 2298 3556
all 3557
spec 1248 252 1764
spec 3558 112 3559
spec 3526 1 3560
mp 1552 3561 1764
mp 3284 3498 3562
mp 3246 3563 1764
mp 3211 3235 3564
intro 3565
mp 1561 1764 1764
intro 3567
intro 3568
mp 1563 1764 3569
intro 3570
dne 3571
mp 1561 3566 3572
intro 3573
mp 1556 1764 1764
intro 3575
intro 3576
mp 1563 1764 3577
intro 3578
dne 3579
mp 1556 3574 3580
intro 3581
mp 1564 1764 1764
intro 3583
intro 3584
mp 1566 1764 3585
intro 3586
dne 3587
mp 1564 3582 3588
intro 3589
mp 1552 1764 1764
intro 3591
intro 3592
mp 1566 1764 3593
intro 3594
dne 3595
mp 1552 3590 3596
intro 3597
mp 1567 3598 1764
mp 2462 1764 3599
intro 3600
gen 3601
mp 1569 3206 3602
intro 3603
dne 3604
intro 3605
intro 3606
intro 3607
intro 3608
intro 3609
gen 3610
gen 3611
gen 3612
gen 3613
gen 3614
mp 1596 3158 3615
intro 3616
= 882 5
imp 3618 89
all 3619
imp 3620 89
imp 192 121
imp 3621 3622
spec 1344 5 1764
spec 3623 1 3624
= 1501 127
imp 3626 89
all 3627
imp 3628 89
= 1557 1837
imp 3630 89
all 3631
imp 3632 89
+ 1842 252
= 17 3634
imp 3635 89
all 3636
imp 3637 89
imp 3638 89
imp 3633 3639
imp 3640 89
imp 3641 89
imp 2325 3642
imp 3643 89
imp 3644 89
imp 232 3645
imp 3646 89
imp 3647 89
all 3648
imp 3649 89
imp 3650 89
all 3651
imp 3652 89
imp 1552 3621
imp 3653 3654
imp 3629 3655
= 2128 252
imp 3657 89
all 3658
imp 3659 89
imp 1891 2155
all 3661
all 3662
imp 3663 1911
imp 3664 89
imp 3665 89
imp 232 3666
imp 3667 89
imp 3668 89
all 3669
imp 3670 89
imp 3671 89
all 3672
imp 3673 89
imp 2855 1341
imp 3674 3675
imp 3660 3676
all 3677
= 2222 112
imp 3679 89
all 3680
imp 3681 89
= 169 2139
imp 3683 89
all 3684
imp 3685 89
imp 3686 2248
all 3687
all 3688
* 3289 5
s 3690
= 563 3691
imp 3692 89
all 3693
imp 3694 89
* 1 3691
+ 3696 127
= 17 3697
imp 3698 89
all 3699
imp 3700 89
imp 3701 89
imp 3695 3702
imp 3703 89
imp 3704 89
imp 3689 3705
imp 3706 89
imp 3707 89
imp 232 3708
imp 3709 89
imp 3710 89
all 3711
imp 3712 89
imp 3713 89
all 3714
imp 3715 89
imp 2262 1341
imp 3716 3717
imp 3682 3718
all 3719
all 3720
imp 2639 1464
imp 3722 89
imp 3723 89
imp 232 3724
imp 3725 89
imp 3726 89
all 3727
imp 3728 89
imp 3729 89
all 3730
imp 3731 89
imp 3438 1341
imp 3732 3733
imp 132 3734
all 3735
all 3736
all 3737
spec 1482 127 1764
spec 3738 112 3739
spec 3721 17 3740
spec 3678 5 3741
spec 3656 1 3742
mp 132 3743 1764
mp 1475 3744 1764
mp 558 3745 1764
mp 1341 3625 3746
spec 1973 1 1974
imp 1552 308
imp 2205 308
all 3750
spec 835 127 1764
mp 1487 3752 1764
spec 3751 17 3753
spec 3749 1 3754
mp 558 3755 1764
mp 308 3748 3756
subst 2996 1 0 1764 3058
mp 1971 3757 3758
intro 3759
mp 192 3747 3760
intro 3761
intro 3762
intro 3763
intro 3764
gen 3765
gen 3766
gen 3767
gen 3768
gen 3769
mp 1496 3617 3770
intro 3771
imp 2205 89
all 3773
imp 2298 89
all 3775
imp 3776 89
spec 1349 252 1764
spec 3777 1 3778
* 127 1
= 3780 112
imp 3781 89
all 3782
imp 3783 89
* 252 1
= 3785 5
imp 3786 89
all 3787
imp 3788 89
imp 2844 3642
imp 3790 89
imp 3791 89
imp 232 3792
imp 3793 89
imp 3794 89
all 3795
imp 3796 89
imp 3797 89
all 3798
imp 3799 89
* 395 112
s 3801
+ 3802 1
= 3803 1837
imp 3804 89
all 3805
imp 3806 89
+ 1842 3801
= 17 3808
imp 3809 89
all 3810
imp 3811 89
imp 3812 89
imp 3807 3813
imp 3814 89
imp 3815 89
imp 2844 3816
imp 3817 89
imp 3818 89
imp 232 3819
imp 3820 89
imp 3821 89
all 3822
imp 3823 89
imp 3824 89
all 3825
imp 3826 89
* 309 127
s 3828
+ 3829 1
= 3830 1897
imp 3831 89
all 3832
imp 3833 89
+ 1902 3828
= 17 3835
imp 3836 89
all 3837
imp 3838 89
imp 3839 89
imp 3834 3840
imp 3841 89
imp 3842 89
imp 2878 3843
imp 3844 89
imp 3845 89
imp 232 3846
imp 3847 89
imp 3848 89
all 3849
imp 3850 89
imp 3851 89
all 3852
imp 3853 89
* 127 5
= 3855 1
imp 2902 3856
imp 3854 3857
imp 3686 2636
all 3859
all 3860
imp 3861 3705
imp 3862 89
imp 3863 89
imp 232 3864
imp 3865 89
imp 3866 89
all 3867
imp 3868 89
imp 3869 89
all 3870
imp 3871 89
= 330 3691
imp 3873 89
all 3874
imp 3875 89
+ 3696 112
= 17 3877
imp 3878 89
all 3879
imp 3880 89
imp 3881 89
imp 3876 3882
imp 3883 89
imp 3884 89
imp 3861 3885
imp 3886 89
imp 3887 89
imp 232 3888
imp 3889 89
imp 3890 89
all 3891
imp 3892 89
imp 3893 89
all 3894
imp 3895 89
imp 3896 104
imp 3872 3897
all 3898
imp 3462 1363
imp 3900 89
imp 3901 89
imp 232 3902
imp 3903 89
imp 3904 89
all 3905
imp 3906 89
imp 3907 89
all 3908
imp 3909 89
imp 3473 104
imp 3910 3911
all 3912
all 3913
spec 1379 395 1764
spec 3914 127 3915
spec 3899 882 3916
spec 3858 17 3917
imp 1069 2248
all 3919
all 3920
* 329 5
s 3922
= 3830 3923
imp 3924 89
all 3925
imp 3926 89
* 1 3923
+ 3928 3828
= 17 3929
imp 3930 89
all 3931
imp 3932 89
imp 3933 89
imp 3927 3934
imp 3935 89
imp 3936 89
imp 3921 3937
imp 3938 89
imp 3939 89
imp 232 3940
imp 3941 89
imp 3942 89
all 3943
imp 3944 89
imp 3945 89
all 3946
imp 3947 89
+ 2139 309
= 169 3949
imp 3950 89
all 3951
imp 3952 89
imp 3953 2248
all 3954
all 3955
* 309 112
s 3957
+ 3958 1
+ 511 252
s 3960
* 3961 5
s 3962
= 3959 3963
imp 3964 89
all 3965
imp 3966 89
* 1 3963
+ 3968 3957
= 17 3969
imp 3970 89
all 3971
imp 3972 89
imp 3973 89
imp 3967 3974
imp 3975 89
imp 3976 89
imp 3956 3977
imp 3978 89
imp 3979 89
imp 232 3980
imp 3981 89
imp 3982 89
all 3983
imp 3984 89
imp 3985 89
all 3986
imp 3987 89
imp 2262 3988
+ 2232 395
= 169 3990
imp 3991 89
all 3992
imp 3993 89
imp 3994 2636
all 3995
all 3996
* 400 112
s 3998
+ 3999 1
+ 1509 127
s 4001
* 4002 5
s 4003
= 4000 4004
imp 4005 89
all 4006
imp 4007 89
* 1 4004
+ 4009 3998
= 17 4010
imp 4011 89
all 4012
imp 4013 89
imp 4014 89
imp 4008 4015
imp 4016 89
imp 4017 89
imp 3997 4018
imp 4019 89
imp 4020 89
imp 232 4021
imp 4022 89
imp 4023 89
all 4024
imp 4025 89
imp 4026 89
all 4027
imp 4028 89
imp 2763 4029
all 4030
= 1834 1897
imp 4032 89
all 4033
imp 4034 89
+ 1902 395
= 17 4036
imp 4037 89
all 4038
imp 4039 89
imp 4040 89
imp 4035 4041
imp 4042 89
imp 4043 89
imp 3663 4044
imp 4045 89
imp 4046 89
imp 232 4047
imp 4048 89
imp 4049 89
all 4050
imp 4051 89
imp 4052 89
all 4053
imp 4054 89
imp 3689 3885
imp 4056 89
imp 4057 89
imp 232 4058
imp 4059 89
imp 4060 89
all 4061
imp 4062 89
imp 4063 89
all 4064
imp 4065 89
imp 399 2714
all 4067
all 4068
imp 4069 436
imp 4070 89
imp 4071 89
imp 232 4072
imp 4073 89
imp 4074 89
all 4075
imp 4076 89
imp 4077 89
all 4078
imp 4079 89
+ 2620 395
= 169 4081
imp 4082 89
all 4083
imp 4084 89
imp 4085 2714
all 4086
all 4087
+ 2139 127
s 4089
* 4090 5
s 4091
= 1405 4092
imp 4093 89
all 4094
imp 4095 89
* 1 4092
+ 4097 1403
= 17 4098
imp 4099 89
all 4100
imp 4101 89
imp 4102 89
imp 4096 4103
imp 4104 89
imp 4105 89
imp 4088 4106
imp 4107 89
imp 4108 89
imp 232 4109
imp 4110 89
imp 4111 89
all 4112
imp 4113 89
imp 4114 89
all 4115
imp 4116 89
imp 4080 4117
all 4118
all 4119
imp 4066 4120
v n15
* 5 4122
s 4123
+ 4124 1
= 4125 258
imp 4126 89
all 4127
imp 4128 89
+ 263 4123
= 127 4130
imp 4131 89
all 4132
imp 4133 89
imp 4134 89
imp 4129 4135
imp 4136 89
imp 251 4137
imp 399 4138
all 4139
all 4140
imp 4141 436
imp 4142 89
imp 4143 89
imp 232 4144
imp 4145 89
imp 4146 89
all 4147
imp 4148 89
imp 4149 89
all 4150
imp 4151 89
imp 1399 4138
all 4153
all 4154
imp 4155 1423
imp 4156 89
imp 4157 89
imp 232 4158
imp 4159 89
imp 4160 89
all 4161
imp 4162 89
imp 4163 89
all 4164
imp 4165 89
imp 4152 4166
all 4167
all 4168
imp 2763 4169
all 4170
spec 1440 395 1764
spec 4171 252 4172
spec 4121 112 4173
mp 4055 4174 1764
spec 4031 5 4175
spec 3989 1 4176
mp 2205 4177 1764
subst 3948 1037 127 1764 4178
mp 3827 3918 4179
mp 3800 4180 1764
= 882 882
= 3780 3855
imp 4183 89
spec 4184 1 1764
refl 882
law 4186
mp 4182 4185 4187
intro 4188
subst 3789 882 17 4181 4189
mp 3784 1764 4190
intro 4191
gen 4192
mp 3774 3779 4193
intro 4194
dne 4195
mp 886 1764 4196
intro 4197
gen 4198
mp 131 1764 4199
intro 4200
dne 4201
intro 4202
intro 4203
intro 4204
gen 4205
gen 4206
gen 4207
gen 4208
gen 4209
mp 1483 3772 4210
intro 4211
imp 752 527
all 4213
all 4214
imp 4215 772
imp 4216 89
imp 4217 89
imp 232 4218
imp 4219 89
imp 4220 89
all 4221
imp 4222 89
imp 4223 89
all 4224
imp 4225 89
+ 400 748
= 169 4227
imp 4228 89
all 4229
imp 4230 89
imp 4231 527
all 4232
all 4233
+ 395 420
s 4235
* 4236 5
s 4237
= 1405 4238
imp 4239 89
all 4240
imp 4241 89
* 1 4238
+ 4243 1403
= 17 4244
imp 4245 89
all 4246
imp 4247 89
imp 4248 89
imp 4242 4249
imp 4250 89
imp 4251 89
imp 4234 4252
imp 4253 89
imp 4254 89
imp 232 4255
imp 4256 89
imp 4257 89
all 4258
imp 4259 89
imp 4260 89
all 4261
imp 4262 89
imp 4226 4263
all 4264
imp 1436 4265
all 4266
imp 236 416
all 4268
all 4269
imp 4270 343
imp 4271 89
imp 4272 89
imp 232 4273
imp 4274 89
imp 4275 89
all 4276
imp 4277 89
imp 4278 89
all 4279
imp 4280 89
+ 309 0
= 169 4282
imp 4283 89
all 4284
imp 4285 89
imp 4286 416
all 4287
all 4288
* 127 112
s 4290
+ 4291 1
+ 252 0
s 4293
* 4294 5
s 4295
= 4292 4296
imp 4297 89
all 4298
imp 4299 89
* 1 4296
+ 4301 4290
= 17 4302
imp 4303 89
all 4304
imp 4305 89
imp 4306 89
imp 4300 4307
imp 4308 89
imp 4309 89
imp 4289 4310
imp 4311 89
imp 4312 89
imp 232 4313
imp 4314 89
imp 4315 89
all 4316
imp 4317 89
imp 4318 89
all 4319
imp 4320 89
imp 4281 4321
all 4322
ind 1436
+ 400 0
= 169 4325
imp 4326 89
all 4327
imp 4328 89
imp 4329 527
all 4330
all 4331
+ 395 0
s 4333
* 4334 5
s 4335
= 330 4336
imp 4337 89
all 4338
imp 4339 89
* 1 4336
+ 4341 112
= 17 4342
imp 4343 89
all 4344
imp 4345 89
imp 4346 89
imp 4340 4347
imp 4348 89
imp 4349 89
imp 4332 4350
imp 4351 89
imp 4352 89
imp 232 4353
imp 4354 89
imp 4355 89
all 4356
imp 4357 89
imp 4358 89
all 4359
imp 4360 89
= 1 69
= 70 17
imp 236 527
all 4364
all 4365
imp 4366 343
imp 4367 89
imp 4368 89
imp 232 4369
imp 4370 89
imp 4371 89
all 4372
imp 4373 89
imp 4374 89
all 4375
imp 4376 89
imp 4377 721
spec 723 112 1764
spec 4378 1 4379
mp 4281 4380 1764
subst 2996 1 51 4381 3058
spec 53 5 1764
subst 4363 51 1 4382 4383
refl 59
law 4385
subst 4362 59 5 4384 4386
imp 1069 527
all 4388
all 4389
= 1557 3923
imp 4391 89
all 4392
imp 4393 89
+ 3928 252
= 17 4395
imp 4396 89
all 4397
imp 4398 89
imp 4399 89
imp 4394 4400
imp 4401 89
imp 4402 89
imp 4390 4403
imp 4404 89
imp 4405 89
imp 232 4406
imp 4407 89
imp 4408 89
all 4409
imp 4410 89
imp 4411 89
all 4412
imp 4413 89
+ 17 0
= 1 1783
add0 17
law 4417
refl 4415
law 4419
subst 4416 4415 17 4418 4420
subst 4414 17 4415 4421 1764
subst 4361 5 59 4387 4422
intro 4423
gen 4424
mp 4323 4324 4425
= 5 3231
imp 4427 89
imp 2076 4428
imp 4429 89
imp 4430 89
all 4431
= 169 1835
imp 4433 89
all 4434
imp 4435 89
imp 4436 1525
all 4437
all 4438
s 531
* 4440 5
s 4441
= 330 4442
imp 4443 89
all 4444
imp 4445 89
* 1 4442
+ 4447 112
= 17 4448
imp 4449 89
all 4450
imp 4451 89
imp 4452 89
imp 4446 4453
imp 4454 89
imp 4455 89
imp 4439 4456
imp 4457 89
imp 4458 89
imp 232 4459
imp 4460 89
imp 4461 89
all 4462
imp 4463 89
imp 4464 89
all 4465
imp 4466 89
* 1 395
= 5 4468
imp 4469 89
imp 2512 4470
imp 4471 89
imp 4472 89
all 4473
imp 4474 89
imp 4467 4475
imp 752 2155
all 4477
all 4478
imp 4479 772
imp 4480 89
imp 4481 89
imp 232 4482
imp 4483 89
imp 4484 89
all 4485
imp 4486 89
imp 4487 89
all 4488
imp 4489 89
* 1 309
= 5 4491
imp 4492 89
imp 2262 4493
imp 4494 89
imp 4495 89
all 4496
imp 4497 89
imp 4490 4498
all 4499
spec 808 127 1764
spec 4500 5 4501
spec 4476 1 4502
mp 4226 4503 1764
+ 511 1835
= 169 4505
imp 4506 89
all 4507
imp 4508 89
imp 4509 1525
all 4510
all 4511
* 395 127
s 4513
+ 4514 1
+ 309 531
s 4516
* 4517 5
s 4518
= 4515 4519
imp 4520 89
all 4521
imp 4522 89
* 1 4519
+ 4524 4513
= 17 4525
imp 4526 89
all 4527
imp 4528 89
imp 4529 89
imp 4523 4530
imp 4531 89
imp 4532 89
imp 4512 4533
imp 4534 89
imp 4535 89
imp 232 4536
imp 4537 89
imp 4538 89
all 4539
imp 4540 89
imp 4541 89
all 4542
imp 4543 89
+ 1509 1895
= 169 4545
imp 4546 89
all 4547
imp 4548 89
imp 4549 2155
all 4550
all 4551
s 4227
* 4553 5
s 4554
= 330 4555
imp 4556 89
all 4557
imp 4558 89
* 1 4555
+ 4560 112
= 17 4561
imp 4562 89
all 4563
imp 4564 89
imp 4565 89
imp 4559 4566
imp 4567 89
imp 4568 89
imp 4552 4569
imp 4570 89
imp 4571 89
imp 232 4572
imp 4573 89
imp 4574 89
all 4575
imp 4576 89
imp 4577 89
all 4578
imp 4579 89
* 882 252
* 3855 395
= 4582 1
* 112 3231
* 127 691
= 4585 3780
refl 5
law 4587
subst 1670 5 3231 1764 4588
refl 4584
law 4590
subst 4586 3231 5 4589 4591
* 1 1219
= 1 4585
= 4585 1
* 798 252
* 452 1
* 5 3780
= 4597 4598
spec 86 1 1764
spec 85 112 4600
spec 4599 252 4601
= 4582 4468
* 1 127
= 3780 4604
spec 66 112 1764
spec 4605 1 4606
refl 4581
law 4608
subst 4603 882 798 4607 4609
= 1 4582
* 3855 1
* 127 59
= 4612 4613
* 252 5
* 4615 1
* 252 59
= 4616 4617
all 4618
spec 86 112 1764
spec 4619 1 4620
spec 4614 252 4621
subst 4611 4581 4584 4622 4609
subst 4595 4581 4596 4610 4623
subst 4595 4596 4593 4602 4624
subst 4594 4584 4593 4625 4591
subst 4583 4596 4593 4602 4610
subst 4583 4593 4584 4626 4627
subst 4583 4584 148 4592 4628
imp 1069 2155
all 4630
all 4631
* 3828 511
s 4633
+ 4634 1
= 4635 3923
imp 4636 89
all 4637
imp 4638 89
+ 3928 4633
= 17 4640
imp 4641 89
all 4642
imp 4643 89
imp 4644 89
imp 4639 4645
imp 4646 89
imp 4647 89
imp 4632 4648
imp 4649 89
imp 4650 89
imp 232 4651
imp 4652 89
imp 4653 89
all 4654
imp 4655 89
imp 4656 89
all 4657
imp 4658 89
s 133
+ 127 168
+ 252 112
s 4662
= 4663 1
+ 17 127
+ 51 4665
+ 252 329
= 1 4667
= 4667 1
+ 51 17
+ 127 4670
+ 252 1772
= 4672 1
+ 51 133
+ 51 4662
= 4675 304
+ 1 252
= 1501 4677
spec 15 127 1764
spec 4678 17 4679
refl 4674
law 4681
subst 4676 133 4665 4680 4682
+ 252 304
+ 51 1501
= 4684 4685
+ 395 8
+ 5 2128
= 4687 4688
all 4689
spec 34 127 1764
spec 4690 51 4691
spec 4686 17 4692
subst 4673 4674 4666 4683 4693
= 4667 1501
= 329 1
+ 17 51
+ 1 112
= 113 4698
spec 15 17 1764
spec 4699 51 4700
= 1 1767
= 1767 1
s 4415
= 1784 193
refl 4704
law 4706
subst 4705 4415 17 4418 4707
addS 17 0
law 4709
subst 4703 4704 168 4708 4710
refl 4697
law 4712
subst 4702 4697 168 4711 4713
subst 4696 4697 4670 4701 4714
refl 4661
law 4716
subst 4695 168 4670 4715 4717
subst 4669 4671 4666 4694 4718
subst 4668 4661 4666 4719 4717
+ 4665 51
+ 112 252
+ 4722 51
= 4723 1
+ 51 127
+ 17 4725
+ 112 304
+ 51 113
= 4727 4728
+ 127 8
+ 5 128
= 4730 4731
all 4732
spec 34 17 1764
spec 4733 51 4734
spec 4729 127 4735
+ 17 1773
+ 252 51
+ 112 4738
= 4739 113
spec 4678 51 4679
refl 4737
law 4742
subst 4740 1773 4725 4741 4743
+ 4722 1
+ 112 1501
= 4745 4746
+ 127 5
+ 4748 1
= 4749 4730
all 4750
spec 23 17 1764
spec 4751 127 4752
spec 4747 51 4753
subst 4724 4737 4726 4744 4754
subst 4724 4726 4666 4736 4755
s 4665
= 1 4723
+ 4665 0
s 4759
+ 4722 0
s 4761
= 4762 193
add0 4665
law 4764
refl 4760
law 4766
subst 4763 4759 4665 4765 4767
addS 4665 0
law 4769
subst 4724 4760 4757 4768 4770
refl 4721
law 4772
subst 4758 4721 4757 4771 4773
= 4663 193
refl 4660
law 4776
subst 4775 133 4665 4680 4777
subst 4664 4757 4721 4774 4778
subst 4664 4721 4666 4756 4779
subst 4664 4666 4661 4720 4780
+ 511 309
= 169 4782
imp 4783 89
all 4784
imp 4785 89
imp 4786 1525
all 4787
all 4788
+ 309 252
s 4790
* 4791 5
s 4792
= 3803 4793
imp 4794 89
all 4795
imp 4796 89
* 1 4793
+ 4798 3801
= 17 4799
imp 4800 89
all 4801
imp 4802 89
imp 4803 89
imp 4797 4804
imp 4805 89
imp 4806 89
imp 4789 4807
imp 4808 89
imp 4809 89
imp 232 4810
imp 4811 89
imp 4812 89
all 4813
imp 4814 89
imp 4815 89
all 4816
imp 4817 89
+ 1509 400
= 169 4819
imp 4820 89
all 4821
imp 4822 89
imp 4823 2155
all 4824
all 4825
s 1395
* 4827 5
s 4828
= 330 4829
imp 4830 89
all 4831
imp 4832 89
* 1 4829
+ 4834 112
= 17 4835
imp 4836 89
all 4837
imp 4838 89
imp 4839 89
imp 4833 4840
imp 4841 89
imp 4842 89
imp 4826 4843
imp 4844 89
imp 4845 89
imp 232 4846
imp 4847 89
imp 4848 89
all 4849
imp 4850 89
imp 4851 89
all 4852
imp 4853 89
s 4819
= 169 4855
imp 4856 89
all 4857
imp 4858 89
imp 4859 2155
all 4860
all 4861
s 4827
* 4863 5
s 4864
= 3501 4865
imp 4866 89
all 4867
imp 4868 89
* 1 4865
+ 4870 3499
= 17 4871
imp 4872 89
all 4873
imp 4874 89
imp 4875 89
imp 4869 4876
imp 4877 89
imp 4878 89
imp 4862 4879
imp 4880 89
imp 4881 89
imp 232 4882
imp 4883 89
imp 4884 89
all 4885
imp 4886 89
imp 4887 89
all 4888
imp 4889 89
imp 4854 4890
spec 3558 133 3559
spec 4891 882 4892
= 3959 4829
imp 4894 89
all 4895
imp 4896 89
+ 4834 3957
= 17 4898
imp 4899 89
all 4900
imp 4901 89
imp 4902 89
imp 4897 4903
imp 4904 89
imp 4905 89
imp 4826 4906
imp 4907 89
imp 4908 89
imp 232 4909
imp 4910 89
imp 4911 89
all 4912
imp 4913 89
imp 4914 89
all 4915
imp 4916 89
imp 2512 4917
spec 4918 1 1764
mp 2076 4919 1764
mp 4818 4893 4920
subst 4659 4660 4661 4781 4921
subst 4580 4581 148 4629 4922
intro 4923
mp 4427 1764 1764
intro 4925
intro 4926
mp 4429 1764 4927
intro 4928
dne 4929
mp 4427 4924 4930
intro 4931
mp 2076 1764 1764
intro 4933
intro 4934
mp 4429 1764 4935
intro 4936
dne 4937
mp 2076 4932 4938
intro 4939
mp 4430 4940 1764
mp 4544 1764 4941
intro 4942
gen 4943
mp 4432 4504 4944
intro 4945
dne 4946
intro 4947
gen 4948
intro 4949
gen 4950
mp 4267 4426 4951
intro 4952
gen 4953
gen 4954
gen 4955
mp 1441 4212 4956
intro 4957
imp 4436 416
all 4959
all 4960
= 563 4442
imp 4962 89
all 4963
imp 4964 89
+ 4447 127
= 17 4966
imp 4967 89
all 4968
imp 4969 89
imp 4970 89
imp 4965 4971
imp 4972 89
imp 4973 89
imp 4961 4974
imp 4975 89
imp 4976 89
imp 232 4977
imp 4978 89
imp 4979 89
all 4980
imp 4981 89
imp 4982 89
all 4983
imp 4984 89
imp 4961 4456
imp 4986 89
imp 4987 89
imp 232 4988
imp 4989 89
imp 4990 89
all 4991
imp 4992 89
imp 4993 89
all 4994
imp 4995 89
imp 4996 104
imp 4985 4997
all 4998
all 4999
imp 1378 5000
all 5001
= 563 219
imp 5003 89
all 5004
imp 5005 89
+ 224 127
= 17 5007
imp 5008 89
all 5009
imp 5010 89
imp 5011 89
imp 5006 5012
imp 5013 89
imp 5014 89
imp 328 5015
imp 5016 89
imp 5017 89
imp 232 5018
imp 5019 89
imp 5020 89
all 5021
imp 5022 89
imp 5023 89
all 5024
imp 5025 89
imp 354 104
imp 5026 5027
all 5028
all 5029
ind 1378
imp 4281 721
spec 723 17 1764
spec 5032 1 5033
mp 354 5034 1764
subst 2996 1 51 5035 3058
spec 5032 5 5033
mp 5026 5037 1764
subst 1769 51 1 5036 5038
intro 5039
intro 5040
gen 5041
gen 5042
mp 5030 5031 5043
= 17 4604
imp 5045 89
imp 2048 5046
imp 5047 89
imp 5048 89
all 5049
imp 3250 527
all 5051
all 5052
= 330 3259
imp 5054 89
all 5055
imp 5056 89
+ 3264 112
= 17 5058
imp 5059 89
all 5060
imp 5061 89
imp 5062 89
imp 5057 5063
imp 5064 89
imp 5065 89
imp 5053 5066
imp 5067 89
imp 5068 89
imp 232 5069
imp 5070 89
imp 5071 89
all 5072
imp 5073 89
imp 5074 89
all 5075
imp 5076 89
imp 2336 4428
imp 5078 89
imp 5079 89
all 5080
imp 5081 89
imp 5077 5082
imp 752 1525
all 5084
all 5085
imp 5086 772
imp 5087 89
imp 5088 89
imp 232 5089
imp 5090 89
imp 5091 89
all 5092
imp 5093 89
imp 5094 89
all 5095
imp 5096 89
imp 2169 4470
imp 5098 89
imp 5099 89
all 5100
imp 5101 89
imp 5097 5102
all 5103
spec 808 112 1764
spec 5104 17 5105
spec 5083 5 5106
mp 4985 5107 1764
= 17 3231
imp 5109 89
imp 2336 5110
imp 5111 89
imp 5112 89
all 5113
= 563 3259
imp 5115 89
all 5116
imp 5117 89
+ 3264 127
= 17 5119
imp 5120 89
all 5121
imp 5122 89
imp 5123 89
imp 5118 5124
imp 5125 89
imp 5126 89
imp 5053 5127
imp 5128 89
imp 5129 89
imp 232 5130
imp 5131 89
imp 5132 89
all 5133
imp 5134 89
imp 5135 89
all 5136
imp 5137 89
imp 3293 1525
all 5139
all 5140
= 330 3302
imp 5142 89
all 5143
imp 5144 89
+ 3307 112
= 17 5146
imp 5147 89
all 5148
imp 5149 89
imp 5150 89
imp 5145 5151
imp 5152 89
imp 5153 89
imp 5141 5154
imp 5155 89
imp 5156 89
imp 232 5157
imp 5158 89
imp 5159 89
all 5160
imp 5161 89
imp 5162 89
all 5163
imp 5164 89
imp 3663 2891
imp 5166 89
imp 5167 89
imp 232 5168
imp 5169 89
imp 5170 89
all 5171
imp 5172 89
imp 5173 89
all 5174
imp 5175 89
imp 5176 4470
imp 5177 89
imp 5178 89
all 5179
imp 5180 89
imp 5165 5181
spec 4500 112 4501
spec 5182 5 5183
mp 5138 5184 1764
= 112 17
= 127 1
* 17 395
= 5188 1
mp 5109 1764 1764
intro 5190
intro 5191
mp 5111 1764 5192
intro 5193
dne 5194
subst 2014 17 3231 5195 2016
= 5188 4468
= 563 1837
imp 5198 89
all 5199
imp 5200 89
+ 1842 127
= 17 5202
imp 5203 89
all 5204
imp 5205 89
imp 5206 89
imp 5201 5207
imp 5208 89
imp 5209 89
imp 2325 5210
imp 5211 89
imp 5212 89
imp 232 5213
imp 5214 89
imp 5215 89
all 5216
imp 5217 89
imp 5218 89
all 5219
imp 5220 89
= 1557 1897
imp 5222 89
all 5223
imp 5224 89
+ 1902 252
= 17 5226
imp 5227 89
all 5228
imp 5229 89
imp 5230 89
imp 5225 5231
imp 5232 89
imp 5233 89
imp 3663 5234
imp 5235 89
imp 5236 89
imp 232 5237
imp 5238 89
imp 5239 89
all 5240
imp 5241 89
imp 5242 89
all 5243
imp 5244 89
imp 5176 1769
imp 5245 5246
imp 4066 104
imp 3716 5248
all 5249
spec 5250 5 1764
spec 5247 1 5251
= 112 253
imp 5253 89
imp 5221 5254
mp 5221 1764 1764
intro 5256
intro 5257
mp 5255 1764 5258
intro 5259
dne 5260
mp 5221 5252 5261
mp 2336 1764 1764
intro 5263
intro 5264
mp 5111 1764 5265
intro 5266
dne 5267
mp 2336 5262 5268
refl 253
law 5270
subst 5197 5 1 5269 5271
subst 5189 3231 17 5196 5272
mp 5253 1764 1764
intro 5274
intro 5275
mp 5255 1764 5276
intro 5277
dne 5278
subst 5187 253 17 5273 5279
mp 5186 1764 5280
intro 5281
gen 5282
mp 5114 5185 5283
intro 5284
dne 5285
mp 37 1764 5286
intro 5287
gen 5288
mp 5050 5108 5289
intro 5290
dne 5291
intro 5292
intro 5293
gen 5294
gen 5295
intro 5296
gen 5297
mp 5002 5044 5298
gen 5299
mp 1380 4958 5300
intro 5301
imp 783 89
all 5303
imp 5304 89
imp 1348 5305
all 5306
imp 720 89
all 5308
imp 5309 89
ind 1348
spec 5308 51 1764
spec 287 1 1764
mp 287 5312 5313
intro 5314
mp 5310 5311 5315
imp 4996 89
all 5317
imp 5318 89
* 1 17
spec 5317 5320 1764
* 112 395
s 5322
+ 5323 1
= 5324 4442
imp 5325 89
all 5326
imp 5327 89
+ 4447 5322
= 17 5329
imp 5330 89
all 5331
imp 5332 89
imp 5333 89
imp 5328 5334
imp 5335 89
imp 5336 89
imp 4961 5337
imp 5338 89
imp 5339 89
imp 232 5340
imp 5341 89
imp 5342 89
all 5343
imp 5344 89
imp 5345 89
all 5346
imp 5347 89
imp 797 5348
* 112 309
s 5350
+ 5351 1
= 5352 758
imp 5353 89
all 5354
imp 5355 89
+ 763 5350
= 17 5357
imp 5358 89
all 5359
imp 5360 89
imp 5361 89
imp 5356 5362
imp 5363 89
imp 5364 89
imp 4215 5365
imp 5366 89
imp 5367 89
imp 232 5368
imp 5369 89
imp 5370 89
all 5371
imp 5372 89
imp 5373 89
all 5374
imp 5375 89
imp 1394 5376
all 5377
spec 1248 17 1764
spec 5378 5 5379
spec 5349 1 5380
mp 831 5381 1764
mp 1245 5321 5382
intro 5383
mp 5319 1764 5384
intro 5385
gen 5386
mp 1347 1764 5387
intro 5388
dne 5389
intro 5390
gen 5391
mp 5307 5316 5392
gen 5393
mp 1350 5302 5394
intro 5395
+ 148 1
= 5397 17
imp 5398 89
all 5399
imp 5400 89
= 113 148
imp 5402 89
all 5403
imp 5404 89
= 128 146
imp 5406 89
all 5407
imp 5408 89
= 147 5
imp 5410 89
all 5411
imp 5412 89
imp 5413 1117
imp 5409 5414
= 1501 17
imp 5416 89
all 5417
imp 5418 89
imp 108 2983
imp 5419 5420
all 5421
spec 125 17 1764
spec 5422 70 5423
spec 5415 5 5424
= 128 3855
imp 5426 89
all 5427
imp 5428 89
imp 308 5429
spec 903 17 1764
spec 5430 1 5431
spec 2967 1 2968
spec 97 1 1764
mp 97 5433 5434
subst 191 0 1 1764 2973
mp 191 1764 5436
intro 5437
mp 1972 5435 5438
mp 308 5432 5439
mp 5405 5425 5440
= 148 1
imp 5442 5413
spec 110 70 1764
spec 5443 5 5444
mp 1338 5445 1764
mp 5401 5441 5446
intro 5447
* 17 0
mul0 17
law 5450
= 148 882
refl 70
law 5453
subst 5452 1 0 1764 5454
subst 5442 5449 0 5451 5455
= 1 148
subst 5457 70 5 1764 5454
subst 1769 70 0 5456 5458
mp 393 1764 5459
intro 5460
mp 192 5448 5461
mp 117 1764 5462
intro 5463
gen 5464
mp 1340 1764 5465
intro 5466
dne 5467
intro 5468
intro 5469
gen 5470
gen 5471
mp 1345 5396 5472
intro 5473
imp 296 89
spec 198 1 1764
mp 192 5476 1764
imp 1642 89
all 5478
imp 5479 89
= 330 691
imp 5481 89
all 5482
imp 5483 89
imp 5484 89
imp 451 5485
imp 5486 89
imp 5487 89
imp 2112 5488
imp 5489 89
imp 5490 89
all 5491
imp 5492 89
imp 387 5493
imp 1500 5494
imp 5495 89
imp 394 5496
imp 5497 89
imp 5498 89
imp 2098 5499
imp 5500 89
imp 5501 89
all 5502
imp 5503 89
subst 1670 5 193 1764 4588
= 1265 691
imp 5506 89
all 5507
imp 5508 89
imp 5509 89
imp 1263 5510
imp 5511 89
imp 5512 89
imp 2112 5513
imp 5514 89
imp 5515 89
all 5516
imp 5517 89
imp 1259 5518
imp 1500 5519
imp 5520 89
imp 1255 5521
imp 5522 89
imp 5523 89
imp 2098 5524
imp 5525 89
imp 5526 89
all 5527
imp 5528 89
spec 1291 17 1764
imp 391 89
imp 1117 89
= 7 127
imp 5533 89
all 5534
imp 5535 89
imp 5532 5536
spec 486 17 1764
spec 5537 51 5538
mp 5531 5539 1764
mp 383 5530 5540
spec 5529 1 5541
subst 5504 193 5 5505 5542
mp 5480 1764 5543
intro 5544
gen 5545
mp 196 5477 5546
intro 5547
dne 5548
mp 1335 1764 5549
intro 5550
spec 1333 0 1764
imp 391 297
imp 4281 863
imp 5554 89
imp 5555 89
all 5556
imp 5557 89
imp 308 5558
imp 383 5559
imp 5560 89
imp 299 5561
imp 5562 89
imp 5563 89
imp 5553 5564
imp 5565 89
spec 1328 5 1764
subst 5566 0 1 3758 5567
mp 376 5552 5568
intro 5569
mp 1335 1764 5570
intro 5571
mp 192 5551 5572
intro 5573
dne 5574
mp 1335 1764 5575
intro 5576
imp 391 5566
spec 1331 5 1764
spec 5578 1 5579
mp 296 5580 1764
mp 376 5552 5581
intro 5582
mp 1335 1764 5583
intro 5584
mp 5475 5577 5585
intro 5586
dne 5587
gen 5588
gen 5589
mp 1337 5474 5590
intro 5591
intro 2973
mp 298 1764 5593
mp 299 1764 5593
spec 181 51 1764
imp 121 1253
imp 383 5597
imp 108 1253
imp 303 5599
all 5600
spec 125 216 1764
spec 5601 5 5602
spec 5598 51 5603
mp 303 5604 1764
mp 296 5605 1764
mp 1681 5596 5606
intro 5607
dne 5608
intro 5609
intro 5610
mp 370 5595 5611
intro 5612
mp 373 5594 5613
intro 5614
intro 5615
gen 5616
gen 5617
mp 1332 5592 5618
intro 5619
mp 1297 1764 5593
mp 1298 1764 5593
spec 181 0 1764
= 2 0
imp 5624 89
all 5625
imp 5626 89
imp 97 308
imp 1302 5628
spec 3490 0 3491
spec 5629 0 5630
mp 1302 5631 1764
spec 92 0 1764
mp 5627 5632 5633
mp 1302 5623 5634
intro 5635
dne 5636
intro 5637
intro 5638
mp 1322 5622 5639
intro 5640
mp 1325 5621 5641
intro 5642
gen 5643
mp 1329 5620 5644
intro 5645
s 6
= 5647 0
imp 5648 191
= 304 256
imp 5650 89
all 5651
imp 5652 89
= 8 1264
imp 5654 89
all 5655
imp 5656 89
s 1264
+ 5658 1
= 5659 452
imp 5660 89
all 5661
imp 5662 89
imp 5663 89
imp 5657 5664
imp 5665 89
imp 5666 89
imp 447 5667
imp 5668 89
imp 5669 89
all 5670
imp 5671 89
imp 5653 5672
imp 383 5673
imp 5674 89
imp 5649 5675
imp 5676 89
imp 5677 89
imp 392 5678
imp 5679 89
imp 5680 89
all 5681
imp 5682 89
imp 1289 5683
all 5684
= 51 0
imp 5686 191
= 304 51
imp 5688 89
all 5689
imp 5690 89
= 217 355
imp 5692 89
all 5693
imp 5694 89
imp 5695 89
imp 1296 5696
imp 5697 89
imp 5698 89
imp 831 5699
imp 5700 89
imp 5701 89
all 5702
imp 5703 89
imp 5691 5704
imp 303 5705
imp 5706 89
imp 5687 5707
imp 5708 89
imp 5709 89
imp 1597 5710
imp 5711 89
imp 5712 89
all 5713
imp 5714 89
ind 1289
imp 5686 297
= 217 1307
imp 5718 89
all 5719
imp 5720 89
imp 5721 89
imp 1296 5722
imp 5723 89
imp 5724 89
imp 720 5725
imp 5726 89
imp 5727 89
all 5728
imp 5729 89
imp 5691 5730
imp 1253 5731
imp 5732 89
imp 5717 5733
imp 5734 89
imp 5735 89
imp 1297 5736
imp 5737 89
spec 5713 0 1764
spec 378 1 1764
spec 377 51 5740
mp 1253 5741 1764
mp 5738 5739 5742
intro 5743
mp 5715 5716 5744
= 256 0
imp 5746 191
= 304 1264
imp 5748 89
all 5749
imp 5750 89
= 8 756
imp 5752 89
all 5753
imp 5754 89
s 756
+ 5756 1
= 5757 253
imp 5758 89
all 5759
imp 5760 89
imp 5761 89
imp 5755 5762
imp 5763 89
imp 5764 89
imp 1394 5765
imp 5766 89
imp 5767 89
all 5768
imp 5769 89
imp 5751 5770
imp 495 5771
imp 5772 89
imp 5747 5773
imp 5774 89
imp 5775 89
imp 1628 5776
imp 5777 89
imp 5778 89
all 5779
imp 5780 89
= 304 329
imp 5782 89
all 5783
imp 5784 89
= 168 0
imp 5786 191
= 8 420
imp 5788 89
all 5789
imp 5790 89
+ 756 1
= 5792 253
imp 5793 89
all 5794
imp 5795 89
imp 5796 89
imp 5791 5797
imp 5798 89
imp 5799 89
imp 1394 5800
imp 5801 89
imp 5802 89
all 5803
imp 5804 89
imp 5785 5805
imp 495 5806
imp 5807 89
imp 5787 5808
imp 5809 89
imp 5810 89
imp 1628 5811
imp 5812 89
imp 5813 5805
imp 5785 5814
imp 495 5815
imp 5501 5493
imp 387 5817
imp 1500 5818
all 5819
spec 478 17 1764
spec 5820 6 5821
spec 5816 1 5822
mp 383 5823 1764
spec 483 5 1764
mp 1259 5824 5825
mp 1286 5826 1764
= 1264 0
imp 5828 191
= 304 756
imp 5830 89
all 5831
imp 5832 89
= 8 4440
imp 5834 89
all 5835
imp 5836 89
s 4440
+ 5838 1
= 5839 691
imp 5840 89
all 5841
imp 5842 89
imp 5843 89
imp 5837 5844
imp 5845 89
imp 5846 89
imp 2112 5847
imp 5848 89
imp 5849 89
all 5850
imp 5851 89
imp 5833 5852
imp 1500 5853
imp 5854 89
imp 5829 5855
imp 5856 89
imp 5857 89
imp 2098 5858
imp 5859 89
imp 5860 89
all 5861
imp 5862 89
imp 503 1254
imp 5746 1254
imp 4436 527
all 5866
all 5867
imp 5868 4456
imp 5869 89
imp 5870 89
imp 232 5871
imp 5872 89
imp 5873 89
all 5874
imp 5875 89
imp 5876 89
all 5877
imp 5878 89
imp 5879 5765
imp 5880 89
imp 5881 89
all 5882
imp 5883 89
imp 5751 5884
imp 495 5885
imp 5886 89
imp 5865 5887
imp 5888 89
imp 5889 89
imp 5864 5890
imp 5891 89
spec 5861 6 1764
imp 1505 5786
imp 191 5786
imp 3253 5066
imp 5896 89
imp 5897 89
imp 232 5898
imp 5899 89
imp 5900 89
all 5901
imp 5902 89
imp 5903 89
all 5904
imp 5905 89
imp 5906 2344
imp 5907 89
imp 5908 89
all 5909
imp 5910 89
imp 308 5911
imp 1500 5912
imp 5913 89
imp 5895 5914
imp 5915 89
imp 5916 89
imp 5894 5917
imp 5918 89
+ 452 1
= 5920 1264
imp 5921 89
all 5922
imp 5923 89
* 17 252
+ 5925 1
= 5926 5
imp 5927 89
all 5928
imp 5929 89
= 8 5925
imp 5931 89
all 5932
imp 5933 89
= 452 1
imp 5934 5935
imp 5930 5936
spec 214 798 1764
spec 5937 256 5938
= 5757 5
imp 5940 89
all 5941
imp 5942 89
imp 5943 89
imp 5944 5755
spec 490 256 1764
spec 5945 798 5946
mp 5664 5947 1764
mp 5924 5939 5948
mp 1269 5949 1764
imp 752 416
all 5951
all 5952
= 5324 758
imp 5954 89
all 5955
imp 5956 89
+ 763 5322
= 17 5958
imp 5959 89
all 5960
imp 5961 89
imp 5962 89
imp 5957 5963
imp 5964 89
imp 5965 89
imp 5953 5966
imp 5967 89
imp 5968 89
imp 232 5969
imp 5970 89
imp 5971 89
all 5972
imp 5973 89
imp 5974 89
all 5975
imp 5976 89
imp 5879 5919
imp 1500 5978
spec 2383 6 2384
spec 5979 798 5980
mp 495 5981 1764
= 5352 4442
imp 5983 89
all 5984
imp 5985 89
+ 4447 5350
= 17 5987
imp 5988 89
all 5989
imp 5990 89
imp 5991 89
imp 5986 5992
imp 5993 89
imp 5994 89
imp 5868 5995
imp 5996 89
imp 5997 89
imp 232 5998
imp 5999 89
imp 6000 89
all 6001
imp 6002 89
imp 6003 89
all 6004
imp 6005 89
imp 558 6006
= 3256 758
imp 6008 89
all 6009
imp 6010 89
+ 763 3254
= 17 6012
imp 6013 89
all 6014
imp 6015 89
imp 6016 89
imp 6011 6017
imp 6018 89
imp 6019 89
imp 5086 6020
imp 6021 89
imp 6022 89
imp 232 6023
imp 6024 89
imp 6025 89
all 6026
imp 6027 89
imp 6028 89
all 6029
imp 6030 89
imp 2112 6031
all 6032
spec 1248 112 1764
spec 6033 5 6034
spec 6007 1 6035
mp 447 6036 1764
mp 5977 5982 6037
subst 5919 798 256 5950 6038
mp 5892 5893 6039
intro 6040
mp 5863 1764 6041
intro 6042
imp 5746 393
imp 558 5765
imp 6045 89
imp 6046 89
all 6047
imp 6048 89
imp 5751 6049
imp 495 6050
imp 6051 89
imp 6044 6052
imp 6053 89
imp 6054 89
imp 504 6055
imp 6056 89
spec 5861 5 1764
imp 5828 505
imp 1552 5847
imp 6060 89
imp 6061 89
all 6062
imp 6063 89
imp 5833 6064
imp 1500 6065
imp 6066 89
imp 6059 6067
imp 6068 89
imp 6069 89
imp 1506 6070
imp 6071 89
imp 5761 6072
imp 5755 6073
imp 558 6074
imp 5833 6075
imp 1500 6076
= 304 4440
imp 6078 89
all 6079
imp 6080 89
= 756 0
imp 6082 393
= 8 3257
imp 6084 89
all 6085
imp 6086 89
s 3257
+ 6088 1
= 6089 310
imp 6090 89
all 6091
imp 6092 89
imp 6093 89
imp 6087 6094
imp 6095 89
imp 6096 89
imp 2169 6097
imp 6098 89
imp 6099 89
all 6100
imp 6101 89
imp 6081 6102
imp 2138 6103
imp 6104 89
imp 6083 6105
imp 6106 89
imp 6107 89
imp 2133 6108
imp 6109 89
imp 5843 6110
imp 5837 6111
imp 2112 6112
imp 6081 6113
imp 2138 6114
all 6115
imp 2426 2283
imp 451 6117
imp 2205 6118
imp 499 6119
imp 2231 6120
all 6121
all 6122
spec 592 112 1764
spec 6123 256 6124
spec 6116 5 6125
spec 6077 1 6126
mp 495 6127 1764
spec 483 168 1764
mp 5751 6128 6129
mp 447 6130 1764
= 330 1264
imp 6132 89
all 6133
imp 6134 89
= 25 420
imp 6136 89
all 6137
imp 6138 89
imp 1586 108
imp 6139 6140
spec 125 1 1764
spec 124 168 6142
spec 6141 256 6143
mp 1263 6144 1764
spec 102 168 1764
mp 6135 6145 6146
mp 5657 6131 6147
mp 5663 6148 1764
mp 6057 6058 6149
intro 6150
mp 5863 1764 6151
intro 6152
mp 5664 6043 6153
intro 6154
dne 6155
intro 6156
mp 1269 1764 1764
intro 6158
intro 6159
mp 1271 1764 6160
intro 6161
dne 6162
mp 1269 6157 6163
intro 6164
mp 1263 1764 1764
intro 6166
intro 6167
mp 1271 1764 6168
intro 6169
dne 6170
mp 1263 6165 6171
intro 6172
mp 1272 1764 1764
intro 6174
intro 6175
mp 1274 1764 6176
intro 6177
dne 6178
mp 1272 6173 6179
intro 6180
mp 447 1764 1764
intro 6182
intro 6183
mp 1274 1764 6184
intro 6185
dne 6186
mp 447 6181 6187
intro 6188
mp 1275 6189 1764
mp 5863 1764 6190
intro 6191
gen 6192
mp 1277 5827 6193
intro 6194
dne 6195
mp 5781 1764 6196
intro 6197
gen 6198
mp 1288 1764 6199
intro 6200
dne 6201
intro 6202
gen 6203
mp 5685 5745 6204
intro 6205
gen 6206
mp 1292 5646 6207
intro 6208
* 127 395
s 6210
+ 6211 1
= 6212 4442
imp 6213 89
all 6214
imp 6215 89
+ 4447 6210
= 17 6217
imp 6218 89
all 6219
imp 6220 89
imp 6221 89
imp 6216 6222
imp 6223 89
imp 6224 89
imp 4961 6225
imp 6226 89
imp 6227 89
imp 232 6228
imp 6229 89
imp 6230 89
all 6231
imp 6232 89
imp 6233 89
all 6234
imp 6235 89
* 252 309
s 6237
+ 6238 1
= 6239 3259
imp 6240 89
all 6241
imp 6242 89
+ 3264 6237
= 17 6244
imp 6245 89
all 6246
imp 6247 89
imp 6248 89
imp 6243 6249
imp 6250 89
imp 6251 89
imp 5053 6252
imp 6253 89
imp 6254 89
imp 232 6255
imp 6256 89
imp 6257 89
all 6258
imp 6259 89
imp 6260 89
all 6261
imp 6262 89
= 7 958
imp 6264 89
all 6265
imp 6266 89
* 1 958
+ 6268 5
= 395 6269
imp 6270 89
all 6271
imp 6272 89
imp 6273 89
imp 6267 6274
imp 6275 89
imp 6276 251
imp 3250 6277
all 6278
all 6279
imp 6280 89
imp 6251 6281
imp 6282 89
imp 6283 89
all 6284
imp 6285 89
imp 6286 89
all 6287
imp 1084 251
imp 3293 6289
all 6290
all 6291
imp 6292 89
imp 5153 6293
imp 6294 89
imp 6295 89
all 6296
imp 6297 89
imp 6298 89
all 6299
imp 6300 89
* 17 127
= 511 1154
imp 6303 89
all 6304
imp 6305 89
imp 6306 89
imp 1152 6307
imp 6308 89
imp 6309 251
imp 399 6310
all 6311
all 6312
imp 6313 89
imp 435 6314
imp 6315 89
imp 6316 89
all 6317
imp 6318 89
imp 6319 89
all 6320
imp 6321 89
all 6322
all 6323
spec 1177 5 1764
spec 6324 1 6325
spec 1175 329 6326
spec 6301 6302 6327
* 395 400
s 6329
+ 6330 1
= 6331 3302
imp 6332 89
all 6333
imp 6334 89
+ 3307 6329
= 17 6336
imp 6337 89
all 6338
imp 6339 89
imp 6340 89
imp 6335 6341
imp 6342 89
imp 6343 89
imp 5141 6344
imp 6345 89
imp 6346 89
imp 232 6347
imp 6348 89
imp 6349 89
all 6350
imp 6351 89
imp 6352 89
all 6353
imp 6354 89
imp 3344 2155
all 6356
all 6357
* 309 511
s 6359
+ 6360 1
= 6361 3350
imp 6362 89
all 6363
imp 6364 89
+ 3355 6359
= 17 6366
imp 6367 89
all 6368
imp 6369 89
imp 6370 89
imp 6365 6371
imp 6372 89
imp 6373 89
imp 6358 6374
imp 6375 89
imp 6376 89
imp 232 6377
imp 6378 89
imp 6379 89
all 6380
imp 6381 89
imp 6382 89
all 6383
imp 6384 89
= 112 225
imp 6386 89
all 6387
imp 6388 89
imp 6389 89
imp 223 6390
imp 6391 89
= 252 244
imp 6393 89
all 6394
imp 6395 89
imp 6396 89
imp 242 6397
imp 6398 89
= 252 1517
imp 6400 89
all 6401
imp 6402 89
imp 6403 89
imp 1516 6404
imp 6405 89
imp 6399 6406
imp 3293 6407
all 6408
all 6409
= 112 6336
imp 6411 89
all 6412
imp 6413 89
imp 6414 89
imp 6335 6415
imp 6416 89
imp 6417 89
imp 6410 6418
imp 6419 89
imp 6420 89
imp 6392 6421
imp 6422 89
imp 6423 89
all 6424
imp 6425 89
spec 6383 5 1764
spec 6424 1 1764
* 51 112
s 6429
= 217 6430
imp 6431 89
all 6432
imp 6433 89
* 1 6430
+ 6435 51
= 127 6436
imp 6437 89
all 6438
imp 6439 89
imp 6440 89
imp 6434 6441
imp 6442 89
= 304 748
imp 6444 89
all 6445
imp 6446 89
= 304 1835
imp 6448 89
all 6449
imp 6450 89
* 51 127
s 6452
= 7 6453
imp 6454 89
all 6455
imp 6456 89
* 1 6453
+ 6458 5
= 252 6459
imp 6460 89
all 6461
imp 6462 89
imp 6463 89
imp 6457 6464
imp 6465 89
* 51 17
s 6467
= 7 6468
imp 6469 89
all 6470
imp 6471 89
* 1 6468
+ 6473 5
= 112 6474
imp 6475 89
all 6476
imp 6477 89
imp 6478 89
imp 6472 6479
imp 6480 89
imp 6466 6481
imp 6451 6482
spec 6279 0 1764
spec 6483 51 6484
spec 483 252 1764
mp 6447 6485 6486
mp 6443 6487 1764
mp 232 1764 6488
= 5 309
imp 6490 89
* 256 252
s 6492
= 514 6493
imp 6494 89
all 6495
imp 6496 89
* 1 6493
+ 6498 512
= 395 6499
imp 6500 89
all 6501
imp 6502 89
imp 6503 89
imp 6497 6504
imp 6505 89
+ 256 1
= 6507 1895
imp 6508 89
all 6509
imp 6510 89
= 1265 3289
imp 6512 89
all 6513
imp 6514 89
* 1264 395
s 6516
= 7 6517
imp 6518 89
all 6519
imp 6520 89
* 1 6517
+ 6522 5
= 309 6523
imp 6524 89
all 6525
imp 6526 89
imp 6527 89
imp 6521 6528
imp 6529 89
* 1264 127
s 6531
= 7 6532
imp 6533 89
all 6534
imp 6535 89
* 1 6532
+ 6537 5
= 252 6538
imp 6539 89
all 6540
imp 6541 89
imp 6542 89
imp 6536 6543
imp 6544 89
imp 6530 6545
imp 6515 6546
* 1 400
imp 1161 6276
imp 3344 6549
all 6550
spec 6551 6 1764
spec 6547 6548 6552
= 1265 6
imp 6554 89
all 6555
imp 6556 89
imp 2831 6557
spec 175 6 1764
spec 6558 309 6559
mp 1445 6560 1764
mp 6511 6553 6561
= 330 511
imp 6563 89
all 6564
imp 6565 89
* 329 395
s 6567
= 7 6568
imp 6569 89
all 6570
imp 6571 89
* 1 6568
+ 6573 5
= 309 6574
imp 6575 89
all 6576
imp 6577 89
imp 6578 89
imp 6572 6579
imp 6580 89
= 1512 6517
imp 6582 89
all 6583
imp 6584 89
+ 6522 1510
= 309 6586
imp 6587 89
all 6588
imp 6589 89
imp 6590 89
imp 6585 6591
imp 6592 89
imp 6581 6593
imp 6566 6594
* 256 309
s 6596
= 2142 6597
imp 6598 89
all 6599
imp 6600 89
* 1 6597
+ 6602 2140
= 400 6603
imp 6604 89
all 6605
imp 6606 89
imp 6607 89
imp 6601 6608
imp 6609 89
imp 1161 6610
imp 1891 6611
all 6612
spec 6613 5 1764
spec 6595 1 6614
mp 1445 6615 1764
all 6551
imp 3393 1194
all 6618
all 6619
= 330 3289
imp 6621 89
all 6622
imp 6623 89
imp 683 6581
imp 6624 6625
imp 6620 6626
s 2232
= 169 6628
imp 6629 89
all 6630
imp 6631 89
* 168 511
s 6633
= 7 6634
imp 6635 89
all 6636
imp 6637 89
* 1 6634
+ 6639 5
= 1509 6640
imp 6641 89
all 6642
imp 6643 89
imp 6644 89
imp 6638 6645
imp 6646 89
imp 6647 1161
imp 6632 6648
all 6649
all 6650
imp 6276 1161
imp 3344 6652
imp 6651 6653
all 6654
* 168 1509
s 6656
= 7 6657
imp 6658 89
all 6659
imp 6660 89
* 1 6657
+ 6662 5
= 2139 6663
imp 6664 89
all 6665
imp 6666 89
imp 6667 89
imp 6661 6668
imp 6669 89
imp 6670 1193
imp 1069 6671
all 6672
all 6673
imp 1084 1193
imp 1201 6675
imp 6674 6676
all 6677
all 6678
* 168 2139
s 6680
= 7 6681
imp 6682 89
all 6683
imp 6684 89
* 1 6681
+ 6686 5
= 2232 6687
imp 6688 89
all 6689
imp 6690 89
imp 6691 89
imp 6685 6692
imp 6693 89
= 1509 1077
imp 6695 89
all 6696
imp 6697 89
imp 6698 89
imp 1075 6699
imp 6700 89
imp 6694 6701
imp 1069 6702
all 6703
all 6704
= 400 1125
imp 6706 89
all 6707
imp 6708 89
imp 6709 89
imp 1123 6710
imp 6711 89
imp 6712 6647
imp 1201 6713
imp 6705 6714
all 6715
all 6716
all 6717
* 168 2232
s 6719
= 7 6720
imp 6721 89
all 6722
imp 6723 89
* 1 6720
+ 6725 5
= 2620 6726
imp 6727 89
all 6728
imp 6729 89
imp 6730 89
imp 6724 6731
imp 6732 89
imp 6733 1084
imp 1069 6734
all 6735
all 6736
imp 1208 6670
imp 1201 6738
imp 6737 6739
all 6740
all 6741
all 6742
all 6743
= 2698 1186
imp 6745 89
all 6746
imp 6747 89
imp 6748 89
imp 1184 6749
imp 6750 89
imp 6751 1084
imp 1069 6752
all 6753
all 6754
= 2232 1077
imp 6756 89
all 6757
imp 6758 89
imp 6759 89
imp 1075 6760
imp 6761 89
imp 1208 6762
imp 1201 6763
imp 6755 6764
all 6765
all 6766
all 6767
all 6768
all 6769
spec 1217 252 1764
spec 6770 127 6771
spec 6744 112 6772
spec 6718 17 6773
spec 6679 1835 6774
spec 6655 5 6775
spec 6627 1 6776
mp 6617 6777 1764
mp 3250 6778 1764
mp 251 6779 1764
mp 6276 6616 6780
mp 6506 6562 6781
intro 6782
= 25 400
imp 6784 89
all 6785
imp 6786 89
imp 1769 89
imp 6788 2831
imp 121 6789
spec 210 5 1764
spec 6790 309 6791
= 330 6
imp 6793 89
all 6794
imp 6795 89
imp 6796 121
spec 896 5 1764
spec 6797 309 6798
mp 3250 6799 1764
mp 6787 6792 6800
mp 6491 6801 1764
mp 1445 6783 6802
mp 526 1764 6803
intro 6804
* 17 1509
s 6806
+ 6807 1
* 5647 127
s 6809
= 6808 6810
imp 6811 89
all 6812
imp 6813 89
* 1 6810
+ 6815 6806
= 252 6816
imp 6817 89
all 6818
imp 6819 89
imp 6820 89
imp 6814 6821
imp 6822 89
subst 1670 5 309 1764 4588
* 3397 127
s 6825
= 1512 6826
imp 6827 89
all 6828
imp 6829 89
* 1 6826
+ 6831 1510
= 252 6832
imp 6833 89
all 6834
imp 6835 89
imp 6836 89
imp 6830 6837
imp 6838 89
* 1895 112
s 6840
= 7 6841
imp 6842 89
all 6843
imp 6844 89
* 1 6841
+ 6846 5
= 127 6847
imp 6848 89
all 6849
imp 6850 89
imp 6851 89
imp 6845 6852
imp 6853 89
= 2572 6841
imp 6855 89
all 6856
imp 6857 89
+ 6846 309
= 127 6859
imp 6860 89
all 6861
imp 6862 89
imp 6863 89
imp 6858 6864
imp 6865 89
* 3289 127
s 6867
= 2655 6868
imp 6869 89
all 6870
imp 6871 89
* 1 6868
+ 6873 400
= 252 6874
imp 6875 89
all 6876
imp 6877 89
imp 6878 89
imp 6872 6879
imp 6880 89
= 7 6868
imp 6882 89
all 6883
imp 6884 89
+ 6873 5
= 252 6886
imp 6887 89
all 6888
imp 6889 89
imp 6890 89
imp 6885 6891
imp 6892 89
= 309 1
imp 6893 6894
imp 6881 6895
* 3340 252
s 6897
= 169 6898
imp 6899 89
all 6900
imp 6901 89
* 1 6898
+ 6903 17
= 395 6904
imp 6905 89
all 6906
imp 6907 89
imp 6908 89
imp 6902 6909
imp 6910 89
= 7 6898
imp 6912 89
all 6913
imp 6914 89
+ 6903 5
= 395 6916
imp 6917 89
all 6918
imp 6919 89
imp 6920 89
imp 6915 6921
imp 6922 89
imp 6923 104
imp 6911 6924
all 6925
= 169 6568
imp 6927 89
all 6928
imp 6929 89
+ 6573 17
= 309 6931
imp 6932 89
all 6933
imp 6934 89
imp 6935 89
imp 6930 6936
imp 6937 89
imp 6581 104
imp 6938 6939
all 6940
all 6941
= 400 664
imp 6943 89
all 6944
imp 6945 89
imp 6946 89
imp 662 6947
imp 6948 89
= 400 676
imp 6950 89
all 6951
imp 6952 89
imp 6953 89
imp 675 6954
imp 6955 89
imp 6956 104
imp 6949 6957
all 6958
all 6959
all 6960
spec 689 112 1764
spec 6961 17 6962
spec 6942 309 6963
spec 6926 395 6964
spec 6896 1 6965
* 1895 252
s 6967
= 2572 6968
imp 6969 89
all 6970
imp 6971 89
* 1 6968
+ 6973 309
= 395 6974
imp 6975 89
all 6976
imp 6977 89
imp 6978 89
imp 6972 6979
imp 6980 89
= 2655 1895
imp 6982 89
all 6983
imp 6984 89
+ 3289 1
= 6986 3289
imp 6987 89
all 6988
imp 6989 89
* 3289 395
s 6991
= 7 6992
imp 6993 89
all 6994
imp 6995 89
* 1 6992
+ 6997 5
= 309 6998
imp 6999 89
all 7000
imp 7001 89
imp 7002 89
imp 6996 7003
imp 7004 89
imp 7005 6893
imp 6990 7006
spec 6551 309 1764
spec 7007 395 7008
spec 92 1835 1764
mp 6985 7009 7010
mp 6981 7011 1764
mp 6866 6966 7012
= 169 1002
imp 7014 89
all 7015
imp 7016 89
* 1 1002
+ 7018 17
= 252 7019
imp 7020 89
all 7021
imp 7022 89
imp 7023 89
imp 7017 7024
imp 7025 89
subst 7026 5 309 1764 1764
mp 6854 7013 7027
subst 6839 395 1 7028 1764
subst 6823 309 5 6824 7029
mp 526 1764 7030
intro 7031
mp 6491 6805 7032
intro 7033
dne 7034
intro 7035
intro 7036
gen 7037
gen 7038
mp 5053 1764 7039
mp 6251 7040 1764
intro 7041
mp 6254 6489 7042
intro 7043
mp 6257 6428 7044
intro 7045
mp 6426 6427 7046
intro 7047
intro 7048
mp 6280 1764 1764
intro 7050
intro 7051
mp 6282 1764 7052
intro 7053
dne 7054
mp 6280 7049 7055
intro 7056
mp 6251 1764 1764
intro 7058
intro 7059
mp 6282 1764 7060
intro 7061
dne 7062
mp 6251 7057 7063
intro 7064
mp 6283 7065 1764
mp 6385 1764 7066
intro 7067
gen 7068
mp 6285 1764 7069
intro 7070
dne 7071
mp 6355 1764 7072
intro 7073
gen 7074
mp 6288 6328 7075
intro 7076
dne 7077
intro 7078
mp 435 1764 1764
intro 7080
intro 7081
mp 821 1764 7082
intro 7083
dne 7084
mp 435 7079 7085
intro 7086
mp 820 1764 1764
intro 7088
intro 7089
mp 821 1764 7090
intro 7091
dne 7092
mp 820 7087 7093
intro 7094
mp 822 1764 1764
intro 7096
intro 7097
mp 824 1764 7098
intro 7099
dne 7100
mp 822 7095 7101
intro 7102
mp 232 1764 1764
intro 7104
intro 7105
mp 824 1764 7106
intro 7107
dne 7108
mp 232 7103 7109
intro 7110
mp 825 7111 1764
mp 6263 1764 7112
intro 7113
gen 7114
mp 827 1764 7115
intro 7116
dne 7117
mp 6236 1764 7118
intro 7119
gen 7120
mp 830 1764 7121
intro 7122
dne 7123
intro 7124
gen 7125
gen 7126
gen 7127
mp 1249 6209 7128
intro 7129
* 329 309
s 7131
= 7 7132
imp 7133 89
all 7134
imp 7135 89
* 1 7132
+ 7137 5
= 400 7138
imp 7139 89
all 7140
imp 7141 89
imp 7142 89
imp 7136 7143
imp 7144 89
imp 7145 89
all 7146
imp 1193 89
all 7148
imp 7149 89
= 1509 244
imp 7151 89
all 7152
imp 7153 89
imp 7154 89
imp 242 7155
imp 7156 89
imp 7157 89
all 7158
imp 7159 89
all 7160
spec 746 395 1764
spec 7161 252 7162
spec 7150 5 7163
= 169 7132
imp 7165 89
all 7166
imp 7167 89
+ 7137 17
= 400 7169
imp 7170 89
all 7171
imp 7172 89
imp 7173 89
imp 7168 7174
imp 7175 89
* 420 400
s 7177
= 7 7178
imp 7179 89
all 7180
imp 7181 89
* 1 7178
+ 7183 5
= 511 7184
imp 7185 89
all 7186
imp 7187 89
imp 7188 89
imp 7182 7189
imp 7190 89
= 169 961
imp 7192 89
all 7193
imp 7194 89
* 1 961
+ 7196 17
= 395 7197
imp 7198 89
all 7199
imp 7200 89
imp 7201 89
imp 7195 7202
imp 7203 89
= 7 961
imp 7205 89
all 7206
imp 7207 89
+ 7196 5
= 395 7209
imp 7210 89
all 7211
imp 7212 89
imp 7213 89
imp 7208 7214
imp 7215 89
* 420 395
s 7217
= 169 7218
imp 7219 89
all 7220
imp 7221 89
* 1 7218
+ 7223 17
= 309 7224
imp 7225 89
all 7226
imp 7227 89
imp 7228 89
imp 7222 7229
imp 7230 89
= 7 7218
imp 7232 89
all 7233
imp 7234 89
+ 7223 5
= 309 7236
imp 7237 89
all 7238
imp 7239 89
imp 7240 89
imp 7235 7241
imp 7242 89
imp 7243 104
imp 7231 7244
* 531 309
s 7246
= 169 7247
imp 7248 89
all 7249
imp 7250 89
* 1 7247
+ 7252 17
= 400 7253
imp 7254 89
all 7255
imp 7256 89
imp 7257 89
imp 7251 7258
imp 7259 89
= 7 7247
imp 7261 89
all 7262
imp 7263 89
+ 7252 5
= 400 7265
imp 7266 89
all 7267
imp 7268 89
imp 7269 89
imp 7264 7270
imp 7271 89
imp 7272 104
imp 7260 7273
all 7274
* 329 400
s 7276
= 169 7277
imp 7278 89
all 7279
imp 7280 89
* 1 7277
+ 7282 17
= 511 7283
imp 7284 89
all 7285
imp 7286 89
imp 7287 89
imp 7281 7288
imp 7289 89
= 7 7277
imp 7291 89
all 7292
imp 7293 89
+ 7282 5
= 511 7295
imp 7296 89
all 7297
imp 7298 89
imp 7299 89
imp 7294 7300
imp 7301 89
imp 7302 104
imp 7290 7303
all 7304
all 7305
= 1509 664
imp 7307 89
all 7308
imp 7309 89
imp 7310 89
imp 662 7311
imp 7312 89
= 1509 676
imp 7314 89
all 7315
imp 7316 89
imp 7317 89
imp 675 7318
imp 7319 89
imp 7320 104
imp 7313 7321
all 7322
all 7323
all 7324
spec 689 252 1764
spec 7325 127 7326
spec 7306 17 7327
spec 7275 1 7328
spec 7245 5 7329
= 563 252
imp 7331 89
all 7332
imp 7333 89
imp 7191 7243
imp 7334 7335
imp 399 6648
all 7337
spec 7338 17 1764
spec 7336 1 7339
mp 2541 7340 1764
mp 7145 7341 1764
mp 7216 7330 7342
mp 7204 7343 1764
subst 7191 1 5 7344 1764
mp 7176 1764 7345
intro 7346
gen 7347
mp 7147 7164 7348
intro 7349
dne 7350
intro 7351
intro 7352
intro 7353
gen 7354
gen 7355
gen 7356
gen 7357
gen 7358
gen 7359
gen 7360
mp 1218 7130 7361
intro 7362
imp 562 908
imp 308 7364
all 7365
+ 252 17
+ 7367 1
= 7368 5
imp 7369 89
all 7370
imp 7371 89
imp 7372 89
imp 7366 7373
imp 7374 89
imp 7375 89
imp 308 7376
imp 7377 89
imp 7378 89
all 7379
+ 395 112
+ 7381 1
= 7382 5
imp 7383 89
all 7384
imp 7385 89
imp 7386 89
imp 911 7387
imp 7388 89
imp 7389 89
imp 308 7390
imp 7391 89
imp 7392 89
all 7393
imp 7394 89
spec 921 113 1764
spec 7395 5 7396
imp 1193 251
imp 510 7398
all 7399
all 7400
imp 7401 89
imp 1362 7402
imp 7403 89
imp 7404 89
all 7405
imp 7406 89
imp 7407 89
all 7408
imp 7409 89
imp 1161 1132
imp 399 7411
all 7412
all 7413
imp 7414 89
all 7415
imp 1556 908
imp 308 7417
all 7418
= 2128 5
imp 7420 89
all 7421
imp 7422 89
imp 1193 1132
imp 510 7424
all 7425
all 7426
imp 7427 89
all 7428
imp 7429 89
imp 7423 7430
imp 7419 7431
imp 308 7432
= 2222 5
imp 7434 89
all 7435
imp 7436 89
imp 6647 1132
imp 1069 7438
all 7439
all 7440
imp 7441 89
all 7442
imp 7443 89
imp 7437 7444
imp 911 7445
imp 308 7446
all 7447
= 2612 5
imp 7449 89
all 7450
imp 7451 89
= 2139 1077
imp 7453 89
all 7454
imp 7455 89
imp 7456 89
imp 1075 7457
imp 7458 89
imp 7459 1132
imp 1069 7460
all 7461
all 7462
imp 7463 89
all 7464
imp 7465 89
imp 7452 7466
imp 911 7467
imp 308 7468
all 7469
all 7470
spec 1145 127 1764
spec 7471 112 7472
spec 7448 17 7473
spec 7433 1 7474
mp 308 7475 1764
mp 7366 7476 1764
= 1501 7367
imp 7478 89
all 7479
imp 7480 89
= 2128 7381
imp 7482 89
all 7483
imp 7484 89
imp 7386 7423
imp 7485 7486
= 2222 17
imp 7488 89
all 7489
imp 7490 89
imp 108 7437
imp 7491 7492
all 7493
spec 125 127 1764
spec 7494 4748 7495
spec 7487 1 7496
= 4748 4748
spec 7479 5 1764
refl 4748
law 7500
mp 7498 7499 7501
intro 7502
mp 7481 7497 7503
mp 7372 7504 1764
mp 2983 7477 7505
imp 6647 251
imp 1445 7507
all 7508
all 7509
imp 7510 89
imp 1814 7511
imp 7512 89
imp 7513 89
all 7514
imp 7515 89
imp 7516 89
all 7517
imp 7518 89
* 531 112
s 7520
= 563 7521
imp 7522 89
all 7523
imp 7524 89
* 1 7521
+ 7526 127
= 5 7527
imp 7528 89
all 7529
imp 7530 89
imp 7531 89
imp 7525 7532
imp 7533 89
= 127 6269
imp 7535 89
all 7536
imp 7537 89
imp 7538 89
imp 6267 7539
imp 7540 89
= 112 6269
imp 7542 89
all 7543
imp 7544 89
imp 7545 89
imp 6267 7546
imp 7547 89
imp 7541 7548
imp 510 7549
all 7550
all 7551
imp 7552 89
imp 7534 7553
imp 7554 89
imp 7555 89
all 7556
imp 1556 993
imp 308 7558
all 7559
imp 2516 1055
imp 308 7561
all 7562
* 748 127
s 7564
= 169 7565
imp 7566 89
all 7567
imp 7568 89
* 1 7565
+ 7570 17
= 5 7571
imp 7572 89
all 7573
imp 7574 89
imp 7575 89
imp 7569 7576
imp 7577 89
= 252 1077
imp 7579 89
all 7580
imp 7581 89
imp 7582 89
imp 1075 7583
imp 7584 89
imp 7585 1091
imp 1445 7586
all 7587
all 7588
imp 7589 89
imp 7578 7590
imp 7591 89
imp 7592 89
all 7593
imp 7594 89
imp 451 7595
imp 7563 7596
imp 499 7597
imp 451 949
imp 308 7599
all 7600
= 5 7197
imp 7602 89
all 7603
imp 7604 89
imp 7605 89
imp 7195 7606
imp 7607 89
= 395 1154
imp 7609 89
all 7610
imp 7611 89
imp 7612 89
imp 1152 7613
imp 7614 89
= 112 1154
imp 7616 89
all 7617
imp 7618 89
imp 7619 89
imp 1152 7620
imp 7621 89
imp 7615 7622
imp 1069 7623
all 7624
all 7625
imp 7626 89
imp 7608 7627
imp 7628 89
imp 7629 89
all 7630
imp 7631 89
imp 562 7632
imp 7601 7633
imp 945 7634
all 7635
spec 1107 1 1764
spec 1106 5 7637
spec 7636 112 7638
spec 7598 17 7639
mp 387 7640 1764
mp 7560 7641 1764
= 7382 17
imp 7643 89
all 7644
imp 7645 89
= 113 7381
imp 7647 89
all 7648
imp 7649 89
+ 309 127
= 128 7651
imp 7652 89
all 7653
imp 7654 89
+ 7651 1
= 7656 5
imp 7657 89
all 7658
imp 7659 89
imp 7660 1117
imp 7655 7661
spec 5422 7367 5423
spec 7662 5 7663
+ 17 252
= 7665 7367
spec 7648 252 1764
spec 4699 252 4700
mp 7666 7667 7668
intro 7669
mp 7650 7664 7670
mp 7646 7671 1764
mp 117 7642 7672
imp 6670 251
imp 1830 7674
all 7675
all 7676
imp 7677 89
imp 1850 7678
imp 7679 89
imp 7680 89
all 7681
imp 7682 89
imp 7683 89
all 7684
imp 7685 89
spec 7684 1 1764
imp 1193 7548
imp 510 7688
all 7689
all 7690
imp 7691 89
imp 7534 7692
imp 7693 89
spec 7514 17 1764
mp 7534 1764 1764
= 330 400
imp 7697 89
all 7698
imp 7699 89
= 252 6574
imp 7701 89
all 7702
imp 7703 89
imp 7704 89
imp 6572 7705
imp 7706 89
= 127 6574
imp 7708 89
all 7709
imp 7710 89
imp 7711 89
imp 6572 7712
imp 7713 89
imp 7707 7714
imp 7700 7715
= 252 1154
imp 7717 89
all 7718
imp 7719 89
imp 7720 89
imp 1152 7721
imp 7722 89
imp 7615 7723
imp 1830 7724
all 7725
spec 7726 5 1764
spec 7716 1 7727
mp 510 7728 1764
* 329 511
s 7730
= 7 7731
imp 7732 89
all 7733
imp 7734 89
* 1 7731
+ 7736 5
= 1509 7737
imp 7738 89
all 7739
imp 7740 89
imp 7741 89
imp 7735 7742
imp 7743 89
imp 7744 7707
imp 7700 7745
imp 6670 7615
imp 1830 7747
all 7748
spec 7749 5 1764
spec 7746 1 7750
mp 510 7751 1764
mp 1193 7752 1764
mp 7541 7729 7753
intro 7754
intro 7755
gen 7756
gen 7757
mp 7691 7696 7758
intro 7759
mp 7694 7695 7760
intro 7761
mp 7516 7687 7762
intro 7763
intro 7764
mp 7552 1764 1764
intro 7766
intro 7767
mp 7554 1764 7768
intro 7769
dne 7770
mp 7552 7765 7771
intro 7772
intro 7696
intro 7774
mp 7554 1764 7775
intro 7776
dne 7777
mp 7534 7773 7778
intro 7779
mp 7555 7780 1764
mp 7686 1764 7781
intro 7782
gen 7783
mp 7557 7673 7784
intro 7785
dne 7786
mp 7519 1764 7787
intro 7788
gen 7789
mp 7416 7506 7790
intro 7791
dne 7792
intro 7793
mp 7372 1764 1764
intro 7795
intro 7796
mp 7374 1764 7797
intro 7798
dne 7799
mp 7372 7794 7800
intro 7801
mp 7366 1764 1764
intro 7803
intro 7804
mp 7374 1764 7805
intro 7806
dne 7807
mp 7366 7802 7808
intro 7809
mp 7375 1764 1764
intro 7811
intro 7812
mp 7377 1764 7813
intro 7814
dne 7815
mp 7375 7810 7816
intro 7817
mp 308 1764 1764
intro 7819
intro 7820
mp 7377 1764 7821
intro 7822
dne 7823
mp 308 7818 7824
intro 7825
mp 7378 7826 1764
mp 7410 1764 7827
intro 7828
gen 7829
mp 7380 7397 7830
intro 7831
dne 7832
gen 7833
gen 7834
gen 7835
gen 7836
mp 1178 7363 7837
intro 7838
= 169 127
imp 7840 89
all 7841
imp 7842 89
imp 1161 7548
imp 7843 7844
all 7845
all 7846
imp 7847 89
all 7848
imp 7849 89
imp 451 7850
all 7851
= 25 17
imp 7853 89
all 7854
imp 7855 89
spec 7851 5 1764
spec 92 5 1764
mp 7856 7857 7858
intro 7859
= 169 420
imp 7861 89
all 7862
imp 7863 89
imp 7864 7844
all 7865
all 7866
imp 7867 89
all 7868
imp 7869 89
imp 1000 7870
imp 7851 7871
all 7872
= 2 17
imp 7874 89
all 7875
imp 7876 89
imp 236 1133
all 7878
all 7879
imp 7880 89
all 7881
imp 7882 89
imp 7877 7883
ind 7851
= 0 244
imp 7886 89
all 7887
imp 7888 89
imp 7889 89
imp 242 7890
imp 7891 89
imp 6276 7892
imp 236 7893
all 7894
all 7895
spec 7881 0 1764
= 169 17
imp 7898 89
all 7899
imp 7900 89
spec 181 5 1764
= 330 0
imp 7903 89
all 7904
imp 7905 89
imp 97 2831
imp 7906 7907
imp 108 1586
imp 2597 7909
all 7910
spec 125 6 1764
spec 7911 0 7912
spec 7908 5 7913
mp 236 7914 1764
spec 97 5 1764
mp 7877 7915 7916
mp 7901 7902 7917
intro 7918
dne 7919
intro 7920
intro 7921
gen 7922
gen 7923
mp 7896 7897 7924
intro 7925
intro 7926
mp 7884 7885 7927
mp 451 1764 1764
= 169 531
imp 7930 89
all 7931
imp 7932 89
imp 1193 1091
imp 7933 7934
all 7935
all 7936
imp 7937 89
all 7938
imp 7939 89
imp 6581 89
all 7941
imp 1161 89
all 7943
imp 7944 89
= 511 244
imp 7946 89
all 7947
imp 7948 89
imp 7949 89
imp 242 7950
imp 7951 89
imp 7952 89
all 7953
imp 7954 89
all 7955
spec 746 252 1764
spec 7956 127 7957
spec 7945 5 7958
imp 6647 7622
imp 752 7960
all 7961
all 7962
imp 7963 89
all 7964
imp 7965 89
* 420 252
s 7967
= 169 7968
imp 7969 89
all 7970
imp 7971 89
* 1 7968
+ 7973 17
= 5 7974
imp 7975 89
all 7976
imp 7977 89
imp 7978 89
imp 7972 7979
imp 7980 89
imp 7723 7622
imp 399 7982
all 7983
all 7984
imp 7985 89
imp 7981 7986
imp 7987 89
imp 7988 89
all 7989
= 59 395
imp 7991 89
all 7992
imp 7993 89
imp 1556 7994
imp 308 7995
all 7996
* 531 395
s 7998
= 169 7999
imp 8000 89
all 8001
imp 8002 89
* 1 7999
+ 8004 17
= 5 8005
imp 8006 89
all 8007
imp 8008 89
imp 8009 89
imp 8003 8010
imp 8011 89
= 395 1186
imp 8013 89
all 8014
imp 8015 89
imp 8016 89
imp 1184 8017
imp 8018 89
= 112 1186
imp 8020 89
all 8021
imp 8022 89
imp 8023 89
imp 1184 8024
imp 8025 89
imp 8019 8026
imp 510 8027
all 8028
all 8029
imp 8030 89
imp 8012 8031
imp 8032 89
imp 8033 89
all 8034
imp 8035 89
imp 1556 8036
imp 7997 8037
imp 1487 8038
= 59 309
imp 8040 89
all 8041
imp 8042 89
imp 451 8043
imp 308 8044
all 8045
= 5 7169
imp 8047 89
all 8048
imp 8049 89
imp 8050 89
imp 7168 8051
imp 8052 89
= 309 6640
imp 8054 89
all 8055
imp 8056 89
imp 8057 89
imp 6638 8058
imp 8059 89
= 112 6640
imp 8061 89
all 8062
imp 8063 89
imp 8064 89
imp 6638 8065
imp 8066 89
imp 8060 8067
imp 1069 8068
all 8069
all 8070
imp 8071 89
imp 8053 8072
imp 8073 89
imp 8074 89
all 8075
imp 8076 89
imp 2516 8077
imp 8046 8078
imp 2550 8079
all 8080
= 400 1077
imp 8082 89
all 8083
imp 8084 89
imp 8085 89
imp 1075 8086
imp 8087 89
imp 8088 1091
imp 1069 8089
all 8090
all 8091
imp 8092 89
imp 1065 8093
imp 8094 89
imp 8095 89
all 8096
imp 8097 89
imp 451 8098
imp 1058 8099
imp 499 8100
all 8101
all 8102
spec 1107 5 1764
spec 8103 112 8104
spec 8081 17 8105
spec 8039 1 8106
mp 945 8107 1764
imp 2571 7994
imp 308 8109
spec 8110 1 1764
mp 308 8111 1764
= 128 395
imp 8113 89
all 8114
imp 8115 89
= 25 252
imp 8117 89
all 8118
imp 8119 89
imp 2983 108
imp 8120 8121
spec 124 112 6142
spec 8122 252 8123
mp 562 8124 1764
mp 8116 8125 1764
mp 2516 8112 8126
intro 8127
intro 8128
gen 8129
mp 952 8108 8130
= 2222 127
imp 8132 89
all 8133
imp 8134 89
imp 7452 108
imp 6787 8136
spec 124 395 6142
spec 8137 112 8138
* 420 309
s 8140
= 7 8141
imp 8142 89
all 8143
imp 8144 89
* 1 8141
+ 8146 5
= 400 8147
imp 8148 89
all 8149
imp 8150 89
imp 8151 89
imp 8145 8152
imp 8153 89
imp 8154 2654
= 8 511
imp 8156 89
all 8157
imp 8158 89
imp 1193 8159
all 8160
= 8 1509
imp 8162 89
all 8163
imp 8164 89
imp 7157 8165
all 8166
all 8167
spec 1112 395 1764
spec 8168 252 8169
spec 8161 17 8170
spec 8155 1 8171
mp 6581 8172 1764
mp 2571 8139 8173
mp 8135 8174 1764
mp 562 8131 8175
imp 6670 8026
imp 4436 8177
all 8178
all 8179
imp 8180 89
all 8181
imp 8182 89
spec 8181 1 1764
= 5 252
imp 8185 89
= 330 309
imp 8187 89
all 8188
imp 8189 89
= 395 7295
imp 8191 89
all 8192
imp 8193 89
imp 8194 89
imp 7294 8195
imp 8196 89
= 127 7295
imp 8198 89
all 8199
imp 8200 89
imp 8201 89
imp 7294 8202
imp 8203 89
imp 8197 8204
imp 8190 8205
= 252 6640
imp 8207 89
all 8208
imp 8209 89
imp 8210 89
imp 6638 8211
imp 8212 89
imp 8060 8213
imp 1445 8214
all 8215
spec 8216 5 1764
spec 8206 1 8217
mp 399 8218 1764
* 329 1509
s 8220
= 7 8221
imp 8222 89
all 8223
imp 8224 89
* 1 8221
+ 8226 5
= 2139 8227
imp 8228 89
all 8229
imp 8230 89
imp 8231 89
imp 8225 8232
imp 8233 89
imp 8234 8197
imp 8190 8235
imp 6694 8060
imp 1445 8237
all 8238
spec 8239 5 1764
spec 8236 1 8240
mp 399 8241 1764
mp 6647 8242 1764
mp 7723 8219 8243
intro 8244
= 25 395
imp 8246 89
all 8247
imp 8248 89
spec 6790 252 6791
spec 6797 252 6798
mp 752 8251 1764
mp 8249 8250 8252
mp 8186 8253 1764
mp 399 8245 8254
mp 7622 1764 8255
intro 8256
* 6 400
s 8258
= 169 8259
imp 8260 89
all 8261
imp 8262 89
* 1 8259
+ 8264 17
= 127 8265
imp 8266 89
all 8267
imp 8268 89
imp 8269 89
imp 8263 8270
imp 8271 89
subst 1670 5 252 1764 4588
* 748 511
s 8274
= 7 8275
imp 8276 89
all 8277
imp 8278 89
* 1 8275
+ 8280 5
= 1509 8281
imp 8282 89
all 8283
imp 8284 89
imp 8285 89
imp 8279 8286
imp 8287 89
* 1835 400
s 8289
= 7 8290
imp 8291 89
all 8292
imp 8293 89
* 1 8290
+ 8295 5
= 127 8296
imp 8297 89
all 8298
imp 8299 89
imp 8300 89
imp 8294 8301
imp 8302 89
= 563 8275
imp 8304 89
all 8305
imp 8306 89
+ 8280 127
= 1509 8308
imp 8309 89
all 8310
imp 8311 89
imp 8312 89
imp 8307 8313
imp 8314 89
* 1835 1509
s 8316
= 1557 8317
imp 8318 89
all 8319
imp 8320 89
* 1 8317
+ 8322 252
= 2139 8323
imp 8324 89
all 8325
imp 8326 89
imp 8327 89
imp 8321 8328
imp 8329 89
= 7 8317
imp 8331 89
all 8332
imp 8333 89
+ 8322 5
= 2139 8335
imp 8336 89
all 8337
imp 8338 89
imp 8339 89
imp 8334 8340
imp 8341 89
imp 8342 5187
imp 8330 8343
* 1895 2139
s 8345
= 169 8346
imp 8347 89
all 8348
imp 8349 89
* 1 8346
+ 8351 17
= 2232 8352
imp 8353 89
all 8354
imp 8355 89
imp 8356 89
imp 8350 8357
imp 8358 89
= 7 8346
imp 8360 89
all 8361
imp 8362 89
+ 8351 5
= 2232 8364
imp 8365 89
all 8366
imp 8367 89
imp 8368 89
imp 8363 8369
imp 8370 89
imp 8371 104
imp 8359 8372
all 8373
* 329 2232
s 8375
= 169 8376
imp 8377 89
all 8378
imp 8379 89
* 1 8376
+ 8381 17
= 2620 8382
imp 8383 89
all 8384
imp 8385 89
imp 8386 89
imp 8380 8387
imp 8388 89
= 7 8376
imp 8390 89
all 8391
imp 8392 89
+ 8381 5
= 2620 8394
imp 8395 89
all 8396
imp 8397 89
imp 8398 89
imp 8393 8399
imp 8400 89
imp 8401 104
imp 8389 8402
all 8403
all 8404
= 2698 664
imp 8406 89
all 8407
imp 8408 89
imp 8409 89
imp 662 8410
imp 8411 89
= 2698 676
imp 8413 89
all 8414
imp 8415 89
imp 8416 89
imp 675 8417
imp 8418 89
imp 8419 104
imp 8412 8420
all 8421
all 8422
all 8423
spec 689 511 1764
spec 8424 400 8425
spec 8405 252 8426
spec 8374 112 8427
spec 8344 1 8428
mp 8315 8429 1764
mp 8288 8430 1764
subst 8303 112 1 8431 1764
intro 8432
* 6 1509
s 8434
= 169 8435
imp 8436 89
all 8437
imp 8438 89
* 1 8435
+ 8440 17
= 2139 8441
imp 8442 89
all 8443
imp 8444 89
imp 8445 89
imp 8439 8446
imp 8447 89
= 1 395
refl 252
law 8450
subst 8449 252 5 8273 8451
subst 8448 5 252 8452 1764
mp 8288 8433 8453
subst 8272 252 5 8273 8454
mp 7622 1764 8455
intro 8456
mp 8186 8257 8457
intro 8458
dne 8459
intro 8460
intro 8461
gen 8462
gen 8463
mp 7963 8184 8464
intro 8465
intro 8466
mp 7985 1764 1764
intro 8468
intro 8469
mp 7987 1764 8470
intro 8471
dne 8472
mp 7985 8467 8473
intro 8474
mp 7981 1764 1764
intro 8476
intro 8477
mp 7987 1764 8478
intro 8479
dne 8480
mp 7981 8475 8481
intro 8482
mp 7988 8483 1764
mp 8183 1764 8484
intro 8485
gen 8486
mp 7990 8176 8487
intro 8488
dne 8489
mp 7966 1764 8490
intro 8491
gen 8492
mp 7942 7959 8493
intro 8494
dne 8495
mp 7940 1764 8496
intro 8497
gen 8498
mp 7849 7929 8499
intro 8500
dne 8501
intro 8502
= 25 168
imp 8504 89
all 8505
imp 8506 89
imp 186 108
imp 8507 8508
spec 124 193 6142
spec 8509 17 8510
spec 102 1 1764
mp 102 8511 8512
mp 1000 8513 1764
mp 451 8503 8514
intro 8515
intro 8516
gen 8517
mp 7873 7928 8518
mp 7852 7860 8519
intro 8520
intro 8521
intro 8522
gen 8523
gen 8524
gen 8525
gen 8526
mp 1146 7839 8527
intro 8528
mp 248 1764 1764
intro 8530
intro 8531
mp 250 1764 8532
intro 8533
dne 8534
+ 5 243
= 8536 127
spec 8118 243 1764
* 5 658
+ 17 8539
= 8540 1
refl 127
law 8542
subst 1923 127 244 1764 8543
= 25 42
spec 15 5 1764
spec 8545 243 8546
subst 8541 244 127 8544 8547
mp 8537 8538 8548
intro 8549
mp 8120 1764 8550
intro 8551
gen 8552
mp 247 8535 8553
intro 8554
dne 8555
intro 8556
gen 8557
gen 8558
gen 8559
gen 8560
mp 1113 8529 8561
intro 8562
* 6 252
s 8564
* 8565 1
* 7968 17
s 8567
= 8566 8568
imp 8569 89
all 8570
imp 8571 89
imp 5536 8572
all 8573
imp 8574 89
all 8575
imp 204 949
imp 308 8577
all 8578
* 6 395
s 8580
* 8581 1
* 6568 17
s 8583
= 8582 8584
imp 8585 89
all 8586
imp 8587 89
imp 1000 8588
all 8589
imp 8590 89
all 8591
imp 8592 89
imp 8579 8593
imp 945 8594
spec 1017 17 1764
spec 8595 5 8596
mp 499 8597 1764
mp 1058 8598 1764
= 330 7968
imp 8600 89
all 8601
imp 8602 89
+ 7973 112
= 5 8604
imp 8605 89
all 8606
imp 8607 89
imp 8608 89
imp 8603 8609
imp 8610 89
imp 1161 7622
imp 399 8612
all 8613
all 8614
imp 8615 89
imp 8611 8616
imp 8617 89
imp 8618 89
all 8619
imp 8620 89
* 658 5
s 8622
* 657 252
+ 8624 17
* 8623 8625
+ 252 8626
= 8627 664
imp 8628 89
all 8629
imp 8630 89
imp 8631 89
imp 662 8632
imp 8633 89
* 7999 112
s 8635
* 7998 309
+ 8637 127
* 8636 8638
+ 309 8639
= 8640 1077
imp 8641 89
all 8642
imp 8643 89
imp 8644 89
imp 1075 8645
imp 8646 89
imp 1084 8647
imp 1069 8648
all 8649
all 8650
imp 8651 89
imp 8634 8652
imp 8653 89
s 643
* 237 127
+ 8656 5
* 8655 8657
+ 127 8658
spec 8619 8659 1764
= 25 657
imp 8661 89
all 8662
imp 8663 89
imp 121 6796
spec 175 5 1764
spec 8665 237 8666
= 128 657
imp 8668 89
all 8669
imp 8670 89
= 25 127
imp 8672 89
all 8673
imp 8674 89
= 113 252
imp 8676 89
all 8677
imp 8678 89
imp 2983 121
imp 8679 8680
= 128 17
imp 8682 89
all 8683
imp 8684 89
imp 108 1117
imp 8685 8686
all 8687
spec 125 5 1764
spec 8688 112 8689
spec 8681 237 8690
mp 8675 8691 1764
+ 6452 1
= 8693 657
imp 8694 89
all 8695
imp 8696 89
= 128 6452
imp 8698 89
all 8699
imp 8700 89
* 51 252
= 1501 8702
imp 8703 89
all 8704
imp 8705 89
+ 8702 1
= 8707 5
imp 8708 89
all 8709
imp 8710 89
imp 8711 2983
imp 8706 8712
= 2128 17
imp 8714 89
all 8715
imp 8716 89
imp 108 7423
imp 8717 8718
all 8719
spec 125 112 1764
spec 8720 6429 8721
spec 8713 237 8722
= 112 6429
imp 5187 2983
spec 110 112 1764
spec 8725 6429 8726
= 1 6452
spec 56 112 1764
refl 6429
law 8730
subst 8728 6429 112 8729 8731
mp 8724 8727 8732
mp 8701 8723 8733
= 128 127
imp 8735 89
all 8736
imp 8737 89
= 304 420
imp 8739 89
all 8740
imp 8741 89
= 8707 421
imp 8743 89
all 8744
imp 8745 89
imp 2983 8746
imp 8742 8747
= 304 531
imp 8749 89
all 8750
imp 8751 89
+ 6467 1
= 8753 532
imp 8754 89
all 8755
imp 8756 89
imp 108 8757
imp 8752 8758
all 8759
= 8753 148
imp 8761 89
all 8762
imp 8763 89
imp 108 8764
imp 499 8765
all 8766
all 8767
spec 157 51 1764
spec 8768 168 8769
spec 8760 112 8770
spec 8748 112 8771
spec 483 17 1764
mp 5785 8772 8773
spec 92 112 1764
mp 8738 8774 8775
mp 8697 8734 8776
mp 8671 8692 8777
mp 8664 8667 8778
mp 662 1764 8779
* 1 8657
+ 8781 127
* 8782 238
+ 8783 5
= 8659 8784
spec 8629 8782 1764
s 1032
* 8787 8625
+ 252 8788
* 1 8625
+ 8790 252
* 8791 658
+ 8792 17
= 8789 8793
* 7968 1
s 8795
* 7967 395
+ 8797 5
* 8796 8798
+ 395 8799
* 1 8798
+ 8801 395
* 8802 7968
+ 8803 5
= 8800 8804
all 8805
* 7999 1
s 8807
* 7998 17
+ 8809 5
* 8808 8810
+ 17 8811
* 1 8810
+ 8813 17
* 8814 7999
+ 8815 5
= 8812 8816
all 8817
all 8818
spec 1030 237 1764
spec 8819 127 8820
spec 8806 5 8821
spec 8794 1 8822
mp 8785 8786 8823
intro 8824
mp 8631 8780 8825
intro 8826
mp 8634 1764 8827
* 1071 1
= 8829 8639
imp 8830 89
all 8831
imp 8832 89
* 7132 1
= 8834 5
imp 8835 89
all 8836
imp 8837 89
+ 400 5
= 8839 7169
imp 8840 89
all 8841
imp 8842 89
imp 8843 89
imp 7168 8844
imp 8845 89
imp 8838 8846
imp 7176 8847
+ 8797 112
* 8568 8849
= 169 7178
imp 8851 89
all 8852
imp 8853 89
+ 7183 17
= 511 8855
imp 8856 89
all 8857
imp 8858 89
imp 8859 89
imp 8854 8860
imp 8861 89
* 7178 1
= 8863 5
imp 8864 89
all 8865
imp 8866 89
+ 511 5
= 8868 8855
imp 8869 89
all 8870
imp 8871 89
imp 8872 89
imp 8854 8873
imp 8874 89
imp 8867 8875
imp 8862 8876
all 8877
= 169 7731
imp 8879 89
all 8880
imp 8881 89
+ 7736 17
= 1509 8883
imp 8884 89
all 8885
imp 8886 89
imp 8887 89
imp 8882 8888
imp 8889 89
* 7731 1
= 8891 5
imp 8892 89
all 8893
imp 8894 89
+ 1509 5
= 8896 8883
imp 8897 89
all 8898
imp 8899 89
imp 8900 89
imp 8882 8901
imp 8902 89
imp 8895 8903
imp 8890 8904
all 8905
all 8906
= 2139 664
imp 8908 89
all 8909
imp 8910 89
imp 8911 89
imp 662 8912
imp 8913 89
+ 2139 5
= 8915 664
imp 8916 89
all 8917
imp 8918 89
imp 8919 89
imp 662 8920
imp 8921 89
imp 1036 8922
imp 8914 8923
all 8924
all 8925
all 8926
spec 1050 395 1764
spec 8927 252 8928
spec 8907 5 8929
spec 8878 1 8930
spec 8848 8850 8931
mp 1084 8932 1764
= 8829 8636
imp 8934 89
all 8935
imp 8936 89
* 748 309
s 8938
* 8939 127
s 8940
= 8834 8941
imp 8942 89
all 8943
imp 8944 89
* 8941 5
= 8834 8946
imp 8947 89
all 8948
imp 8949 89
imp 8945 8950
= 8863 17
imp 8952 89
all 8953
imp 8954 89
= 8863 69
imp 8956 89
all 8957
imp 8958 89
imp 8955 8959
all 8960
spec 893 8565 1764
spec 8961 8568 8962
spec 8951 8849 8963
= 7 395
imp 8965 89
all 8966
imp 8967 89
* 6 309
s 8969
* 8970 1
= 8971 8941
imp 8972 89
all 8973
imp 8974 89
imp 8968 8975
spec 8976 5 1764
mp 1069 8977 1764
mp 8937 8964 8978
mp 8833 8933 8979
intro 8980
intro 8981
gen 8982
gen 8983
mp 8651 8828 8984
intro 8985
mp 8654 8660 8986
intro 8987
mp 8621 1764 8988
intro 8989
gen 8990
mp 8576 8599 8991
intro 8992
dne 8993
intro 8994
intro 8995
intro 8996
gen 8997
gen 8998
gen 8999
gen 9000
mp 1108 8563 9001
intro 9002
mp 662 1764 1764
intro 9004
intro 9005
mp 670 1764 9006
intro 9007
dne 9008
mp 662 1764 9009
mp 668 1764 1764
intro 9011
intro 9012
mp 670 1764 9013
intro 9014
dne 9015
+ 395 17
= 9017 8604
imp 9018 89
all 9019
imp 9020 89
= 8795 17
imp 9022 89
all 9023
+ 309 112
+ 8004 127
= 9025 9026
imp 9027 89
all 9028
imp 9029 89
* 8 7968
+ 9031 112
= 9017 9032
spec 9028 8 1764
* 18 7999
+ 9035 127
= 4698 9036
* 5 7968
+ 9038 112
= 1 309
refl 395
law 9041
subst 9040 395 9039 1764 9042
* 17 7999
+ 9044 127
+ 9045 1
= 9046 9036
* 7999 5
= 1 9048
refl 8795
law 9050
subst 9049 8795 17 1764 9051
subst 2014 17 8795 9052 2016
+ 9045 9048
= 9054 1
* 127 252
* 1 9056
* 5 9056
+ 253 112
+ 9058 9059
+ 5 9060
+ 3231 9061
+ 9057 9062
+ 1 9063
= 1 9036
= 9036 1
+ 9058 253
+ 5 9067
+ 3231 9068
+ 9057 9069
+ 1 9070
+ 9071 112
* 252 395
* 5 9073
* 17 9073
+ 9075 5188
+ 17 9076
+ 691 9077
+ 9074 9078
+ 5 9079
+ 9080 127
= 9081 1
+ 9070 112
+ 1 9083
+ 9079 127
+ 5 9085
= 9086 8
= 9085 1
+ 9069 112
+ 9057 9089
+ 9078 127
+ 9074 9091
+ 9074 1
= 9092 9093
= 9091 1
+ 9068 112
+ 3231 9096
+ 9077 127
+ 691 9098
= 9099 3207
= 9098 1
+ 9067 112
+ 5 9102
+ 9076 127
+ 17 9104
= 9105 25
+ 9076 1
+ 5188 1
+ 9075 9108
= 9107 9109
* 395 309
* 112 9111
+ 9112 5
+ 9113 1
+ 9112 8
= 9114 9115
all 9116
spec 23 9058 1764
spec 9117 253 9118
spec 9110 112 9119
refl 9103
law 9121
subst 9106 9102 9060 9120 9122
+ 9077 1
+ 17 9107
= 9124 9125
+ 112 8
= 159 9127
all 9128
spec 23 5 1764
spec 9129 9067 9130
spec 9126 112 9131
subst 9101 9103 9061 9123 9132
refl 9097
law 9134
subst 9100 9096 9061 9133 9135
+ 9078 1
+ 691 9124
= 9137 9138
+ 3212 5
+ 9140 1
+ 3212 8
= 9141 9142
all 9143
spec 23 3231 1764
spec 9144 9068 9145
spec 9139 112 9146
subst 9095 9097 9062 9136 9147
refl 9090
law 9149
subst 9094 9089 9062 9148 9150
+ 9079 1
+ 9074 9137
= 9152 9153
* 17 9111
+ 9155 5
+ 9156 1
+ 9155 8
= 9157 9158
all 9159
spec 23 9057 1764
spec 9160 9069 9161
spec 9154 112 9162
subst 9088 9090 9063 9151 9163
refl 9084
law 9165
subst 9087 9083 9063 9164 9166
+ 9080 1
+ 5 9152
= 9168 9169
spec 23 1 1764
spec 22 9070 9171
spec 9170 112 9172
subst 9082 9084 9064 9167 9173
= 9036 1775
= 9035 1
+ 9056 252
+ 51 9177
* 13 9178
+ 5 17
+ 9073 395
+ 51 9181
* 9180 9182
= 9183 1
+ 9057 3231
+ 1 9185
+ 9186 9068
+ 9074 691
+ 5 9188
+ 9189 9077
= 9190 1
+ 9185 9068
+ 1 9192
+ 9188 9077
+ 5 9194
= 9195 8
+ 9188 1
+ 9074 3207
= 9197 9198
spec 9160 3231 9161
spec 9199 9068 9200
refl 9193
law 9202
subst 9196 9192 9070 9201 9203
+ 9189 1
+ 5 9197
= 9205 9206
spec 22 9185 9171
spec 9207 9068 9208
subst 9191 9193 9071 9204 9209
* 1 9178
* 5 9178
+ 9211 9212
* 5 9182
* 17 9182
+ 9214 9215
= 9216 1
+ 9186 9212
+ 9189 9215
= 9219 9205
= 9215 1
* 5 51
* 5 9177
+ 9222 9223
* 17 51
* 17 9181
+ 9225 9226
= 9227 1
+ 5 9223
+ 17 9226
= 9230 25
+ 9073 1
* 17 9232
+ 9075 70
= 9233 9234
* 112 8
+ 148 882
= 9236 9237
all 9238
spec 74 5 1764
spec 9239 9056 9240
spec 9235 252 9241
refl 9229
law 9243
subst 9231 9223 9067 9242 9244
+ 1 9226
= 9227 9246
refl 9224
law 9248
subst 9247 9222 5 4383 9249
subst 9228 9229 9068 9245 9250
* 17 304
+ 9225 70
= 9252 9253
spec 9239 51 9240
spec 9254 9177 9255
subst 9221 9224 9068 9251 9256
refl 9218
law 9258
subst 9220 9212 9068 9257 9259
+ 1 9215
= 9216 9261
= 9214 1
* 1 9177
+ 52 9264
* 5 9181
+ 9222 9266
= 9267 1
+ 1 9264
+ 5 9266
= 9270 8
* 5 9232
+ 9074 59
= 9272 9273
spec 74 1 1764
spec 73 9056 9275
spec 9274 252 9276
refl 9269
law 9278
subst 9271 9264 9185 9277 9279
+ 1 9266
= 9267 9281
spec 53 1 1764
refl 9265
law 9284
subst 9282 52 1 9283 9285
subst 9268 9269 9186 9280 9286
* 5 304
+ 9222 59
= 9288 9289
spec 73 51 9275
spec 9290 9177 9291
subst 9263 9265 9186 9287 9292
refl 9213
law 9294
subst 9262 9211 9186 9293 9295
subst 9217 9218 9187 9260 9296
* 9180 1
+ 59 70
= 9298 9299
spec 80 1 1764
spec 79 5 9301
spec 9300 9178 9302
subst 9184 9213 9187 9297 9303
subst 9184 9187 9071 9210 9304
* 13 7968
* 9180 7999
= 9307 9298
= 7999 1
+ 9177 51
+ 9181 51
= 9311 1
+ 51 252
+ 9056 9313
+ 9073 304
+ 51 9232
= 9315 9316
+ 9111 8
+ 9111 1
+ 5 9319
= 9318 9320
all 9321
spec 34 9056 1764
spec 9322 51 9323
spec 9317 252 9324
+ 9056 4738
+ 395 51
+ 9073 9327
= 9328 9232
+ 1 395
= 2128 9330
spec 15 252 1764
spec 9331 51 9332
refl 9326
law 9334
subst 9329 4738 9313 9333 9335
+ 9181 1
+ 9073 2128
= 9337 9338
+ 9111 5
+ 9340 1
= 9341 9318
all 9342
spec 23 9056 1764
spec 9343 252 9344
spec 9339 51 9345
subst 9312 9326 9314 9336 9346
subst 9312 9314 9178 9325 9347
s 9177
= 1 9311
+ 9177 0
s 9351
+ 9181 0
s 9353
= 9354 193
add0 9177
law 9356
refl 9352
law 9358
subst 9355 9351 9177 9357 9359
addS 9177 0
law 9361
subst 9312 9352 9349 9360 9362
refl 9310
law 9364
subst 9350 9310 9349 9363 9365
= 7999 193
= 7998 1
* 4725 252
* 9313 395
= 9370 1
+ 252 9056
spec 9331 9056 9332
+ 8702 9056
* 51 395
+ 9375 9073
+ 1 9073
= 9376 9377
spec 56 252 1764
refl 9374
law 9380
subst 9378 8702 252 9379 9381
* 9313 1
+ 55 3785
= 9383 9384
+ 51 5
* 9386 1
+ 55 59
= 9387 9388
all 9389
spec 80 51 1764
spec 9390 127 9391
spec 9385 252 9392
subst 9371 9374 9372 9382 9393
subst 9371 9372 9177 9373 9394
= 7998 4468
= 531 1
= 1 4738
= 4738 1
= 4294 193
add0 127
law 9401
refl 1786
law 9403
subst 9400 1785 127 9402 9404
addS 127 0
law 9406
subst 9399 1786 420 9405 9407
refl 1773
law 9409
subst 9398 1773 420 9408 9410
subst 9397 1773 4725 4741 9411
refl 7967
law 9413
subst 9396 420 4725 9412 9414
subst 9368 9369 9177 9395 9415
refl 7968
law 9417
subst 9367 7967 9177 9416 9418
subst 9309 9349 9310 9366 9419
subst 9309 9310 9178 9348 9420
refl 9306
law 9422
subst 9308 7968 9178 9421 9423
= 9035 8004
spec 8545 1 8546
refl 9031
law 9427
subst 9425 8 13 9426 9428
subst 9176 9306 9179 9424 9429
subst 9176 9179 9071 9305 9430
refl 9032
law 9432
subst 9175 9031 9071 9431 9433
subst 9066 9072 9064 9174 9434
subst 9065 9032 9064 9435 9433
+ 9061 9186
+ 5188 127
+ 9075 9438
+ 17 9439
+ 9440 9189
= 9441 1
+ 3231 9060
+ 9057 9443
+ 1 9444
+ 5 9445
+ 691 9439
+ 9074 9447
+ 5 9448
+ 17 9449
= 9450 1
+ 5 9444
+ 1 9452
+ 17 9448
+ 5 9454
= 9455 8
= 9454 1
+ 5 9443
+ 9057 9458
+ 17 9447
+ 9074 9460
= 9461 9093
+ 17 3207
+ 691 25
= 9463 9464
+ 5 113
= 9127 9466
all 9467
spec 34 5 1764
spec 9468 3231 9469
spec 9465 9060 9470
refl 9459
law 9472
subst 9462 9458 9062 9471 9473
+ 17 9093
+ 9074 25
= 9475 9476
spec 9468 9057 9469
spec 9477 9443 9478
subst 9457 9459 9063 9474 9479
refl 9453
law 9481
subst 9456 9452 9063 9480 9482
spec 9468 1 9469
spec 32 9444 9484
subst 9451 9453 9064 9483 9485
+ 9060 9186
+ 5 9487
+ 9439 9189
+ 17 9489
= 9490 25
= 9489 1
+ 3231 9059
+ 9057 9493
+ 1 9494
+ 9058 9495
+ 691 9438
+ 9074 9497
+ 5 9498
+ 9075 9499
= 9500 1
+ 9058 9494
+ 1 9502
+ 9075 9498
+ 5 9504
= 9505 8
= 9504 1
+ 9058 9493
+ 9057 9508
+ 9075 9497
+ 9074 9510
= 9511 9093
+ 9075 3207
+ 9075 1
+ 691 9514
= 9513 9515
+ 9112 1
+ 5 9517
= 9115 9518
all 9519
spec 34 9058 1764
spec 9520 3231 9521
spec 9516 9059 9522
refl 9509
law 9524
subst 9512 9508 9443 9523 9525
+ 9075 9093
+ 9074 9514
= 9527 9528
spec 9520 9057 9521
spec 9529 9493 9530
subst 9507 9509 9444 9526 9531
refl 9503
law 9533
subst 9506 9502 9444 9532 9534
+ 9075 8
+ 5 9514
= 9536 9537
spec 9520 1 9521
spec 9538 9494 9539
subst 9501 9503 9445 9535 9540
+ 9059 9186
+ 9058 9542
+ 9438 9189
+ 9075 9544
= 9545 9514
= 9544 1
+ 3231 112
+ 9057 9548
+ 1 9549
+ 253 9550
+ 691 127
+ 9074 9552
+ 5 9553
+ 5188 9554
= 9555 1
+ 253 9549
+ 1 9557
+ 5188 9553
+ 5 9559
= 9560 8
= 9559 1
+ 253 9548
+ 9057 9563
+ 5188 9552
+ 9074 9565
= 9566 9093
+ 5188 3207
+ 691 9108
= 9568 9569
+ 5350 8
+ 5350 1
+ 5 9572
= 9571 9573
all 9574
spec 34 253 1764
spec 9575 3231 9576
spec 9570 112 9577
refl 9564
law 9579
subst 9567 9563 9493 9578 9580
+ 5188 9093
+ 9074 9108
= 9582 9583
spec 9575 9057 9576
spec 9584 9548 9585
subst 9562 9564 9494 9581 9586
refl 9558
law 9588
subst 9561 9557 9494 9587 9589
+ 5188 8
+ 5 9108
= 9591 9592
spec 9575 1 9576
spec 9593 9549 9594
subst 9556 9558 9495 9590 9595
+ 112 9186
+ 253 9597
+ 127 9189
+ 5188 9599
= 9600 9108
= 9599 1
+ 112 9185
+ 1 9603
+ 127 9188
+ 5 9605
= 9606 8
= 9605 1
+ 112 3231
+ 9057 9609
+ 127 691
+ 9074 9611
= 9612 9093
spec 1776 3231 1777
refl 9610
law 9615
subst 9613 9609 9548 9614 9616
+ 127 9093
+ 9074 128
= 9618 9619
+ 252 8
+ 5 1501
= 9621 9622
all 9623
spec 34 112 1764
spec 9624 9057 9625
spec 9620 3231 9626
subst 9608 9610 9549 9617 9627
refl 9604
law 9629
subst 9607 9603 9549 9628 9630
spec 9624 1 9625
spec 4732 9185 9632
subst 9602 9604 9550 9631 9633
refl 9598
law 9635
subst 9601 9597 9550 9634 9636
+ 9438 1
+ 5188 128
= 9638 9639
+ 5350 5
+ 9641 1
= 9642 9571
all 9643
spec 23 253 1764
spec 9644 112 9645
spec 9640 9186 9646
subst 9547 9598 9551 9637 9647
subst 9547 9551 9495 9596 9648
refl 9543
law 9650
subst 9546 9542 9495 9649 9651
+ 9439 1
+ 9075 9638
= 9653 9654
spec 9117 9059 9118
spec 9655 9186 9656
subst 9492 9543 9496 9652 9657
subst 9492 9496 9445 9541 9658
refl 9488
law 9660
subst 9491 9487 9445 9659 9661
+ 9440 1
+ 17 9653
= 9663 9664
spec 9129 9060 9130
spec 9665 9186 9666
subst 9442 9488 9446 9662 9667
subst 9442 9446 9064 9486 9668
+ 9061 8795
+ 9440 9048
= 9671 9663
= 9048 1
* 9178 1
* 9182 5
= 9675 1
* 9177 1
+ 55 9677
* 9181 5
+ 218 9679
= 9680 1
+ 1 9677
+ 5 9679
= 9683 8
= 9679 1
* 9056 1
+ 9686 3785
* 9073 5
* 395 5
+ 9688 9689
= 9690 1
+ 9057 3785
+ 9074 9689
= 9693 9093
* 395 1
= 9695 4468
spec 66 252 1764
spec 9696 1 9697
refl 9692
law 9699
subst 9694 3785 3231 9698 9700
+ 1 9689
= 9690 9702
= 9688 1
* 127 3231
* 252 691
= 9706 1
* 4604 252
* 253 1
* 5 3785
= 9709 9710
spec 85 127 4600
spec 9711 252 9712
* 3780 252
* 4615 395
= 9715 4468
= 3785 3231
spec 66 127 1764
spec 9717 1 9718
refl 9714
law 9720
subst 9716 3780 4604 9719 9721
= 1 9715
* 9689 1
* 395 59
= 9724 9725
all 9726
spec 86 127 1764
spec 9727 1 9728
spec 4618 252 9729
subst 9723 9714 9705 9730 9721
subst 9707 9714 9708 9722 9731
subst 9707 9708 9057 9713 9732
* 127 3785
* 252 9689
= 9735 3785
refl 9734
law 9737
subst 9736 3785 3231 9698 9738
* 9073 1
* 252 9695
= 9740 9741
spec 9727 252 9728
spec 9742 1 9743
subst 9704 9734 9705 9739 9744
subst 9704 9705 9057 9733 9745
refl 9687
law 9747
subst 9703 9686 9057 9746 9748
subst 9691 9692 9185 9701 9749
* 9181 1
+ 9740 9695
= 9751 9752
* 9340 1
* 9111 1
+ 9755 59
= 9754 9756
all 9757
spec 80 9056 1764
spec 9758 252 9759
spec 9753 1 9760
subst 9685 9687 9185 9750 9761
refl 9682
law 9763
subst 9684 9677 9185 9762 9764
+ 1 9679
= 9680 9766
spec 56 1 1764
refl 9678
law 9769
subst 9767 55 1 9768 9770
subst 9681 9682 9186 9765 9771
* 9182 1
+ 55 9751
= 9773 9774
spec 9390 9177 9391
spec 9775 1 9776
subst 9676 9678 9186 9772 9777
= 9048 64
subst 9779 7968 9178 9421 9051
subst 9673 9674 9186 9778 9780
refl 9670
law 9782
subst 9672 8795 9186 9781 9783
+ 1 9048
= 9054 9785
= 9045 1
= 9045 1775
= 9044 1
= 9044 70
refl 9038
law 9791
subst 9790 7968 9178 9421 9792
subst 9789 9212 9068 9257 9793
refl 9039
law 9795
subst 9788 9038 9068 9794 9796
subst 9787 9096 9061 9133 9797
+ 9039 8795
refl 9799
law 9800
subst 9786 9039 9061 9798 9801
subst 9055 9670 9437 9784 9802
subst 9055 9437 9064 9669 9803
subst 9055 9064 9032 9436 9804
subst 9047 8795 17 9053 9805
subst 9037 9039 395 9043 9806
mp 9033 9034 9807
intro 9808
mp 9030 1764 9809
intro 9810
gen 9811
mp 9024 1764 9812
intro 9813
dne 9814
mp 9021 1764 9815
intro 9816
gen 9817
mp 667 9016 9818
intro 9819
dne 9820
mp 1041 9010 9821
intro 9822
intro 9823
intro 9824
gen 9825
gen 9826
gen 9827
gen 9828
gen 9829
mp 1051 9003 9830
intro 9831
+ 4290 17
* 422 9833
+ 112 9834
= 9835 1
* 1 355
* 17 112
* 1 9838
* 112 112
* 17 9840
* 1 9841
+ 17 9838
+ 5 9843
+ 9842 9844
+ 9839 9845
+ 9837 9846
+ 64 9847
* 5 9833
+ 9849 112
* 9850 420
+ 9851 17
= 1 9852
= 9852 1
+ 9842 9843
+ 9839 9855
+ 9837 9856
+ 64 9857
+ 9858 5
* 5 6302
* 112 127
* 5 9861
* 127 127
* 112 9863
* 5 9864
+ 112 9861
+ 9865 9866
+ 9862 9867
+ 9860 9868
+ 1307 9869
+ 9870 17
= 9871 1
+ 9857 5
+ 64 9873
+ 9869 17
+ 1307 9875
+ 1307 1
= 9876 9877
= 9875 1
+ 9856 5
+ 9837 9880
+ 9868 17
+ 9860 9882
+ 9860 1
= 9883 9884
= 9882 1
+ 9855 5
+ 9839 9887
+ 9867 17
+ 9862 9889
+ 9862 1
= 9890 9891
= 9889 1
+ 9843 5
+ 9842 9894
+ 9866 17
+ 9865 9896
+ 9865 1
= 9897 9898
= 9896 1
+ 5 9838
+ 17 9901
+ 112 25
+ 17 113
= 9903 9904
spec 4733 5 4734
spec 9905 9838 9906
+ 9838 5
+ 17 9908
+ 9861 17
+ 112 9910
= 9911 113
+ 9861 1
+ 1 9861
= 9913 9914
spec 15 9838 1764
spec 9915 5 9916
refl 9909
law 9918
subst 9912 9908 9901 9917 9919
+ 9866 1
+ 112 9913
= 9921 9922
spec 4751 9838 4752
spec 9923 5 9924
subst 9900 9909 9902 9920 9925
subst 9900 9902 9844 9907 9926
refl 9895
law 9928
subst 9899 9894 9844 9927 9929
+ 9867 1
+ 9865 9921
= 9931 9932
* 252 252
* 127 9934
* 17 9935
+ 9936 5
+ 9937 1
+ 9936 8
= 9938 9939
all 9940
spec 23 9842 1764
spec 9941 9843 9942
spec 9933 5 9943
subst 9893 9895 9845 9930 9944
refl 9888
law 9946
subst 9892 9887 9845 9945 9947
+ 9868 1
+ 9862 9931
= 9949 9950
* 17 9056
+ 9952 5
+ 9953 1
+ 9952 8
= 9954 9955
all 9956
spec 23 9839 1764
spec 9957 9855 9958
spec 9951 5 9959
subst 9886 9888 9846 9948 9960
refl 9881
law 9962
subst 9885 9880 9846 9961 9963
+ 9869 1
+ 9860 9949
= 9965 9966
* 17 1219
+ 9968 5
+ 9969 1
+ 9968 8
= 9970 9971
all 9972
spec 23 9837 1764
spec 9973 9856 9974
spec 9967 5 9975
subst 9879 9881 9847 9964 9976
refl 9874
law 9978
subst 9878 9873 9847 9977 9979
+ 9870 1
+ 1307 9965
= 9981 9982
+ 9908 1
+ 9838 8
= 9984 9985
all 9986
spec 23 64 1764
spec 9987 9857 9988
spec 9983 5 9989
subst 9872 9874 9848 9980 9990
= 9852 42
= 9851 1
+ 9839 17
+ 64 9994
* 9995 1772
+ 9862 112
+ 1307 9997
* 9998 4725
= 9999 1
+ 64 9837
+ 10001 9856
+ 1307 9860
+ 10003 1
+ 1307 9884
= 10004 10005
spec 9987 9837 9988
spec 10006 9856 10007
* 64 1772
* 9994 1772
+ 10009 10010
* 1307 4725
* 9997 4725
+ 10012 10013
= 10014 1
+ 10001 10010
+ 10003 10013
= 10017 10004
= 10013 1
+ 9839 9842
+ 10020 9843
+ 9862 9865
+ 10022 1
+ 9862 9898
= 10023 10024
spec 9957 9842 9958
spec 10025 9843 10026
* 9839 1772
* 17 1772
+ 10028 10029
* 9862 4725
* 112 4725
+ 10031 10032
= 10033 1
+ 10020 10029
+ 10022 10032
= 10036 10023
= 10032 1
+ 9225 9838
* 112 51
+ 10040 9861
= 10041 9914
spec 53 17 1764
refl 10039
law 10044
subst 10042 9225 17 10043 10045
* 112 304
+ 10040 882
= 10047 10048
* 127 8
+ 3855 3780
= 10050 10051
all 10052
spec 74 17 1764
spec 10053 51 10054
spec 10049 112 10055
subst 10038 10039 9843 10046 10056
refl 10035
law 10058
subst 10037 10029 9843 10057 10059
+ 1 10032
= 10033 10061
= 10031 1
* 9839 51
* 9839 112
+ 10064 10065
* 9862 51
* 9862 127
+ 10067 10068
= 10069 1
+ 9839 10065
+ 9862 10068
= 10072 9891
= 10068 1
* 9838 112
* 1 10075
* 9861 127
* 5 10077
= 10078 59
* 9861 1
* 112 3780
= 10080 10081
all 4614
spec 86 17 1764
spec 10083 112 10084
spec 10082 112 10085
refl 10076
law 10087
subst 10079 10075 9841 10086 10088
* 9862 1
* 5 10080
= 10090 10091
spec 85 9838 4600
spec 10092 112 10093
subst 10074 10076 9842 10089 10094
refl 10071
law 10096
subst 10073 10065 9842 10095 10097
+ 1 10068
= 10069 10099
spec 53 9839 1764
refl 10066
law 10102
subst 10100 10064 9839 10101 10103
subst 10070 10071 10020 10098 10104
* 9862 304
+ 10067 10090
= 10106 10107
* 9952 8
* 9952 5
* 9952 1
+ 10110 10111
= 10109 10112
all 10113
spec 74 9839 1764
spec 10114 51 10115
spec 10108 112 10116
subst 10063 10066 10020 10105 10117
refl 10030
law 10119
subst 10062 10028 10020 10118 10120
subst 10034 10035 10021 10060 10121
* 9997 1
+ 10090 882
= 10123 10124
* 9953 1
+ 10111 59
= 10126 10127
all 10128
spec 80 9839 1764
spec 10129 17 10130
spec 10125 1772 10131
subst 10019 10030 10021 10122 10132
subst 10019 10021 9856 10027 10133
refl 10016
law 10135
subst 10018 10010 9856 10134 10136
+ 1 10013
= 10014 10138
= 10012 1
* 64 51
* 64 112
+ 10141 10142
* 1307 51
* 1307 127
+ 10144 10145
= 10146 1
+ 64 10142
+ 1307 10145
= 10149 9877
* 1307 1
* 5 70
= 10151 10152
spec 85 5 4600
spec 10153 112 10154
refl 10148
law 10156
subst 10150 10142 9837 10155 10157
+ 1 10145
= 10146 10159
spec 53 64 1764
refl 10143
law 10162
subst 10160 10141 64 10161 10163
subst 10147 10148 10001 10158 10164
* 1307 304
+ 10144 10151
= 10166 10167
* 9838 8
* 9838 5
* 9838 1
+ 10170 10171
= 10169 10172
all 10173
spec 74 64 1764
spec 10174 51 10175
spec 10168 112 10176
subst 10140 10143 10001 10165 10177
refl 10011
law 10179
subst 10139 10009 10001 10178 10180
subst 10015 10016 10002 10137 10181
* 9998 1
+ 10151 10123
= 10183 10184
* 9908 1
+ 10171 59
= 10186 10187
all 10188
spec 80 64 1764
spec 10189 9994 10190
spec 10185 1772 10191
subst 10000 10011 10002 10182 10192
subst 10000 10002 9858 10008 10193
* 9995 329
* 9998 420
= 10196 10183
refl 10195
law 10198
subst 10197 329 1772 1797 10199
* 1 420
= 9851 10201
= 9850 1
+ 64 9839
+ 10204 17
+ 1307 9862
+ 10206 1
+ 1307 9891
= 10207 10208
spec 9987 9839 9988
spec 10209 17 10210
= 9850 4698
= 9849 1
* 1 9901
* 5 25
+ 1307 59
= 10215 10216
spec 73 5 9275
spec 10217 9838 10218
= 9849 59
= 9833 1
= 9833 42
spec 4605 17 4606
refl 1020
law 10224
subst 10222 934 9838 10223 10225
subst 10221 9908 9901 9917 10226
refl 1023
law 10228
subst 10220 1020 9901 10227 10229
subst 10213 10214 10204 10219 10230
refl 1024
law 10232
subst 10212 1023 10204 10231 10233
subst 10203 10205 9995 10211 10234
refl 1025
law 10236
subst 10202 1024 9995 10235 10237
subst 9993 10195 9996 10200 10238
subst 9993 9996 9858 10194 10239
refl 1026
law 10241
subst 9992 1025 9858 10240 10242
subst 9854 9859 9848 9991 10243
subst 9853 1026 9848 10244 10242
+ 9842 9901
+ 9839 10246
+ 9837 10247
+ 64 10248
+ 17 10249
+ 17 9861
+ 9865 10251
+ 9862 10252
+ 9860 10253
+ 1307 10254
+ 112 10255
= 10256 1
+ 17 10248
+ 64 10258
+ 112 10254
+ 1307 10260
= 10261 9877
= 10260 1
+ 17 10247
+ 9837 10264
+ 112 10253
+ 9860 10266
= 10267 9884
= 10266 1
+ 17 10246
+ 9839 10270
+ 112 10252
+ 9862 10272
= 10273 9891
= 10272 1
+ 9842 9902
+ 112 10251
+ 9865 10277
= 10278 9898
refl 10276
law 10280
subst 10279 9902 9844 9907 10281
+ 112 9898
+ 9865 113
= 10283 10284
spec 4733 9842 4734
spec 10285 9901 10286
subst 10275 10276 9845 10282 10287
refl 10271
law 10289
subst 10274 10270 9845 10288 10290
+ 112 9891
+ 9862 113
= 10292 10293
spec 4733 9839 4734
spec 10294 10246 10295
subst 10269 10271 9846 10291 10296
refl 10265
law 10298
subst 10268 10264 9846 10297 10299
+ 112 9884
+ 9860 113
= 10301 10302
spec 4733 9837 4734
spec 10303 10247 10304
subst 10263 10265 9847 10300 10305
refl 10259
law 10307
subst 10262 10258 9847 10306 10308
+ 112 9877
+ 1307 113
= 10310 10311
spec 4733 64 4734
spec 10312 10248 10313
subst 10257 10259 9848 10309 10314
= 9835 113
= 9834 1
+ 1 798
+ 51 10318
* 10319 9901
+ 5 452
+ 51 10321
* 10322 10251
= 10323 1
+ 9837 10020
+ 64 10325
+ 9901 10326
+ 9860 10022
+ 1307 10328
+ 10251 10329
= 10330 1
+ 9842 9838
+ 9839 10332
+ 9837 10333
+ 64 10334
+ 5 10335
+ 9865 9861
+ 9862 10337
+ 9860 10338
+ 1307 10339
+ 17 10340
= 10341 1
+ 5 10334
+ 64 10343
+ 17 10339
+ 1307 10345
= 10346 9877
= 10345 1
+ 5 10333
+ 9837 10349
+ 17 10338
+ 9860 10351
= 10352 9884
= 10351 1
+ 5 10332
+ 9839 10355
+ 17 10337
+ 9862 10357
= 10358 9891
+ 17 9898
+ 9865 25
= 10360 10361
spec 9468 9842 9469
spec 10362 9838 10363
refl 10356
law 10365
subst 10359 10355 10246 10364 10366
+ 17 9891
+ 9862 25
= 10368 10369
spec 9468 9839 9469
spec 10370 10332 10371
subst 10354 10356 10247 10367 10372
refl 10350
law 10374
subst 10353 10349 10247 10373 10375
+ 17 9884
+ 9860 25
= 10377 10378
spec 9468 9837 9469
spec 10379 10333 10380
subst 10348 10350 10248 10376 10381
refl 10344
law 10383
subst 10347 10343 10248 10382 10384
+ 17 9877
+ 1307 25
= 10386 10387
spec 9468 64 9469
spec 10388 10334 10389
subst 10342 10344 10249 10385 10390
+ 9838 10326
+ 5 10392
+ 9861 10329
+ 17 10394
= 10395 25
= 10394 1
+ 9838 10325
+ 64 10398
+ 9861 10328
+ 1307 10400
= 10401 9877
= 10400 1
+ 9838 10020
+ 9837 10404
+ 9861 10022
+ 9860 10406
= 10407 9884
= 10406 1
+ 9838 9842
+ 9839 10410
+ 9861 9865
+ 9862 10412
= 10413 9891
spec 9915 9842 9916
refl 10411
law 10416
subst 10414 10410 10332 10415 10417
+ 9861 9891
+ 9862 9913
= 10419 10420
+ 9056 8
+ 9056 1
+ 5 10423
= 10422 10424
all 10425
spec 34 9838 1764
spec 10426 9839 10427
spec 10421 9842 10428
subst 10409 10411 10333 10418 10429
refl 10405
law 10431
subst 10408 10404 10333 10430 10432
+ 9861 9884
+ 9860 9913
= 10434 10435
spec 10426 9837 10427
spec 10436 10020 10437
subst 10403 10405 10334 10433 10438
refl 10399
law 10440
subst 10402 10398 10334 10439 10441
+ 9861 9877
+ 1307 9913
= 10443 10444
spec 10426 64 10427
spec 10445 10325 10446
subst 10397 10399 10335 10442 10447
refl 10393
law 10449
subst 10396 10392 10335 10448 10450
+ 10251 1
+ 17 9913
= 10452 10453
spec 9129 9838 9130
spec 10454 10326 10455
subst 10331 10393 10336 10451 10456
subst 10331 10336 10249 10391 10457
* 51 9901
* 10318 9901
+ 10459 10460
* 51 10251
* 10321 10251
+ 10462 10463
= 10464 1
+ 9901 10460
+ 10251 10463
= 10467 10452
= 10463 1
+ 9837 9842
+ 10204 10470
+ 9860 9865
+ 10206 10472
= 10473 1
+ 9839 10470
+ 64 10475
+ 9862 10472
+ 1307 10477
= 10478 9877
+ 9862 9884
+ 9860 9891
= 10480 10481
+ 9952 1
+ 5 10483
= 9955 10484
all 10485
spec 34 9839 1764
spec 10486 9837 10487
spec 10482 9842 10488
refl 10476
law 10490
subst 10479 10475 10325 10489 10491
spec 10209 10470 10210
subst 10474 10476 10326 10492 10493
* 798 9901
+ 10214 10495
* 5 10251
* 452 10251
+ 10497 10498
= 10499 1
+ 10204 10495
+ 10206 10498
= 10502 10207
= 10498 1
* 798 5
* 798 9838
+ 10505 10506
* 452 17
* 452 9861
+ 10508 10509
= 10510 1
+ 9837 10506
+ 9860 10509
= 10513 9884
= 10509 1
* 112 9838
* 1 10516
* 127 9861
* 5 10518
= 10519 59
= 10518 1
* 934 112
* 4290 127
= 10523 4604
refl 10522
law 10525
subst 10524 934 9838 10223 10526
= 1 10523
* 4290 1
* 127 882
= 10529 10530
spec 4619 17 4620
spec 10531 112 10532
subst 10528 10522 10516 10533 10526
subst 10521 10522 10075 10527 10534
subst 10521 10075 9841 10086 10535
refl 10517
law 10537
subst 10520 10516 9841 10536 10538
spec 4599 9838 4601
subst 10515 10517 9842 10539 10540
refl 10512
law 10542
subst 10514 10506 9842 10541 10543
+ 1 10509
= 10510 10545
= 10508 1
* 1 148
* 5 146
= 10549 59
spec 4605 5 4606
refl 10548
law 10552
subst 10550 148 355 10551 10553
spec 4599 5 4601
subst 10547 10548 9837 10554 10555
refl 10507
law 10557
subst 10546 10505 9837 10556 10558
subst 10511 10512 10470 10544 10559
* 452 25
+ 10508 4597
= 10561 10562
* 5925 8
* 5925 5
* 5925 1
+ 10565 10566
= 10564 10567
all 10568
spec 74 798 1764
spec 10569 5 10570
spec 10563 9838 10571
subst 10504 10507 10470 10560 10572
refl 10501
law 10574
subst 10503 10495 10470 10573 10575
+ 1 10498
= 10499 10577
refl 10496
law 10579
subst 10578 10214 10204 10219 10580
subst 10500 10501 10471 10576 10581
* 10321 1
+ 59 4597
= 10583 10584
spec 79 798 9301
spec 10585 9901 10586
subst 10469 10496 10471 10582 10587
subst 10469 10471 10326 10494 10588
refl 10466
law 10590
subst 10468 10460 10326 10589 10591
+ 1 10463
= 10464 10593
= 10462 1
* 51 9838
+ 218 10596
* 51 9861
+ 6467 10598
= 10599 1
+ 5 10596
+ 17 10598
= 10602 25
spec 56 9838 1764
refl 10601
law 10605
subst 10603 10596 9838 10604 10606
+ 1 10598
= 10599 10608
spec 56 5 1764
refl 10597
law 10611
subst 10609 218 5 10610 10612
subst 10600 10601 9901 10607 10613
* 51 25
+ 6467 55
= 10615 10616
* 51 8
+ 218 55
= 10618 10619
all 10620
spec 74 51 1764
spec 10621 5 10622
spec 10617 9838 10623
subst 10595 10597 9901 10614 10624
refl 10461
law 10626
subst 10594 10459 9901 10625 10627
subst 10465 10466 10327 10592 10628
* 10322 1
+ 55 10583
= 10630 10631
spec 9390 10318 9391
spec 10632 9901 10633
subst 10324 10461 10327 10629 10634
subst 10324 10327 10249 10458 10635
* 10319 1020
* 10322 9833
= 10638 10630
refl 10637
law 10640
subst 10639 1020 9901 10227 10641
* 1 9833
= 9834 10643
= 422 1
+ 10318 51
+ 10321 51
= 10647 1
+ 51 798
+ 1 10649
+ 5 304
+ 51 8
= 10651 10652
spec 34 1 1764
spec 33 51 10654
spec 10653 798 10655
+ 798 51
+ 1 10657
+ 452 51
+ 5 10659
= 10660 8
+ 1 452
= 5920 10662
spec 15 798 1764
spec 10663 51 10664
refl 10658
law 10666
subst 10661 10657 10649 10665 10667
+ 10321 1
+ 5 5920
= 10669 10670
spec 22 798 9171
spec 10671 51 10672
subst 10648 10658 10650 10668 10673
subst 10648 10650 10319 10656 10674
s 10318
= 1 10647
+ 10318 0
s 10678
+ 10321 0
s 10680
= 10681 193
add0 10318
law 10683
refl 10679
law 10685
subst 10682 10678 10318 10684 10686
addS 10318 0
law 10688
subst 10648 10679 10676 10687 10689
refl 10646
law 10691
subst 10677 10646 10676 10690 10692
= 422 193
= 421 1
* 1772 1
* 4725 5
= 10697 1
+ 55 882
+ 218 3855
= 10700 1
+ 1 882
+ 5 3855
= 10703 8
refl 10702
law 10705
subst 10704 882 798 4607 10706
+ 1 3855
= 10700 10708
refl 10699
law 10710
subst 10709 55 1 9768 10711
subst 10701 10702 10318 10707 10712
* 4725 1
+ 55 3780
= 10714 10715
spec 9390 112 9391
spec 10716 1 10717
subst 10698 10699 10318 10713 10718
= 421 64
refl 616
law 10721
subst 10720 329 1772 1797 10722
subst 10695 10696 10318 10719 10723
refl 1019
law 10725
subst 10694 616 10318 10724 10726
subst 10645 10676 10646 10693 10727
subst 10645 10646 10319 10675 10728
refl 1021
law 10730
subst 10644 1019 10319 10729 10731
subst 10317 10637 10320 10642 10732
subst 10317 10320 10249 10636 10733
refl 1022
law 10735
subst 10316 1021 10249 10734 10736
subst 9836 10250 9848 10315 10737
subst 9836 9848 1026 10245 10738
gen 10739
gen 10740
gen 10741
gen 10742
mp 1031 9832 10743
intro 10744
imp 1000 8572
all 10746
imp 10747 89
all 10748
imp 10749 89
imp 204 10750
all 10751
spec 10751 1 1764
spec 92 1 1764
mp 92 10753 10754
intro 10755
imp 628 8572
all 10757
imp 10758 89
all 10759
imp 10760 89
imp 292 10761
imp 10751 10762
all 10763
= 7 0
imp 10765 89
all 10766
imp 10767 89
imp 10768 1009
all 10769
imp 10770 89
all 10771
imp 10772 89
imp 97 10773
ind 10751
* 6 112
s 10776
* 10777 1
* 238 0
s 10779
= 10778 10780
imp 10781 89
all 10782
imp 10783 89
imp 10768 10784
all 10785
spec 10771 0 1764
spec 181 1 1764
imp 97 186
imp 236 10789
imp 108 2831
imp 1582 10791
all 10792
spec 125 193 1764
spec 10793 0 10794
spec 10790 1 10795
mp 10768 10796 1764
mp 97 10797 5434
mp 180 10788 10798
intro 10799
dne 10800
intro 10801
gen 10802
mp 10786 10787 10803
intro 10804
intro 10805
mp 10774 10775 10806
spec 8509 5 8510
mp 102 10808 8512
mp 292 10809 1764
mp 204 1764 10810
= 7 420
imp 10812 89
all 10813
imp 10814 89
* 7999 17
s 10816
= 8582 10817
imp 10818 89
all 10819
imp 10820 89
imp 10815 10821
all 10822
imp 10823 89
all 10824
imp 10825 89
* 961 5
= 10827 8796
imp 10828 89
all 10829
imp 10830 89
imp 10831 89
all 10832
= 113 112
imp 10834 89
all 10835
imp 10836 89
* 1071 5
= 10838 8808
imp 10839 89
all 10840
imp 10841 89
imp 10842 89
all 10843
imp 10844 89
imp 5536 10845
imp 8738 10846
imp 7997 10847
imp 1487 10848
imp 2516 8043
imp 308 10850
all 10851
* 1148 5
s 8834
= 10853 10854
imp 10855 89
all 10856
imp 10857 89
imp 10858 89
all 10859
imp 10860 89
imp 292 10861
imp 8120 10862
imp 10852 10863
imp 2550 10864
all 10865
= 59 400
imp 10867 89
all 10868
imp 10869 89
imp 562 10870
imp 308 10871
all 10872
* 1180 5
* 7277 1
s 10875
= 10874 10876
imp 10877 89
all 10878
imp 10879 89
imp 10880 89
all 10881
imp 10882 89
imp 292 10883
imp 956 10884
imp 10873 10885
imp 2611 10886
all 10887
all 10888
spec 977 112 1764
spec 10889 17 10890
spec 10866 17 10891
spec 10849 5 10892
mp 945 10893 1764
mp 952 10894 1764
spec 92 17 1764
mp 10837 10895 10896
mp 1201 10897 1764
= 7 531
imp 10899 89
all 10900
imp 10901 89
* 8939 17
s 10903
= 8971 10904
imp 10905 89
all 10906
imp 10907 89
imp 10902 10908
all 10909
imp 10910 89
all 10911
imp 10912 89
= 7 748
imp 10914 89
all 10915
imp 10916 89
* 8259 1
* 8290 17
s 10919
= 10918 10920
imp 10921 89
all 10922
imp 10923 89
imp 10917 10924
all 10925
imp 10926 89
all 10927
imp 10928 89
* 127 10904
+ 10930 17
* 8939 10931
s 10932
= 8971 10933
imp 10934 89
all 10935
imp 10936 89
imp 10902 10937
all 10938
* 17 8796
+ 10940 1
spec 10927 10941 1764
* 1180 1
= 10943 5
imp 10944 89
all 10945
imp 10946 89
s 9048
* 8636 10948
* 112 10948
+ 10950 5
* 7999 10951
s 10952
= 1 10933
* 8939 1
s 10955
* 127 10956
+ 10957 1
* 8939 10958
s 10959
* 8941 10956
= 10960 10961
* 8290 1
s 10963
* 5 10964
+ 10965 1
* 8290 10966
s 10967
* 8290 5
s 10969
* 10970 10964
= 10968 10971
all 10972
spec 988 7999 1764
spec 10973 112 10974
spec 10962 5 10975
refl 10953
law 10977
subst 10954 10953 10949 10976 10978
imp 1885 89
* 8941 10904
= 8971 10981
imp 10982 89
all 10983
imp 10984 89
* 8290 252
s 10986
= 10943 10987
imp 10988 89
all 10989
imp 10990 89
* 10987 5
= 10943 10992
imp 10993 89
all 10994
imp 10995 89
imp 10991 10996
= 8891 17
imp 10998 89
all 10999
imp 11000 89
= 8891 69
imp 11002 89
all 11003
imp 11004 89
imp 11001 11005
all 11006
* 193 395
s 11008
spec 893 11009 1764
spec 11007 8636 11010
spec 10997 10948 11011
= 10918 10987
imp 11013 89
all 11014
imp 11015 89
imp 8968 11016
spec 11017 1 1764
spec 210 1 1764
spec 209 127 11019
spec 896 1 1764
spec 895 127 11021
mp 10902 11022 1764
mp 1556 11020 11023
mp 10980 11024 1764
mp 2988 11018 11025
mp 8975 11012 11026
mp 10985 1764 11027
intro 11028
* 8290 112
s 11030
* 10987 11031
= 10918 11032
imp 11033 89
all 11034
imp 11035 89
subst 2996 1 127 1764 3058
* 748 400
s 11038
* 11039 1
= 11040 5
imp 11041 89
all 11042
imp 11043 89
* 10948 8636
= 1 10981
* 8941 1
* 1 8941
= 11047 11048
spec 66 8636 1764
spec 11049 10948 11050
refl 10949
law 11052
subst 11046 10949 11045 11051 11053
* 7247 1
= 11055 10904
imp 11056 89
all 11057
imp 11058 89
= 11040 11031
imp 11060 89
all 11061
imp 11062 89
* 11031 5
= 11040 11064
imp 11065 89
all 11066
imp 11067 89
imp 11063 11068
* 1835 511
s 11070
* 11071 1
= 11072 17
imp 11073 89
all 11074
imp 11075 89
= 11072 69
imp 11077 89
all 11078
imp 11079 89
imp 11076 11080
all 11081
spec 893 7218 1764
spec 11082 10948 11083
spec 11069 8636 11084
* 7218 17
= 11086 10948
spec 11057 17 1764
mp 11087 11088 1764
intro 11089
mp 11059 11085 11090
subst 11044 11045 10949 11054 11091
subst 11036 127 1 11037 11092
mp 10985 1764 11093
intro 11094
mp 10980 11029 11095
intro 11096
dne 11097
subst 10947 10949 10953 10979 11098
intro 11099
gen 11100
mp 10939 10942 11101
intro 11102
mp 10929 1764 11103
intro 11104
gen 11105
mp 10830 1764 11106
intro 11107
dne 11108
mp 10913 1764 11109
intro 11110
gen 11111
mp 10833 10898 11112
intro 11113
dne 11114
mp 10826 1764 11115
intro 11116
gen 11117
mp 10749 10811 11118
intro 11119
dne 11120
intro 11121
intro 11122
gen 11123
mp 10764 10807 11124
mp 10752 10756 11125
intro 11126
intro 11127
gen 11128
gen 11129
mp 1018 10745 11130
intro 11131
s 148
* 17 11133
+ 11134 5
* 112 11135
s 11136
= 11137 1
* 17 17
* 5 11139
* 1 11140
+ 5320 1307
+ 11141 11142
+ 51 11143
s 934
* 11145 11133
= 1 11146
= 11146 1
+ 51 1307
+ 51 5320
* 11149 11150
+ 51 9838
+ 51 355
* 11152 11153
= 11154 1
+ 11141 1307
+ 11150 11156
* 5 9841
+ 11158 9838
+ 11153 11159
= 11160 1
+ 5320 11156
+ 51 11162
+ 355 11159
+ 51 11164
= 11165 304
+ 11158 1
+ 355 11167
+ 355 1
+ 11158 11169
= 11168 11170
+ 6302 8
+ 6302 1
+ 5 11173
= 11172 11174
all 11175
spec 34 5320 1764
spec 11176 11141 11177
spec 11171 1307 11178
refl 11163
law 11180
subst 11166 11162 11143 11179 11181
+ 11153 1
+ 51 11169
= 11183 11184
+ 9386 1
= 11186 10652
all 11187
spec 23 51 1764
spec 11188 5320 11189
spec 11185 11156 11190
subst 11161 11163 11144 11182 11191
* 51 11150
* 1307 11150
+ 11193 11194
* 51 11153
* 9838 11153
+ 11196 11197
= 11198 1
+ 11150 11194
+ 11153 11197
= 11201 11183
= 11197 1
+ 1307 11141
+ 9838 1
+ 1 9838
= 11205 11206
spec 15 1307 1764
spec 11207 11141 11208
* 1307 5320
+ 10144 11210
* 9838 51
* 9838 355
+ 11212 11213
= 11214 1
+ 1307 11210
+ 9838 11213
= 11217 11205
= 11213 1
* 1 11139
* 5 11220
* 5 9840
* 17 11222
= 11223 1
* 64 11139
spec 10153 11139 10154
* 59 11139
* 69 9840
* 1 9840
= 11228 11229
= 70 5320
spec 66 5 1764
spec 11231 1 11232
refl 11227
law 11234
subst 11230 59 64 11233 11235
= 1 11228
* 148 1
* 112 59
= 11238 11239
all 11240
spec 86 5 1764
spec 11241 1 11242
spec 84 11139 11243
subst 11237 11227 11221 11244 11235
subst 11224 11227 11225 11236 11245
subst 11224 11225 11141 11226 11246
* 17 5320
* 5 11248
* 112 355
* 17 11250
= 11251 70
= 11250 1
* 5320 17
* 355 1
* 5 882
= 11255 11256
spec 85 17 4600
spec 11257 17 11258
* 70 17
* 148 112
= 11261 798
= 882 798
spec 66 17 1764
spec 11263 1 11264
refl 11260
law 11266
subst 11262 70 5320 11265 11267
= 1 11261
spec 10083 1 10084
spec 11240 17 11270
subst 11269 11260 11248 11271 11267
subst 11253 11260 11254 11268 11272
subst 11253 11254 11220 11259 11273
refl 11249
law 11275
subst 11252 11248 11220 11274 11276
* 17 882
= 10171 11278
spec 11241 17 11242
spec 11279 5320 11280
subst 11219 11249 11221 11277 11281
subst 11219 11221 11141 11247 11282
refl 11216
law 11284
subst 11218 11210 11141 11283 11285
+ 1 11213
= 11214 11287
spec 53 1307 1764
refl 11211
law 11290
subst 11288 10144 1307 11289 11291
subst 11215 11216 11204 11286 11292
* 9838 304
+ 11212 10171
= 11294 11295
* 9861 8
* 9861 5
+ 11298 10080
= 11297 11299
all 11300
spec 74 1307 1764
spec 11301 51 11302
spec 11296 5320 11303
subst 11203 11211 11204 11293 11304
subst 11203 11204 11156 11209 11305
refl 11200
law 11307
subst 11202 11194 11156 11306 11308
+ 1 11197
= 11198 11310
= 11196 1
* 51 51
* 51 5320
+ 11313 11314
* 51 355
+ 11313 11316
= 11317 1
+ 51 11314
+ 51 11316
= 11320 304
spec 56 5320 1764
refl 11319
law 11323
subst 11321 11314 5320 11322 11324
+ 1 11316
= 11317 11326
spec 56 51 1764
refl 11315
law 11329
subst 11327 11313 51 11328 11330
subst 11318 11319 11150 11325 11331
* 51 304
+ 11313 55
= 11333 11334
spec 10621 51 10622
spec 11335 5320 11336
subst 11312 11315 11150 11332 11337
refl 11195
law 11339
subst 11311 11193 11150 11338 11340
subst 11199 11200 11157 11309 11341
* 11152 1
+ 55 10171
= 11343 11344
spec 9390 1307 9391
spec 11345 11150 11346
subst 11155 11195 11157 11342 11347
subst 11155 11157 11144 11192 11348
* 11149 979
* 11152 11133
= 11351 11343
= 11133 1
+ 5320 51
+ 1 355
= 11169 11355
spec 15 5320 1764
spec 11356 51 11357
s 5320
+ 355 51
= 1 11360
= 11360 1
+ 5320 0
s 11363
+ 355 0
s 11365
= 11366 193
add0 5320
law 11368
refl 11364
law 11370
subst 11367 11363 5320 11369 11371
addS 5320 0
law 11373
subst 11362 11364 11359 11372 11374
refl 11354
law 11376
subst 11361 11354 11359 11375 11377
= 11133 193
refl 979
law 11380
subst 11379 70 5320 11265 11381
subst 11353 11359 11354 11378 11382
subst 11353 11354 11150 11358 11383
refl 11350
law 11385
subst 11352 979 11150 11384 11386
* 1 11133
= 11146 11388
= 11145 1
+ 1307 51
spec 11207 51 11208
s 1307
+ 9838 51
= 1 11394
= 11394 1
+ 1307 0
s 11397
+ 9838 0
s 11399
= 11400 193
add0 1307
law 11402
refl 11398
law 11404
subst 11401 11397 1307 11403 11405
addS 1307 0
law 11407
subst 11396 11398 11393 11406 11408
refl 11391
law 11410
subst 11395 11391 11393 11409 11411
= 11145 193
spec 11263 5 11264
refl 984
law 11415
subst 11413 69 1307 11414 11416
subst 11390 11393 11391 11412 11417
subst 11390 11391 11149 11392 11418
refl 985
law 11420
subst 11389 984 11149 11419 11421
subst 11148 11350 11151 11387 11422
subst 11148 11151 11144 11349 11423
subst 11147 985 11144 11424 11421
+ 11143 51
+ 355 9838
+ 11158 11427
+ 11428 51
= 11429 1
+ 51 11142
+ 11141 11431
+ 11158 304
+ 51 11167
= 11433 11434
* 17 9864
+ 11436 8
+ 11436 1
+ 5 11438
= 11437 11439
all 11440
spec 34 11141 1764
spec 11441 51 11442
spec 11435 11142 11443
+ 11142 51
+ 11141 11445
+ 11427 51
+ 11158 11447
= 11448 11167
= 11447 1
+ 5320 11149
+ 355 304
= 11452 11184
spec 11176 51 11177
spec 11453 1307 11454
+ 5320 11391
+ 355 11394
= 11457 11169
refl 11456
law 11459
subst 11458 11391 11149 11392 11460
+ 11427 1
+ 355 11205
= 11462 11463
+ 6302 5
+ 11465 1
= 11466 11172
all 11467
spec 23 5320 1764
spec 11468 1307 11469
spec 11464 51 11470
subst 11450 11456 11451 11461 11471
subst 11450 11451 11431 11455 11472
refl 11446
law 11474
subst 11449 11445 11431 11473 11475
+ 11428 1
+ 11158 11462
= 11477 11478
+ 11436 5
+ 11480 1
= 11481 11437
all 11482
spec 23 11141 1764
spec 11483 11142 11484
spec 11479 51 11485
subst 11430 11446 11432 11476 11486
subst 11430 11432 11144 11444 11487
s 11143
= 1 11429
+ 11143 0
s 11491
+ 11428 0
s 11493
= 11494 193
add0 11143
law 11496
refl 11492
law 11498
subst 11495 11491 11143 11497 11499
addS 11143 0
law 11501
subst 11430 11492 11489 11500 11502
refl 11426
law 11504
subst 11490 11426 11489 11503 11505
= 11137 193
= 11136 1
* 1 1307
+ 11509 5
+ 1 11510
* 17 11511
* 5 9838
+ 11513 17
+ 5 11514
* 112 11515
= 11516 1
* 17 11510
+ 70 11518
* 112 11514
+ 148 11520
= 11521 1
+ 5320 11518
+ 355 11520
= 11524 11169
= 11520 1
* 17 11509
+ 11527 69
* 112 11513
+ 11529 934
= 11530 1
+ 11141 69
+ 11158 934
= 11533 11167
refl 11532
law 11535
subst 11534 69 1307 11414 11536
+ 1 934
= 11530 11538
= 11529 1
* 17 1307
* 1 11541
* 5 10516
= 11543 59
= 10516 1
* 1307 17
spec 11279 17 11280
* 69 17
= 10522 798
refl 11548
law 11550
subst 11549 69 1307 11414 11551
= 1 10522
* 934 1
* 112 70
= 11554 11555
spec 10083 5 10084
spec 11556 17 11557
subst 11553 11548 11541 11558 11551
subst 11545 11548 11546 11552 11559
subst 11545 11546 11140 11547 11560
refl 11542
law 11562
subst 11544 11541 11140 11561 11563
* 5320 1307
spec 11257 1307 11258
* 70 1307
* 148 9838
= 11568 9839
refl 11567
law 11570
subst 11569 70 5320 11265 11571
= 1 11568
spec 11240 1307 11270
subst 11573 11567 11527 11574 11571
subst 11540 11567 11565 11572 11575
subst 11540 11565 11542 11566 11576
subst 11540 11542 11141 11564 11577
refl 11528
law 11579
subst 11539 11527 11141 11578 11580
subst 11531 11532 11156 11537 11581
+ 11513 1
* 112 11583
+ 11529 882
= 11584 11585
spec 10053 11509 10054
spec 11586 5 11587
subst 11526 11528 11156 11582 11588
refl 11523
law 11590
subst 11525 11518 11156 11589 11591
+ 1 11520
= 11521 11593
refl 11519
law 11595
subst 11594 70 5320 11265 11596
subst 11522 11523 11162 11592 11597
spec 10053 1 10054
spec 9238 11510 11599
subst 11517 11519 11162 11598 11600
subst 11517 11162 11143 11179 11601
= 11136 882
= 11135 1
+ 11510 1
+ 11514 5
= 11606 1
+ 11509 13
+ 11513 8
+ 5 11583
= 11609 11610
* 17 9861
+ 11612 8
+ 11612 1
+ 5 11614
= 11613 11615
all 11616
spec 34 11509 1764
spec 11617 1 11618
spec 11611 5 11619
+ 11509 8
+ 11513 18
= 11622 11583
refl 11621
law 11624
subst 11623 8 13 9426 11625
+ 11514 1
+ 11513 25
= 11627 11628
+ 11612 5
+ 11630 1
= 11631 11613
all 11632
spec 23 11509 1764
spec 11633 5 11634
spec 11629 1 11635
subst 11607 11621 11608 11626 11636
subst 11607 11608 11511 11620 11637
= 11135 13
= 11134 1
* 5 11150
* 17 11153
= 11642 1
+ 5 11509
spec 8545 11509 8546
* 5 5320
+ 9222 11646
* 17 355
+ 9225 11648
= 11649 1
+ 5 11646
+ 17 11648
= 11652 25
= 11648 1
* 64 17
spec 10153 17 10154
* 59 17
* 69 112
= 11658 798
refl 11657
law 11660
subst 11659 59 64 11233 11661
= 1 11658
spec 84 17 11243
subst 11663 11657 11646 11664 11661
subst 11654 11657 11655 11662 11665
subst 11654 11655 11509 11656 11666
refl 11651
law 11668
subst 11653 11646 11509 11667 11669
+ 1 11648
= 11649 11671
refl 11647
law 11673
subst 11672 9222 5 4383 11674
subst 11650 11651 11644 11670 11675
spec 9254 5320 9255
subst 11643 11647 11644 11676 11677
subst 11643 11644 11510 11645 11678
= 11134 70
refl 980
law 11681
subst 11680 979 11150 11384 11682
subst 11640 11641 11510 11679 11683
refl 981
law 11685
subst 11639 980 11510 11684 11686
subst 11604 11605 11511 11638 11687
refl 982
law 11689
subst 11603 981 11511 11688 11690
subst 11508 11512 11143 11602 11691
refl 983
law 11693
subst 11507 982 11143 11692 11694
subst 11138 11489 11426 11506 11695
subst 11138 11426 11144 11488 11696
subst 11138 11144 985 11425 11697
gen 11698
gen 11699
gen 11700
mp 989 11132 11701
intro 11702
* 6568 5
* 7218 1
s 11705
= 11704 11706
imp 11707 89
all 11708
imp 11709 89
imp 11710 89
all 11711
imp 11712 89
= 58 252
imp 11714 89
all 11715
spec 7996 193 1764
spec 483 1 1764
mp 483 11717 11718
= 113 127
imp 11720 89
all 11721
imp 11722 89
imp 1117 186
imp 7843 11724
spec 10793 17 10794
spec 11725 112 11726
+ 193 5
= 11728 17
spec 998 5 1764
+ 6 17
= 11731 1
+ 51 13
+ 168 5
= 1 11734
= 11734 1
+ 4670 5
= 11737 1
+ 51 18
= 11739 304
refl 10652
law 11741
subst 11740 8 13 9426 11742
+ 4670 1
+ 51 25
= 11744 11745
spec 11188 5 11189
spec 11746 1 11747
subst 11738 10652 11733 11743 11748
= 11734 13
= 168 1
+ 5 51
spec 8545 51 8546
= 1 4697
= 4697 1
+ 5 0
s 11756
= 4704 193
add0 5
law 11759
refl 11757
law 11761
subst 11758 11756 5 11760 11762
addS 5 0
law 11764
subst 11755 11757 6 11763 11765
refl 11752
law 11767
subst 11754 11752 6 11766 11768
subst 11751 11752 9386 11753 11769
refl 7
law 11771
subst 11750 6 9386 11770 11772
subst 11736 11186 11733 11749 11773
subst 11735 7 11733 11774 11772
+ 304 5
spec 11188 1 11189
spec 11187 5 11777
= 11731 42
+ 1 51
spec 15 1 1764
spec 14 51 11781
= 1 11752
= 11752 1
+ 1 0
s 11785
= 11757 193
add0 1
law 11788
refl 11786
law 11790
subst 11787 11785 1 11789 11791
addS 1 0
law 11793
subst 11784 11786 193 11792 11794
refl 11780
law 11796
subst 11783 11780 193 11795 11797
subst 1770 11780 304 11782 11798
refl 11728
law 11800
subst 11779 193 304 11799 11801
subst 11732 11776 11733 11778 11802
subst 11732 11733 7 11775 11803
subst 11732 7 17 1764 11804
mp 11729 11730 11805
intro 11806
mp 1000 11727 11807
mp 11723 11808 1764
mp 5536 11719 11809
* 8141 5
s 11055
= 11811 11812
imp 11813 89
all 11814
imp 11815 89
imp 11816 89
all 11817
imp 11818 89
* 6568 1
* 6567 6567
* 6567 11821
s 11822
= 11820 11823
imp 11824 89
all 11825
= 304 6567
imp 11827 89
all 11828
imp 11829 89
spec 932 957 1764
= 304 421
imp 11832 89
all 11833
imp 11834 89
imp 308 11835
imp 8742 11836
spec 816 168 1764
spec 11837 252 11838
mp 5785 11839 8773
mp 2550 11840 1764
mp 11830 11831 11841
* 531 400
s 11843
* 11844 5
s 11040
= 11845 11846
imp 11847 89
all 11848
imp 11849 89
imp 11850 89
all 11851
imp 11852 89
* 420 17
* 420 8140
* 11854 11855
+ 11856 5
* 8141 11857
= 11858 11812
imp 11859 89
all 11860
imp 11861 89
* 329 6567
* 3922 11863
+ 11864 1
spec 11851 11865 1764
* 6568 11865
* 7218 11864
s 11868
= 11867 11869
spec 11860 11864 1764
= 11858 1
* 6568 11864
+ 11873 11820
* 8141 11856
+ 11875 11811
= 11876 1
+ 11873 11823
* 8140 8140
* 8140 11879
s 11880
+ 11875 11881
= 11882 1
* 1070 11864
s 11884
+ 11873 11885
* 7131 11856
s 11887
+ 11875 11888
= 11889 1
+ 6568 1070
* 11891 11864
s 11892
+ 8141 7131
* 11894 11856
s 11895
* 1 11856
s 11897
= 11896 11898
= 1 7247
= 7247 1
+ 329 168
* 11902 395
s 11903
+ 420 329
* 11905 309
s 11906
= 11907 1
+ 6567 1070
s 11909
= 1 11894
+ 8141 1
+ 8140 1
s 11913
= 11912 11914
spec 11 6567 1764
spec 11915 1070 11916
refl 11891
law 11918
subst 11911 11891 11910 11917 11919
= 11907 193
* 11905 1
+ 600 616
= 11922 11923
+ 531 5
* 11925 1
* 531 1
+ 11927 59
= 11926 11928
all 11929
spec 80 329 1764
spec 11930 168 11931
spec 11924 395 11932
refl 11904
law 11934
subst 11921 11903 11909 11933 11935
subst 11908 11910 11891 11920 11936
s 4491
= 7247 11938
+ 329 17
s 11940
= 1 11905
addS 329 17
law 11943
refl 11902
law 11945
subst 11942 11902 11941 11944 11946
= 531 193
+ 420 112
= 1 11949
refl 11940
law 11951
subst 11950 11940 127 1764 11952
refl 420
law 11954
subst 11948 127 11940 11953 11955
subst 9397 11941 11902 11947 11956
refl 7218
law 11958
subst 11939 420 11902 11957 11959
subst 11901 11904 11891 11937 11960
subst 11900 7218 11891 11961 11959
refl 11893
law 11963
subst 11899 11891 7218 11962 11964
+ 11873 11884
s 11966
+ 11875 11887
s 11968
= 11969 193
= 1 11895
* 11894 1
* 8141 1
* 7131 1
+ 11973 11974
= 11972 11975
+ 11844 5
* 11977 1
* 11844 1
+ 11979 59
= 11978 11980
all 11981
spec 80 6568 1764
spec 11982 1070 11983
spec 11976 11864 11984
refl 11892
law 11986
subst 11971 11892 11966 11985 11987
refl 11967
law 11989
subst 11970 11966 11892 11988 11990
addS 11873 11884
law 11992
subst 11890 11967 11893 11991 11993
subst 11890 11893 11869 11965 11994
+ 11875 193
= 11882 11996
= 1 11887
= 11887 1
* 168 3922
* 395 11863
* 12000 12001
* 309 11855
* 1 12003
= 12004 11880
* 329 11854
= 1 12006
= 12006 1
* 168 5
* 329 12009
* 329 17
* 420 12011
= 12012 600
refl 12010
law 12014
subst 12013 12009 395 1764 12015
+ 11513 355
+ 1307 12017
+ 5 12018
= 1 12012
= 12012 1
+ 5 1307
* 1772 12022
* 4725 9843
= 12024 1
+ 12022 12017
+ 9843 1
+ 17 11205
= 12027 12028
spec 9129 1307 9130
spec 12029 12017 12030
* 51 12022
* 112 12022
+ 12032 12033
* 51 9843
* 127 9843
+ 12035 12036
= 12037 1
+ 12022 12033
+ 9843 12036
= 12040 12027
= 12036 1
+ 355 11513
+ 1 6302
= 11173 12044
spec 15 355 1764
spec 12045 11513 12046
* 112 1307
+ 148 12048
* 127 9838
+ 146 12050
= 12051 1
+ 355 12048
+ 6302 12050
= 12054 11173
= 12050 1
* 5 934
* 17 4290
= 12058 70
refl 12057
law 12060
subst 12059 934 9838 10223 12061
* 355 17
* 6302 1
* 17 3780
= 12064 12065
spec 11241 112 11242
spec 12066 17 12067
* 148 17
* 146 112
= 12070 798
refl 12069
law 12072
subst 12071 148 355 10551 12073
= 1 12070
* 146 1
* 127 70
= 12076 12077
spec 4619 5 4620
spec 12078 17 12079
subst 12075 12069 12048 12080 12073
subst 12056 12069 12063 12074 12081
subst 12056 12063 12057 12068 12082
subst 12056 12057 11513 12062 12083
refl 12053
law 12085
subst 12055 12048 11513 12084 12086
+ 1 12050
= 12051 12088
refl 12049
law 12090
subst 12089 148 355 10551 12091
subst 12052 12053 12043 12087 12092
* 127 25
+ 146 3780
= 12094 12095
* 252 8
+ 4615 3785
= 12097 12098
all 12099
spec 74 112 1764
spec 12100 5 12101
spec 12096 1307 12102
subst 12042 12049 12043 12093 12103
subst 12042 12043 12017 12047 12104
refl 12039
law 12106
subst 12041 12033 12017 12105 12107
+ 1 12036
= 12037 12109
= 12035 1
* 51 1307
+ 218 12112
+ 6467 10596
= 12114 1
+ 5 12112
+ 17 10596
= 12117 25
spec 56 1307 1764
refl 12116
law 12120
subst 12118 12112 1307 12119 12121
+ 1 10596
= 12114 12123
refl 12113
law 12125
subst 12124 218 5 10610 12126
subst 12115 12116 12022 12122 12127
spec 10617 1307 10623
subst 12111 12113 12022 12128 12129
refl 12034
law 12131
subst 12110 12032 12022 12130 12132
subst 12038 12039 12026 12108 12133
spec 10716 12022 10717
subst 12025 12034 12026 12134 12135
subst 12025 12026 12019 12031 12136
* 1772 12009
* 4725 12011
= 12139 10714
= 12011 1
* 4670 5
* 1772 17
= 12143 1
+ 218 69
+ 6467 934
= 12146 1
+ 5 69
+ 17 934
= 12149 25
refl 12148
law 12151
subst 12150 69 1307 11414 12152
= 12146 11538
refl 12145
law 12155
subst 12154 218 5 10610 12156
subst 12147 12148 12022 12153 12157
= 10696 10699
spec 9390 17 9391
spec 12159 5 12160
subst 12144 12145 12022 12158 12161
= 12011 5320
refl 12009
law 12164
subst 12163 168 4670 4715 12165
subst 12141 12142 12022 12162 12166
refl 12138
law 12168
subst 12140 12009 12022 12167 12169
* 1 12011
= 12012 12171
subst 12172 329 1772 1797 12015
subst 12021 12138 12023 12170 12173
subst 12021 12023 12019 12137 12174
subst 12020 12010 12019 12175 12015
+ 5 355
* 4670 12177
+ 17 6302
* 1772 12179
= 12180 1
+ 1307 11513
+ 12177 12182
+ 9838 11612
+ 12179 12184
= 12185 1
+ 355 12182
+ 5 12187
+ 6302 12184
+ 17 12189
= 12190 25
= 12189 1
+ 1307 12043
+ 6302 11612
+ 9838 12194
= 12195 11205
refl 12193
law 12197
subst 12196 12043 12017 12047 12198
+ 6302 11205
+ 9838 11173
= 12200 12201
+ 1219 8
+ 1219 1
+ 5 12204
= 12203 12205
all 12206
spec 34 355 1764
spec 12207 1307 12208
spec 12202 11513 12209
subst 12192 12193 12018 12199 12210
refl 12188
law 12212
subst 12191 12187 12018 12211 12213
+ 12179 1
+ 17 11173
= 12215 12216
spec 9129 355 9130
spec 12217 12182 12218
subst 12186 12188 12019 12214 12219
* 51 12177
* 17 12177
+ 12221 12222
* 51 12179
* 112 12179
+ 12224 12225
= 12226 1
+ 12177 12222
+ 12179 12225
= 12229 12215
= 12225 1
+ 69 11648
* 112 6302
+ 934 12233
= 12234 1
+ 1307 11648
+ 9838 12233
= 12237 11205
= 12233 1
* 1307 112
spec 11279 112 11280
* 934 127
= 12242 4604
refl 11658
law 12244
subst 12243 69 1307 11414 12245
= 1 12242
spec 11556 112 11557
subst 12247 11658 11648 12248 12245
subst 12239 11658 12240 12246 12249
subst 12239 12240 11513 12241 12250
refl 12236
law 12252
subst 12238 11648 11513 12251 12253
+ 1 12233
= 12234 12255
refl 12232
law 12257
subst 12256 69 1307 11414 12258
subst 12235 12236 12182 12254 12259
* 112 25
+ 934 882
= 12261 12262
spec 10053 5 10054
spec 12263 355 12264
subst 12231 12232 12182 12260 12265
refl 12228
law 12267
subst 12230 12222 12182 12266 12268
+ 1 12225
= 12226 12270
= 12224 1
+ 218 11316
* 51 6302
+ 6467 12274
= 12275 1
+ 5 11316
+ 17 12274
= 12278 25
spec 56 355 1764
refl 12277
law 12281
subst 12279 11316 355 12280 12282
+ 1 12274
= 12275 12284
refl 12273
law 12286
subst 12285 218 5 10610 12287
subst 12276 12277 12177 12283 12288
spec 10617 355 10623
subst 12272 12273 12177 12289 12290
refl 12223
law 12292
subst 12271 12221 12177 12291 12293
subst 12227 12228 12183 12269 12294
spec 12159 12177 12160
subst 12181 12223 12183 12295 12296
subst 12181 12183 12019 12220 12297
* 4670 3922
* 1772 11854
= 12300 10696
= 11854 1
* 1772 5
* 4725 17
= 12304 1
+ 218 148
+ 6467 146
= 12307 1
+ 5 148
+ 17 146
= 12310 25
refl 12309
law 12312
subst 12311 148 355 10551 12313
+ 1 146
= 12307 12315
refl 12306
law 12317
subst 12316 218 5 10610 12318
subst 12308 12309 12177 12314 12319
spec 10716 5 10717
subst 12305 12306 12177 12320 12321
= 11854 5320
refl 3922
law 12324
subst 12323 329 1772 1797 12325
subst 12302 12303 12177 12322 12326
refl 12299
law 12328
subst 12301 3922 12177 12327 12329
* 1 11854
= 12006 12331
refl 12000
law 12333
subst 12332 168 4670 4715 12334
subst 12008 12299 12178 12330 12335
subst 12008 12178 12019 12298 12336
subst 12008 12019 12010 12176 12337
subst 12008 12010 6567 12016 12338
subst 12007 12000 6567 12339 12334
* 8140 1
= 12341 11880
= 1 12003
= 12003 1
* 395 329
* 12345 6567
* 309 420
* 12347 8140
* 1 8140
= 12348 12349
* 309 1
= 12351 4491
spec 66 395 1764
spec 12352 329 12353
refl 12346
law 12355
subst 12350 12345 6567 12354 12356
= 1 12348
* 12347 1
* 309 600
= 12359 12360
* 400 5
* 12362 1
* 400 59
= 12363 12364
all 12365
spec 86 395 1764
spec 12366 329 12367
spec 12361 6567 12368
subst 12358 12346 12001 12369 12356
subst 12344 12346 11821 12357 12370
refl 12001
law 12372
subst 12343 12001 11821 12371 12373
refl 11822
law 12375
subst 12342 11821 12001 12374 12376
subst 12005 6567 12000 12340 12377
* 11854 1
* 7131 12379
* 12006 12351
= 12380 12381
* 7177 59
* 400 1
* 421 12384
= 12383 12385
all 12386
* 531 17
* 12388 59
* 532 70
= 12389 12390
all 12391
all 12392
spec 940 168 1764
spec 12393 395 12394
spec 12387 3922 12395
spec 12382 11863 12396
subst 11999 12002 11822 12378 12397
refl 11884
law 12399
subst 11998 11884 11822 12398 12400
refl 11878
law 12402
subst 11997 11822 11884 12401 12403
subst 11883 11886 11869 11995 12404
+ 11875 1
= 11876 12406
refl 11874
law 12408
subst 12407 11820 11823 1764 12409
subst 11877 11878 11869 12405 12410
+ 11856 1
* 8141 12412
+ 11875 11973
= 12413 12414
* 11844 8
+ 11845 11979
= 12416 12417
all 12418
spec 74 6568 1764
spec 12419 11864 12420
spec 12415 1 12421
subst 11872 11874 11869 12411 12422
mp 11870 11871 12423
intro 12424
mp 11862 11866 12425
intro 12426
mp 11853 1764 12427
intro 12428
gen 12429
mp 11826 11842 12430
intro 12431
dne 12432
mp 11819 1764 12433
intro 12434
gen 12435
mp 11716 11810 12436
intro 12437
dne 12438
mp 11713 1764 12439
intro 12440
gen 12441
mp 291 1764 12442
intro 12443
dne 12444
intro 12445
intro 12446
intro 12447
intro 12448
gen 12449
gen 12450
gen 12451
gen 12452
mp 978 11703 12453
intro 12454
* 4290 69
= 12456 1
* 112 83
* 112 69
* 127 12459
= 12460 1
* 112 10152
* 146 148
= 1 12463
spec 12078 70 12079
refl 936
law 12466
subst 12464 936 12462 12465 12467
= 12460 3780
= 12459 1
* 17 148
= 1 12471
= 12471 1
= 12471 70
refl 10152
law 12475
subst 12474 70 5320 11265 12476
subst 12473 11646 11509 11667 12477
subst 12472 10152 11509 12478 12476
* 17 64
= 12048 1
* 1 69
= 12057 59
refl 12482
law 12484
subst 12483 69 1307 11414 12485
* 5320 5
spec 11257 5 11258
* 70 5
= 12069 5320
refl 12489
law 12491
subst 12490 70 5320 11265 12492
= 1 12069
spec 11240 5 11270
subst 12494 12489 12480 12495 12492
subst 12481 12489 12487 12493 12496
subst 12481 12487 12482 12488 12497
subst 12481 12482 11509 12486 12498
= 12459 882
refl 83
law 12501
subst 12500 59 64 11233 12502
subst 12470 12480 11509 12499 12503
subst 12470 11509 10152 12479 12504
refl 12458
law 12506
subst 12469 83 10152 12505 12507
subst 12461 12462 936 12468 12508
spec 10531 59 10532
subst 12457 12458 936 12509 12510
gen 12511
gen 12512
gen 12513
gen 12514
mp 941 12455 12515
intro 12516
spec 923 1 1764
mp 308 12518 1764
* 168 1
* 17 11139
s 12521
= 12520 12522
imp 12523 89
all 12524
imp 12525 89
s 59
* 6 12527
= 12528 927
spec 12524 12527 1764
s 64
* 193 12531
* 1 1
* 1 12533
s 12534
= 12532 12535
* 6 5
s 12537
* 5647 12538
= 12539 1
+ 12533 12534
+ 12533 12541
+ 12533 12542
+ 1 12543
+ 1 12544
+ 1 12545
+ 51 12546
+ 51 12547
* 193 193
* 193 12549
s 12550
* 6 6
* 6 12552
s 12553
= 1 12554
= 12554 1
+ 12547 51
+ 925 926
+ 925 12558
+ 925 12559
+ 5 12560
+ 5 12561
+ 5 12562
+ 51 12563
+ 12564 51
= 12565 1
+ 12546 51
+ 51 12567
+ 12563 51
+ 51 12569
= 12570 304
= 12569 1
+ 51 12545
+ 1 12573
spec 10653 12545 10655
+ 12545 51
+ 1 12576
+ 12562 51
+ 5 12578
= 12579 8
= 12578 1
+ 51 12544
+ 1 12582
spec 10653 12544 10655
+ 12544 51
+ 1 12585
+ 12561 51
+ 5 12587
= 12588 8
= 12587 1
+ 51 12543
+ 1 12591
spec 10653 12543 10655
+ 12543 51
+ 1 12594
+ 12560 51
+ 5 12596
= 12597 8
= 12596 1
+ 51 12542
+ 12533 12600
+ 925 304
+ 925 1
+ 51 12603
= 12602 12604
+ 11139 8
+ 11139 1
+ 5 12607
= 12606 12608
all 12609
spec 34 12533 1764
spec 12610 51 12611
spec 12605 12542 12612
+ 12542 51
+ 12533 12614
+ 12559 51
+ 925 12616
= 12617 12603
= 12616 1
+ 51 12541
+ 12533 12620
spec 12605 12541 12612
+ 12541 51
+ 12533 12623
+ 12558 51
+ 925 12625
= 12626 12603
= 12625 1
+ 51 12534
+ 12533 12629
spec 12605 12534 12612
+ 12534 51
+ 12533 12632
+ 926 51
+ 925 12634
= 12635 12603
+ 926 1
+ 1 926
= 12637 12638
spec 15 12534 1764
spec 12639 51 12640
refl 12633
law 12642
subst 12636 12632 12629 12641 12643
+ 12558 1
+ 925 12637
= 12645 12646
+ 11139 5
+ 12648 1
= 12649 12606
all 12650
spec 23 12533 1764
spec 12651 12534 12652
spec 12647 51 12653
subst 12628 12633 12630 12644 12654
subst 12628 12630 12620 12631 12655
refl 12624
law 12657
subst 12627 12623 12620 12656 12658
+ 12559 1
+ 925 12645
= 12660 12661
spec 12651 12541 12652
spec 12662 51 12663
subst 12619 12624 12621 12659 12664
subst 12619 12621 12600 12622 12665
refl 12615
law 12667
subst 12618 12614 12600 12666 12668
+ 12560 1
+ 925 12660
= 12670 12671
spec 12651 12542 12652
spec 12672 51 12673
subst 12599 12615 12601 12669 12674
subst 12599 12601 12591 12613 12675
refl 12595
law 12677
subst 12598 12594 12591 12676 12678
+ 12561 1
+ 5 12670
= 12680 12681
spec 22 12543 9171
spec 12682 51 12683
subst 12590 12595 12592 12679 12684
subst 12590 12592 12582 12593 12685
refl 12586
law 12687
subst 12589 12585 12582 12686 12688
+ 12562 1
+ 5 12680
= 12690 12691
spec 22 12544 9171
spec 12692 51 12693
subst 12581 12586 12583 12689 12694
subst 12581 12583 12573 12584 12695
refl 12577
law 12697
subst 12580 12576 12573 12696 12698
+ 12563 1
+ 5 12690
= 12700 12701
spec 22 12545 9171
spec 12702 51 12703
subst 12572 12577 12574 12699 12704
subst 12572 12574 12547 12575 12705
refl 12568
law 12707
subst 12571 12567 12547 12706 12708
+ 12564 1
+ 51 12700
= 12710 12711
spec 11188 12546 11189
spec 12712 51 12713
subst 12566 12568 12548 12709 12714
s 12547
= 1 12565
+ 12547 0
s 12718
+ 12564 0
s 12720
= 12721 193
add0 12547
law 12723
refl 12719
law 12725
subst 12722 12718 12547 12724 12726
addS 12547 0
law 12728
subst 12566 12719 12716 12727 12729
refl 12557
law 12731
subst 12717 12557 12716 12730 12732
= 12554 193
= 12553 1
+ 1 12533
+ 1 12736
+ 51 12737
* 304 12738
+ 5 925
+ 5 12740
+ 51 12741
* 9386 12742
= 12743 1
+ 1 12542
+ 12738 12745
+ 5 12559
+ 12742 12747
= 12748 1
+ 12737 12745
+ 51 12750
+ 12741 12747
+ 51 12752
= 12753 304
= 12752 1
+ 12736 12745
+ 1 12756
+ 12740 12747
+ 5 12758
= 12759 8
= 12758 1
+ 12533 12745
+ 1 12762
+ 925 12747
+ 5 12764
= 12765 8
+ 925 8
+ 5 12603
= 12767 12768
spec 12610 1 12611
spec 12769 12542 12770
refl 12763
law 12772
subst 12766 12762 12544 12771 12773
+ 12740 1
= 12775 12768
spec 22 12533 9171
spec 12776 12745 12777
subst 12761 12763 12545 12774 12778
refl 12757
law 12780
subst 12760 12756 12545 12779 12781
+ 12741 1
+ 5 12775
= 12783 12784
spec 22 12736 9171
spec 12785 12745 12786
subst 12755 12757 12546 12782 12787
refl 12751
law 12789
subst 12754 12750 12546 12788 12790
+ 12742 1
+ 51 12783
= 12792 12793
spec 11188 12737 11189
spec 12794 12745 12795
subst 12749 12751 12547 12791 12796
* 51 12738
* 1 12738
+ 12798 12799
* 51 12742
* 5 12742
+ 12801 12802
= 12803 1
+ 12738 12799
+ 12742 12802
= 12806 12792
= 12802 1
* 1 12737
+ 52 12809
* 5 12741
+ 9222 12811
= 12812 1
+ 1 12809
+ 5 12811
= 12815 8
= 12811 1
* 1 12736
+ 12533 12818
* 5 12740
+ 925 12820
= 12821 12603
* 5 8
+ 925 59
= 12823 12824
spec 73 1 9275
spec 12825 12533 12826
refl 12819
law 12828
subst 12822 12818 12541 12827 12829
spec 12825 12736 12826
subst 12817 12819 12542 12830 12831
refl 12814
law 12833
subst 12816 12809 12542 12832 12834
+ 1 12811
= 12812 12836
refl 12810
law 12838
subst 12837 52 1 9283 12839
subst 12813 12814 12745 12835 12840
spec 9290 12737 9291
subst 12808 12810 12745 12841 12842
refl 12805
law 12844
subst 12807 12799 12745 12843 12845
+ 1 12802
= 12803 12847
= 12801 1
* 51 12737
+ 11313 12850
* 51 12741
+ 11313 12852
= 12853 1
+ 51 12850
+ 51 12852
= 12856 304
= 12852 1
* 51 12736
+ 55 12859
* 51 12740
+ 218 12861
= 12862 1
+ 1 12859
+ 5 12861
= 12865 8
= 12861 1
* 51 12533
+ 55 12868
* 51 925
+ 218 12870
= 12871 1
+ 1 12868
+ 5 12870
= 12874 8
spec 56 12533 1764
refl 12873
law 12877
subst 12875 12868 12533 12876 12878
+ 1 12870
= 12871 12880
refl 12869
law 12882
subst 12881 55 1 9768 12883
subst 12872 12873 12736 12879 12884
spec 10621 1 10622
spec 10620 12533 12886
subst 12867 12869 12736 12885 12887
refl 12864
law 12889
subst 12866 12859 12736 12888 12890
+ 1 12861
= 12862 12892
refl 12860
law 12894
subst 12893 55 1 9768 12895
subst 12863 12864 12737 12891 12896
spec 10620 12736 12886
subst 12858 12860 12737 12897 12898
refl 12855
law 12900
subst 12857 12850 12737 12899 12901
+ 1 12852
= 12853 12903
refl 12851
law 12905
subst 12904 11313 51 11328 12906
subst 12854 12855 12738 12902 12907
spec 11335 12737 11336
subst 12849 12851 12738 12908 12909
refl 12800
law 12911
subst 12848 12798 12738 12910 12912
subst 12804 12805 12746 12846 12913
spec 9390 1 9391
spec 9389 12738 12915
subst 12744 12800 12746 12914 12916
subst 12744 12746 12547 12797 12917
* 304 12549
* 9386 12552
= 12920 9387
= 12552 1
* 304 304
* 9386 9386
= 12924 1
+ 304 12736
spec 11187 12736 11777
* 1 304
+ 11333 12928
* 51 9386
* 5 9386
+ 12930 12931
= 12932 1
+ 304 12928
+ 9386 12931
= 12935 11186
= 12931 1
+ 52 12533
+ 9222 925
+ 1 925
= 12939 12940
refl 12938
law 12942
subst 12941 52 1 9283 12943
spec 9290 1 9291
subst 12937 12938 12736 12944 12945
refl 12934
law 12947
subst 12936 12928 12736 12946 12948
+ 1 12931
= 12932 12950
= 12930 1
+ 11313 218
= 12953 1
+ 51 55
+ 51 218
= 12956 304
refl 12955
law 12958
subst 12957 55 1 9768 12959
+ 1 218
= 12953 12961
refl 11334
law 12963
subst 12962 11313 51 11328 12964
subst 12954 12955 304 12960 12965
spec 11335 1 11336
subst 12952 11334 304 12966 12967
refl 12929
law 12969
subst 12951 11333 304 12968 12970
subst 12933 12934 12926 12949 12971
spec 9389 304 12915
subst 12925 12929 12926 12972 12973
subst 12925 12926 12738 12927 12974
* 304 193
* 9386 6
= 12977 9387
refl 12976
law 12979
subst 12978 193 304 11799 12980
* 1 6
= 12552 12982
refl 12549
law 12984
subst 12983 193 304 11799 12985
subst 12922 12976 12923 12981 12986
subst 12922 12923 12738 12975 12987
refl 12919
law 12989
subst 12921 12549 12738 12988 12990
* 1 12552
= 12553 12992
refl 12550
law 12994
subst 12993 193 304 11799 12995
subst 12735 12919 12739 12991 12996
subst 12735 12739 12547 12918 12997
refl 12551
law 12999
subst 12734 12550 12547 12998 13000
subst 12556 12716 12557 12733 13001
subst 12556 12557 12548 12715 13002
subst 12555 12551 12548 13003 13000
+ 51 304
+ 51 12736
* 13005 13006
+ 51 9386
+ 51 12740
* 13008 13009
= 13010 1
+ 1 12745
+ 51 13012
+ 13006 13013
+ 5 12747
+ 51 13015
+ 13009 13016
= 13017 1
+ 12736 13013
+ 51 13019
+ 12740 13016
+ 51 13021
= 13022 304
= 13021 1
+ 12533 13013
+ 1 13025
+ 925 13016
+ 5 13027
= 13028 8
= 13027 1
+ 12533 13012
+ 51 13031
+ 925 13015
+ 51 13033
= 13034 304
= 13033 1
spec 12769 12745 12770
subst 13036 12763 12545 12774 13037
refl 13032
law 13039
subst 13035 13031 12545 13038 13040
spec 12605 13012 12612
subst 13030 13032 12573 13041 13042
refl 13026
law 13044
subst 13029 13025 12573 13043 13045
spec 12776 13013 12777
subst 13024 13026 12574 13046 13047
subst 13024 12574 12547 12575 13048
refl 13020
law 13050
subst 13023 13019 12547 13049 13051
+ 13009 1
+ 51 12775
= 13053 13054
spec 11188 12736 11189
spec 13055 13013 13056
subst 13018 13020 12548 13052 13057
* 51 13006
* 304 13006
+ 13059 13060
* 51 13009
* 9386 13009
+ 13062 13063
= 13064 1
+ 13006 13060
+ 13009 13063
= 13067 13053
= 13063 1
+ 1 12541
+ 13006 13070
+ 5 12558
+ 13009 13072
= 13073 1
+ 12736 13070
+ 51 13075
+ 12740 13072
+ 51 13077
= 13078 304
= 13077 1
+ 12533 13070
+ 1 13081
+ 925 13072
+ 5 13083
= 13084 8
spec 12769 12541 12770
refl 13082
law 13087
subst 13085 13081 12745 13086 13088
spec 12776 13070 12777
subst 13080 13082 13012 13089 13090
refl 13076
law 13092
subst 13079 13075 13012 13091 13093
spec 13055 13070 13056
subst 13074 13076 13013 13094 13095
* 1 13006
+ 13059 13097
* 5 13009
+ 13062 13099
= 13100 1
+ 13006 13097
+ 13009 13099
= 13103 13053
= 13099 1
+ 52 12818
+ 9222 12820
= 13107 1
+ 1 12818
+ 5 12820
= 13110 8
refl 13109
law 13112
subst 13111 12818 12541 12827 13113
+ 1 12820
= 13107 13115
refl 13106
law 13117
subst 13116 52 1 9283 13118
subst 13108 13109 13070 13114 13119
spec 9290 12736 9291
subst 13105 13106 13070 13120 13121
refl 13102
law 13123
subst 13104 13097 13070 13122 13124
+ 1 13099
= 13100 13126
= 13062 1
+ 11313 12859
+ 11313 12861
= 13130 1
+ 51 12859
+ 51 12861
= 13133 304
refl 13132
law 13135
subst 13134 12859 12736 12888 13136
= 13130 12892
refl 13129
law 13139
subst 13138 11313 51 11328 13140
subst 13131 13132 13006 13137 13141
spec 11335 12736 11336
subst 13128 13129 13006 13142 13143
refl 13098
law 13145
subst 13127 13059 13006 13144 13146
subst 13101 13102 13071 13125 13147
spec 9389 13006 12915
subst 13069 13098 13071 13148 13149
subst 13069 13071 13013 13096 13150
refl 13066
law 13152
subst 13068 13060 13013 13151 13153
+ 1 13063
= 13064 13155
refl 13061
law 13157
subst 13156 13059 13006 13144 13158
subst 13065 13066 13014 13154 13159
* 13008 1
+ 55 9387
= 13161 13162
spec 9390 304 9391
spec 13163 13006 13164
subst 13011 13061 13014 13160 13165
subst 13011 13014 12548 13058 13166
* 193 1
s 13168
* 13005 13169
* 13008 12538
= 13171 13161
= 12538 1
+ 12736 51
+ 12740 51
= 13175 1
+ 51 12533
+ 1 13177
spec 10653 12533 10655
+ 12533 51
+ 1 13180
+ 925 51
+ 5 13182
= 13183 8
= 12603 12940
spec 15 12533 1764
spec 13185 51 13186
refl 13181
law 13188
subst 13184 13180 13177 13187 13189
spec 12776 51 12777
subst 13176 13181 13178 13190 13191
subst 13176 13178 13006 13179 13192
s 12736
= 1 13175
+ 12736 0
s 13196
+ 12740 0
s 13198
= 13199 193
add0 12736
law 13201
refl 13197
law 13203
subst 13200 13196 12736 13202 13204
addS 12736 0
law 13206
subst 13176 13197 13194 13205 13207
refl 13174
law 13209
subst 13195 13174 13194 13208 13210
= 12538 193
= 12537 1
* 304 1
* 9386 5
= 13215 1
+ 55 12533
+ 218 925
= 13218 12940
refl 13217
law 13220
subst 13219 55 1 9768 13221
spec 9389 1 12915
subst 13216 13217 12736 13222 13223
= 12537 64
refl 13168
law 13226
subst 13225 193 304 11799 13227
subst 13213 13214 12736 13224 13228
refl 13169
law 13230
subst 13212 13168 12736 13229 13231
subst 13173 13194 13174 13211 13232
subst 13173 13174 13006 13193 13233
refl 13170
law 13235
subst 13172 13169 13006 13234 13236
* 1 12538
= 12539 13238
s 193
= 5647 1
+ 304 51
+ 9386 51
= 13243 1
+ 51 11780
+ 51 11752
= 13246 304
refl 13245
law 13248
subst 13247 11780 304 11782 13249
spec 11187 51 11777
subst 13244 13245 13005 13250 13251
s 304
= 1 13243
+ 304 0
s 13255
+ 9386 0
s 13257
= 13258 193
add0 304
law 13260
refl 13256
law 13262
subst 13259 13255 304 13261 13263
addS 304 0
law 13265
subst 13244 13256 13253 13264 13266
refl 13242
law 13268
subst 13254 13242 13253 13267 13269
= 5647 193
refl 13240
law 13272
subst 13271 193 304 11799 13273
subst 13241 13253 13242 13270 13274
subst 13241 13242 13005 13252 13275
* 13240 13169
refl 13277
law 13278
subst 13239 13240 13005 13276 13279
subst 12540 13170 13007 13237 13280
subst 12540 13007 12548 13167 13281
subst 12540 12548 12551 13004 13282
subst 12536 193 5 5505 13283
mp 12529 12530 13284
intro 13285
mp 12526 1764 13286
intro 13287
gen 13288
mp 196 12519 13289
intro 13290
dne 13291
intro 13292
gen 13293
mp 933 12517 13294
intro 13295
mp 308 3748 1764
mp 1971 13297 3758
intro 13298
mp 192 5476 13299
intro 13300
gen 13301
mp 924 13296 13302
intro 13303
imp 1263 908
imp 308 13305
all 13306
imp 13307 912
imp 13308 89
imp 13309 89
imp 308 13310
imp 13311 89
imp 13312 89
all 13313
imp 13314 89
imp 920 13315
all 13316
imp 1306 908
imp 308 13318
all 13319
imp 13320 200
imp 13321 89
imp 13322 89
imp 308 13323
imp 13324 89
imp 13325 89
all 13326
imp 13327 89
ind 920
= 59 168
imp 13330 89
all 13331
imp 13332 89
imp 1306 13333
imp 308 13334
all 13335
imp 102 89
imp 13336 13337
imp 13338 89
imp 13339 89
imp 483 13340
imp 13341 89
spec 13326 193 1764
mp 483 1764 11718
spec 3490 1 3491
spec 3489 0 13345
mp 308 13346 1764
mp 1306 13347 1764
mp 1302 5623 13348
intro 13349
dne 13350
intro 13351
intro 13352
gen 13353
mp 13336 1764 13354
mp 102 13355 8512
intro 13356
mp 13339 13344 13357
intro 13358
mp 13342 13343 13359
intro 13360
mp 13328 13329 13361
imp 5791 908
imp 308 13363
all 13364
imp 13365 5532
imp 13366 89
imp 13367 89
imp 308 13368
imp 13369 89
imp 13370 89
all 13371
imp 13372 89
* 5 168
= 304 13374
imp 13375 89
all 13376
imp 13377 89
* 17 329
= 59 13379
imp 13380 89
all 13381
imp 13382 89
imp 1263 13383
imp 308 13384
all 13385
= 113 13374
imp 13387 89
all 13388
imp 13389 89
imp 13390 89
imp 13386 13391
imp 13392 89
imp 13393 89
imp 13378 13394
imp 13395 89
spec 13371 12982 1764
spec 816 1 1764
spec 815 6 13398
mp 308 13399 1764
mp 1259 13400 5825
mp 13378 1764 13401
= 1 168
imp 13403 89
= 70 112
imp 13405 89
all 13406
imp 13407 89
= 70 148
imp 13409 89
all 13410
imp 13411 89
imp 13408 13412
spec 893 1 1764
spec 892 5 13414
spec 13413 168 13415
imp 562 993
imp 308 13417
spec 13418 1 1764
mp 308 13419 1764
spec 895 17 11021
spec 209 168 11019
mp 1263 13422 1764
mp 13404 13423 1764
mp 628 13421 13424
mp 451 13420 13425
mp 908 13416 13426
mp 13383 1764 13427
intro 13428
= 64 13374
spec 13381 5 1764
= 5320 13379
subst 2996 1 168 1764 3058
* 1 329
= 616 13434
spec 66 168 1764
spec 13435 5 13436
subst 13432 168 1 13433 13437
mp 13430 13431 13438
intro 13439
mp 13383 1764 13440
intro 13441
mp 13404 13429 13442
intro 13443
dne 13444
intro 13445
intro 13446
gen 13447
mp 13386 1764 13448
= 8 13374
imp 13450 89
all 13451
imp 13452 89
spec 5422 1 5423
spec 8687 12982 13454
mp 121 13455 1764
spec 903 1 1764
spec 902 6 13457
mp 1259 13458 5825
mp 13453 13456 13459
mp 13390 13449 13460
intro 13461
mp 13393 13402 13462
intro 13463
mp 13396 13397 13464
intro 13465
intro 13466
mp 121 1764 1764
intro 13468
intro 13469
mp 913 1764 13470
intro 13471
dne 13472
mp 121 13467 13473
intro 13474
mp 911 1764 1764
intro 13476
intro 13477
mp 913 1764 13478
intro 13479
dne 13480
mp 911 13475 13481
intro 13482
mp 914 1764 1764
intro 13484
intro 13485
mp 916 1764 13486
intro 13487
dne 13488
mp 914 13483 13489
intro 13490
mp 916 1764 7821
intro 13492
dne 13493
mp 308 13491 13494
intro 13495
mp 917 13496 1764
mp 13373 1764 13497
intro 13498
gen 13499
mp 919 1764 13500
intro 13501
dne 13502
intro 13503
gen 13504
mp 13317 13362 13505
gen 13506
mp 922 13304 13507
intro 13508
+ 9225 1
= 13510 69
imp 13511 89
all 13512
imp 13513 89
= 25 9225
imp 13515 89
all 13516
imp 13517 89
= 113 10040
imp 13519 89
all 13520
imp 13521 89
+ 10040 1
= 13523 5
imp 13524 89
all 13525
imp 13526 89
imp 13527 121
imp 13522 13528
spec 8688 9222 8689
spec 13529 59 13530
= 5 9222
imp 1769 121
spec 110 5 1764
spec 13533 9222 13534
= 1 9225
refl 9222
law 13537
subst 13536 9222 5 4383 13538
mp 13532 13535 13539
mp 13518 13531 13540
= 13523 148
imp 13542 89
all 13543
imp 13544 89
imp 308 13545
imp 10837 13546
= 147 3855
imp 13548 89
all 13549
imp 13550 89
imp 108 13551
imp 8738 13552
all 13553
= 1501 112
imp 13555 89
all 13556
imp 13557 89
* 252 17
+ 13559 1
= 13560 148
imp 13561 89
all 13562
imp 13563 89
imp 108 13564
imp 13558 13565
all 13566
all 13567
spec 157 5 1764
spec 13568 5 13569
spec 13554 51 13570
spec 13547 1 13571
mp 7856 13572 7858
mp 308 13573 1764
mp 13514 13541 13574
intro 13575
gen 13576
gen 13577
mp 904 13509 13578
intro 13579
+ 4697 1
= 13581 11752
imp 13582 89
all 13583
imp 13584 89
= 4749 18
imp 13586 89
all 13587
imp 13588 89
imp 13589 8685
all 13590
spec 166 5 1764
spec 13591 1 13592
spec 164 51 13593
= 169 11752
imp 13595 89
all 13596
imp 13597 89
= 13581 168
imp 13599 89
all 13600
imp 13601 89
+ 1767 1
= 13603 329
imp 13604 89
all 13605
imp 13606 89
= 13603 5
imp 13608 89
all 13609
imp 13610 89
imp 2831 13611
imp 13607 13612
+ 1773 1
= 13614 17
imp 13615 89
all 13616
imp 13617 89
= 13614 5
imp 13619 89
all 13620
imp 13621 89
imp 108 13622
imp 13618 13623
all 13624
spec 125 11752 1764
spec 13625 6 13626
spec 13613 11780 13627
= 11752 6
imp 11755 13611
spec 110 11752 1764
spec 13630 6 13631
refl 6
law 13633
subst 13403 6 9386 11770 13634
subst 11755 9386 6 13635 11753
mp 13629 13632 13636
mp 13602 13628 13637
= 7 11752
imp 13639 89
all 13640
imp 13641 89
= 330 168
imp 13643 89
all 13644
imp 13645 89
imp 186 2831
imp 13646 13647
spec 7911 193 7912
spec 13648 11780 13649
mp 173 13650 1764
= 193 11780
imp 1770 186
spec 110 193 1764
spec 13653 11780 13654
subst 11783 11780 304 11782 11797
subst 1770 304 11780 13656 11799
mp 13652 13655 13657
mp 13642 13651 13658
mp 13598 13638 13659
mp 13585 13594 13660
intro 13661
gen 13662
gen 13663
mp 897 13580 13664
intro 13665
= 3780 934
imp 13667 89
all 13668
imp 13669 89
* 112 64
= 13671 69
spec 13668 64 1764
* 127 1307
= 13674 1
* 882 5
* 3855 17
= 13677 5320
refl 13676
law 13679
subst 13678 882 17 1764 13680
= 1 13677
spec 4614 5 4621
subst 13682 13676 13671 13683 13680
subst 13675 13676 69 13681 13684
mp 13672 13673 13685
intro 13686
mp 13670 1764 13687
intro 13688
gen 13689
mp 885 1764 13690
intro 13691
dne 13692
intro 13693
gen 13694
gen 13695
gen 13696
mp 894 13666 13697
intro 13698
= 7 355
imp 13700 89
all 13701
imp 13702 89
imp 859 2061
imp 204 13704
imp 797 13705
imp 387 13706
imp 495 13707
imp 1652 2097
imp 451 13709
imp 1394 13710
imp 499 13711
imp 1500 13712
all 13713
= 563 310
imp 13715 89
all 13716
imp 13717 89
imp 13718 89
imp 562 13719
imp 13720 89
imp 13721 89
imp 2169 13722
imp 13723 89
imp 13724 89
all 13725
imp 13726 89
imp 499 13727
imp 2138 13728
imp 13729 89
imp 506 13730
imp 13731 89
imp 13732 89
imp 2133 13733
imp 13734 89
imp 5484 13735
imp 451 13736
imp 2112 13737
imp 499 13738
imp 2138 13739
all 13740
all 13741
spec 592 17 1764
spec 13742 1 13743
spec 13714 5 13744
spec 13708 1 13745
mp 383 13746 1764
imp 797 308
imp 1394 308
all 13749
spec 835 17 1764
spec 3487 17 3492
mp 2006 13752 3494
mp 383 13753 1764
mp 499 13751 13754
spec 13750 5 13755
spec 13748 1 13756
mp 831 13757 1764
mp 308 13747 13758
mp 831 13759 1764
mp 92 13760 10754
+ 219 1
= 13762 355
imp 13763 89
all 13764
imp 13765 89
= 7 219
imp 13767 89
all 13768
imp 13769 89
= 169 6468
imp 13771 89
all 13772
imp 13773 89
+ 6468 1
= 13775 5
imp 13776 89
all 13777
imp 13778 89
imp 13779 186
imp 13774 13780
s 55
spec 10793 13782 10794
spec 13781 5320 13783
= 193 13782
spec 13653 13782 13654
= 1 219
= 219 1
= 219 193
refl 13782
law 13790
subst 13789 55 1 9768 13791
subst 13788 193 11780 11798 13792
subst 13788 11780 304 11782 13793
subst 13787 13782 304 13794 13791
subst 1770 304 13782 13795 11799
mp 13785 13786 13796
mp 13770 13784 13797
= 5397 355
imp 13799 89
all 13800
imp 13801 89
= 13762 148
imp 13803 89
all 13804
imp 13805 89
= 13775 146
imp 13807 89
all 13808
imp 13809 89
imp 5413 13779
imp 13810 13811
+ 6430 1
= 13813 17
imp 13814 89
all 13815
imp 13816 89
= 13813 5
imp 13818 89
all 13819
imp 13820 89
imp 108 13821
imp 13817 13822
all 13823
spec 125 13782 1764
spec 13824 70 13825
spec 13812 5320 13826
= 13775 3855
imp 13828 89
all 13829
imp 13830 89
imp 108 13831
imp 387 13832
imp 495 13833
= 13775 4615
imp 13835 89
all 13836
imp 13837 89
imp 108 13838
imp 387 13839
imp 1500 13840
all 13841
= 13775 148
imp 13843 89
all 13844
imp 13845 89
imp 108 13846
imp 387 13847
imp 383 13848
all 13849
all 13850
spec 852 51 1764
spec 13851 17 13852
spec 13842 1 13853
spec 13834 1 13854
mp 383 13855 1764
mp 308 13856 13758
mp 92 13857 10754
mp 13806 13827 13858
spec 5443 5320 5444
mp 11231 13860 11265
mp 13802 13859 13861
mp 13766 13798 13862
mp 13703 13761 13863
intro 13864
intro 13865
gen 13866
gen 13867
gen 13868
mp 881 13699 13869
intro 13870
+ 11854 1
= 13872 148
imp 13873 89
all 13874
imp 13875 89
= 842 11854
imp 13877 89
all 13878
imp 13879 89
= 1405 7520
imp 13881 89
all 13882
imp 13883 89
+ 7520 1
= 13885 5
imp 13886 89
all 13887
imp 13888 89
= 1405 5
imp 13890 89
all 13891
imp 13892 89
imp 13889 13893
imp 13884 13894
= 4515 17
imp 13896 89
all 13897
imp 13898 89
= 4515 5
imp 13900 89
all 13901
imp 13902 89
imp 108 13903
imp 13899 13904
all 13905
spec 125 11133 1764
spec 13906 3922 13907
spec 13895 70 13908
+ 146 51
+ 13910 1
= 13911 11854
imp 13912 89
all 13913
imp 13914 89
= 842 13910
imp 13916 89
all 13917
imp 13918 89
+ 1403 51
= 1405 13920
imp 13921 89
all 13922
imp 13923 89
+ 13920 1
= 13925 5
imp 13926 89
all 13927
imp 13928 89
imp 13929 13893
imp 13924 13930
+ 148 51
spec 13906 13932 13907
spec 13931 3922 13933
= 11133 13932
= 841 1
imp 13936 13893
spec 110 11133 1764
spec 13937 13932 13938
= 1 13910
= 13910 1
spec 12045 51 12046
= 13910 11780
refl 13932
law 13944
subst 13943 148 355 10551 13945
subst 13941 11360 11153 13942 13946
subst 13940 13932 11153 13947 13945
s 355
+ 6302 51
= 1 13950
= 13950 1
+ 6302 0
s 13953
= 13954 193
add0 355
law 13956
refl 11366
law 13958
subst 13955 11365 355 13957 13959
addS 355 0
law 13961
subst 13952 11366 13949 13960 13962
refl 11360
law 13964
subst 13951 11360 13949 13963 13965
= 841 193
refl 11133
law 13968
subst 13967 148 355 10551 13969
subst 13936 13949 11360 13966 13970
subst 13936 11360 11153 13942 13971
subst 13936 11153 13932 13948 13972
mp 13935 13939 13973
mp 13919 13934 13974
+ 146 17
+ 13976 1
= 13977 11854
imp 13978 89
all 13979
imp 13980 89
= 13911 13976
imp 13982 89
all 13983
imp 13984 89
+ 1403 112
= 13925 13986
imp 13987 89
all 13988
imp 13989 89
+ 13986 1
= 13991 5
imp 13992 89
all 13993
imp 13994 89
imp 13995 13929
imp 13990 13996
+ 4513 51
+ 13998 1
= 13999 17
imp 14000 89
all 14001
imp 14002 89
= 13999 5
imp 14004 89
all 14005
imp 14006 89
imp 108 14007
imp 14003 14008
all 14009
+ 148 5
spec 125 13932 1764
spec 14010 14011 14012
spec 13997 3922 14013
= 147 146
imp 14015 89
all 14016
imp 14017 89
+ 1403 1
= 14019 1403
imp 14020 89
all 14021
imp 14022 89
+ 1403 5
= 13925 14024
imp 14025 89
all 14026
imp 14027 89
imp 308 14028
imp 14023 14029
+ 4513 1
= 14031 4513
imp 14032 89
all 14033
imp 14034 89
+ 4513 17
+ 14036 1
+ 4513 5
= 14037 14038
imp 14039 89
all 14040
imp 14041 89
imp 108 14042
imp 14035 14043
all 14044
* 309 252
+ 14046 1
= 14047 112
imp 14048 89
all 14049
imp 14050 89
+ 14046 17
+ 14052 1
= 14053 135
imp 14054 89
all 14055
imp 14056 89
imp 108 14057
imp 14051 14058
all 14059
all 14060
spec 144 148 1764
spec 14061 148 14062
spec 14045 51 14063
spec 14030 5 14064
spec 92 148 1764
mp 14018 14065 14066
mp 387 14067 1764
mp 13985 14014 14068
= 14011 3922
= 13976 1
imp 14071 13995
spec 110 14011 1764
spec 14072 3922 14073
= 1 11854
subst 14075 3922 12177 12327 12325
+ 355 5
spec 12045 5 12046
= 13976 42
refl 14011
law 14080
subst 14079 148 355 10551 14081
subst 14071 14077 12177 14078 14082
subst 14071 12177 3922 14076 14083
mp 14070 14074 14084
mp 13981 14069 14085
mp 13915 13975 14086
mp 13880 13909 14087
= 13885 3855
imp 14089 89
all 14090
imp 14091 89
imp 121 14092
imp 3288 14093
* 748 17
+ 14095 1
= 14096 4615
imp 14097 89
all 14098
imp 14099 89
imp 108 14100
imp 3339 14101
all 14102
* 1835 17
+ 14104 1
= 14105 148
imp 14106 89
all 14107
imp 14108 89
imp 108 14109
imp 3388 14110
all 14111
all 14112
spec 157 329 1764
spec 14113 17 14114
spec 14103 5 14115
spec 14094 1 14116
mp 840 14117 1764
mp 108 14118 1764
mp 13876 14088 14119
intro 14120
intro 14121
intro 14122
gen 14123
gen 14124
gen 14125
gen 14126
mp 853 13871 14127
intro 14128
imp 783 308
all 14130
imp 833 14131
all 14132
imp 720 308
all 14134
ind 833
imp 354 721
spec 723 5 1764
spec 14137 1 14138
mp 720 14139 1764
subst 2996 1 51 14140 3058
spec 92 51 1764
subst 308 51 1 14141 14142
intro 14143
gen 14144
mp 14135 14136 14145
= 5 4604
imp 14147 89
imp 2048 14148
imp 14149 89
imp 14150 89
all 14151
imp 14152 89
imp 4996 14153
imp 4432 89
imp 4226 14155
all 14156
spec 808 17 1764
spec 14157 5 14158
spec 14154 1 14159
mp 783 14160 1764
mp 799 1764 1764
intro 14162
intro 14163
mp 801 1764 14164
intro 14165
dne 14166
subst 1670 5 798 14167 4588
spec 815 112 13398
imp 2048 308
spec 14170 1 1764
mp 797 1764 1764
intro 14172
intro 14173
mp 801 1764 14174
intro 14175
dne 14176
mp 797 14171 14177
mp 308 14169 14178
mp 945 14179 1764
subst 308 798 5 14168 14180
mp 387 1764 14181
intro 14182
gen 14183
mp 804 14161 14184
intro 14185
dne 14186
intro 14187
gen 14188
intro 14189
gen 14190
mp 14133 14146 14191
intro 14192
gen 14193
mp 836 14129 14194
intro 14195
+ 11313 1
= 14197 69
imp 14198 89
all 14199
imp 14200 89
= 304 11313
imp 14202 89
all 14203
imp 14204 89
= 14197 5
imp 14206 89
all 14207
imp 14208 89
imp 14209 308
imp 14205 14210
spec 3490 11313 3491
spec 14211 59 14212
= 51 11313
= 51 1
imp 14215 308
spec 110 51 1764
spec 14216 11313 14217
= 1 11313
refl 11313
law 14220
subst 14219 11313 51 11328 14221
mp 14214 14218 14222
mp 14205 14213 14223
= 14197 148
imp 14225 89
all 14226
imp 14227 89
imp 308 14228
imp 499 14229
= 8753 3855
imp 14231 89
all 14232
imp 14233 89
imp 108 14234
imp 945 14235
all 14236
spec 8768 5 8769
spec 14237 51 14238
spec 14230 1 14239
mp 387 14240 1764
mp 308 14241 1764
mp 14201 14224 14242
intro 14243
intro 14244
gen 14245
gen 14246
mp 817 14196 14247
intro 14248
imp 5050 89
= 112 3231
imp 14251 89
imp 2336 14252
imp 14253 89
imp 14254 89
all 14255
imp 14256 89
s 12388
= 7 14258
imp 14259 89
all 14260
imp 14261 89
* 1 14258
+ 14263 5
= 112 14264
imp 14265 89
all 14266
imp 14267 89
imp 14268 89
imp 14262 14269
imp 14270 89
imp 14271 89
all 14272
imp 6399 89
all 14274
imp 14275 89
all 14276
spec 746 5 1764
spec 14277 1 14278
spec 744 112 14279
= 127 4468
imp 14281 89
imp 5176 14282
imp 14283 89
imp 14284 89
all 14285
imp 14286 89
spec 14285 1 1764
= 127 225
imp 14289 89
all 14290
imp 14291 89
imp 14292 89
imp 223 14293
imp 14294 89
= 395 244
imp 14296 89
all 14297
imp 14298 89
imp 14299 89
imp 242 14300
imp 14301 89
= 395 519
imp 14303 89
all 14304
imp 14305 89
imp 14306 89
imp 518 14307
imp 14308 89
imp 14302 14309
imp 1445 14310
all 14311
all 14312
= 169 1450
imp 14314 89
all 14315
imp 14316 89
+ 1455 17
= 127 14318
imp 14319 89
all 14320
imp 14321 89
imp 14322 89
imp 14317 14323
imp 14324 89
imp 14325 89
imp 14313 14326
imp 14327 89
imp 14328 89
imp 14295 14329
imp 14330 89
imp 14331 89
all 14332
imp 14333 89
spec 2334 17 1764
= 217 6468
imp 14336 89
all 14337
imp 14338 89
+ 6473 51
= 112 14340
imp 14341 89
all 14342
imp 14343 89
imp 14344 89
imp 14339 14345
imp 14346 89
* 256 127
s 14348
= 403 14349
imp 14350 89
all 14351
imp 14352 89
* 1 14349
+ 14354 401
= 252 14355
imp 14356 89
all 14357
imp 14358 89
imp 14359 89
imp 14353 14360
imp 14361 89
imp 1208 14362
imp 510 14363
all 14364
all 14365
imp 14366 14272
imp 14367 89
imp 14368 89
imp 14347 14369
imp 14370 89
spec 14332 5 1764
mp 14347 1764 1764
= 330 1895
imp 14374 89
all 14375
imp 14376 89
* 1264 252
s 14378
= 514 14379
imp 14380 89
all 14381
imp 14382 89
* 1 14379
+ 14384 512
= 395 14385
imp 14386 89
all 14387
imp 14388 89
imp 14389 89
imp 14383 14390
imp 14391 89
imp 7216 14392
imp 14377 14393
* 256 395
s 14395
= 1512 14396
imp 14397 89
all 14398
imp 14399 89
* 1 14396
+ 14401 1510
= 309 14402
imp 14403 89
all 14404
imp 14405 89
imp 14406 89
imp 14400 14407
imp 14408 89
imp 1084 14409
imp 3293 14410
all 14411
spec 14412 5 1764
spec 14394 1 14413
= 2222 1835
imp 14415 89
all 14416
imp 14417 89
imp 7452 2831
imp 7700 14419
spec 7911 395 7912
spec 14420 748 14421
mp 510 14422 1764
spec 102 395 1764
mp 14418 14423 14424
mp 4436 14414 14425
mp 1208 14426 1764
intro 14427
intro 14428
gen 14429
gen 14430
mp 14366 1764 14431
mp 14271 14432 1764
intro 14433
mp 14368 14373 14434
intro 14435
mp 14371 14372 14436
intro 14437
mp 14334 14335 14438
intro 14439
mp 2336 1764 14440
* 4440 17
s 14442
= 693 14443
imp 14444 89
all 14445
imp 14446 89
* 1 14443
+ 14448 691
= 112 14449
imp 14450 89
all 14451
imp 14452 89
imp 14453 89
imp 14447 14454
imp 14455 89
= 563 14443
imp 14457 89
all 14458
imp 14459 89
+ 14448 127
= 112 14461
imp 14462 89
all 14463
imp 14464 89
imp 14465 89
imp 14460 14466
imp 14467 89
* 3257 112
s 14469
= 1557 14470
imp 14471 89
all 14472
imp 14473 89
* 1 14470
+ 14475 252
= 127 14476
imp 14477 89
all 14478
imp 14479 89
imp 14480 89
imp 14474 14481
imp 14482 89
= 7 14470
imp 14484 89
all 14485
imp 14486 89
+ 14475 5
= 127 14488
imp 14489 89
all 14490
imp 14491 89
imp 14492 89
imp 14487 14493
imp 14494 89
imp 14495 5187
imp 14483 14496
* 3300 127
s 14498
= 169 14499
imp 14500 89
all 14501
imp 14502 89
* 1 14499
+ 14504 17
= 252 14505
imp 14506 89
all 14507
imp 14508 89
imp 14509 89
imp 14503 14510
imp 14511 89
= 7 14499
imp 14513 89
all 14514
imp 14515 89
+ 14504 5
= 252 14517
imp 14518 89
all 14519
imp 14520 89
imp 14521 89
imp 14516 14522
imp 14523 89
imp 14524 104
imp 14512 14525
all 14526
imp 7216 104
imp 7204 14528
all 14529
all 14530
= 309 664
imp 14532 89
all 14533
imp 14534 89
imp 14535 89
imp 662 14536
imp 14537 89
= 309 676
imp 14539 89
all 14540
imp 14541 89
imp 14542 89
imp 675 14543
imp 14544 89
imp 14545 104
imp 14538 14546
all 14547
all 14548
all 14549
spec 689 17 1764
spec 14550 5 14551
spec 14531 420 14552
spec 14527 112 14553
spec 14497 3231 14554
mp 14468 14555 1764
= 1557 531
imp 14557 89
all 14558
imp 14559 89
= 1834 748
imp 14561 89
all 14562
imp 14563 89
* 748 112
s 14565
= 7 14566
imp 14567 89
all 14568
imp 14569 89
* 1 14566
+ 14571 5
= 127 14572
imp 14573 89
all 14574
imp 14575 89
imp 14576 89
imp 14570 14577
imp 14578 89
= 312 14470
imp 14580 89
all 14581
imp 14582 89
+ 14475 310
= 127 14584
imp 14585 89
all 14586
imp 14587 89
imp 14588 89
imp 14583 14589
imp 14590 89
imp 14579 14591
imp 14564 14592
imp 4436 14363
all 14594
spec 14595 127 1764
spec 14593 1 14596
spec 92 420 1764
mp 14560 14597 14598
mp 14271 14599 1764
mp 14456 14556 14600
mp 14251 14441 14601
intro 14602
mp 14254 14288 14603
intro 14604
mp 14287 1764 14605
intro 14606
gen 14607
mp 14273 14280 14608
intro 14609
dne 14610
intro 14611
mp 771 1764 1764
intro 14613
intro 14614
mp 773 1764 14615
intro 14616
dne 14617
mp 771 14612 14618
intro 14619
mp 755 1764 1764
intro 14621
intro 14622
mp 773 1764 14623
intro 14624
dne 14625
mp 755 14620 14626
intro 14627
mp 774 1764 1764
intro 14629
intro 14630
mp 776 1764 14631
intro 14632
dne 14633
mp 774 14628 14634
intro 14635
mp 776 1764 7106
intro 14637
dne 14638
mp 232 14636 14639
intro 14640
mp 777 14641 1764
mp 14257 1764 14642
intro 14643
gen 14644
mp 779 1764 14645
intro 14646
dne 14647
mp 14250 1764 14648
intro 14649
gen 14650
mp 782 1764 14651
intro 14652
dne 14653
intro 14654
gen 14655
gen 14656
gen 14657
mp 809 14249 14658
intro 14659
imp 651 89
all 14661
+ 1032 5
= 14663 17
imp 14664 89
all 14665
imp 14666 89
imp 14667 89
imp 675 14668
imp 14669 89
imp 14670 89
all 14671
imp 14672 89
* 193 5
spec 735 14674 1764
spec 14673 17 14675
imp 683 89
all 14677
imp 14678 89
spec 14677 1 1764
= 14663 252
imp 14681 89
all 14682
imp 14683 89
imp 14684 89
imp 675 14685
imp 14686 89
imp 14687 683
* 958 1
+ 14689 5
= 14690 395
imp 14691 89
all 14692
imp 14693 89
imp 14694 89
imp 6267 14695
imp 14696 89
imp 14697 6276
all 14698
= 644 309
imp 14700 89
all 14701
imp 14702 89
imp 14703 89
imp 242 14704
imp 14705 89
= 309 244
imp 14707 89
all 14708
imp 14709 89
imp 14710 89
imp 242 14711
imp 14712 89
imp 14706 14713
all 14714
all 14715
spec 740 112 1764
spec 14716 17 14717
spec 14699 5 14718
spec 14688 1 14719
mp 651 14720 1764
mp 251 14680 14721
intro 14722
mp 14679 1764 14723
intro 14724
gen 14725
mp 14662 14676 14726
intro 14727
dne 14728
gen 14729
gen 14730
gen 14731
mp 747 14660 14732
intro 14733
mp 242 1764 1764
intro 14735
intro 14736
mp 650 1764 14737
intro 14738
dne 14739
mp 242 1764 14740
mp 648 1764 1764
intro 14742
intro 14743
mp 650 1764 14744
intro 14745
dne 14746
spec 666 1 1764
= 252 1
+ 8622 17
= 14750 42
= 1032 663
spec 66 238 1764
spec 14752 1 14753
refl 644
law 14755
subst 14751 643 243 14754 14756
= 1 14750
subst 14758 644 127 1764 14756
subst 14749 644 244 14757 14759
mp 245 14748 14760
intro 14761
mp 668 1764 14762
intro 14763
gen 14764
mp 647 14747 14765
intro 14766
dne 14767
mp 248 14741 14768
intro 14769
intro 14770
gen 14771
gen 14772
gen 14773
gen 14774
mp 741 14734 14775
intro 14776
= 629 168
imp 14778 89
all 14779
imp 14780 89
imp 14781 89
imp 628 14782
imp 14783 89
imp 14784 89
all 14785
imp 14786 89
imp 734 14787
all 14788
= 7 168
imp 14790 89
all 14791
imp 14792 89
+ 12520 5
= 14794 0
imp 14795 89
all 14796
imp 14797 89
imp 14798 89
imp 14793 14799
imp 14800 89
imp 14801 89
all 14802
imp 14803 89
ind 734
+ 58 0
= 14806 0
imp 14807 89
all 14808
imp 14809 89
imp 14810 89
imp 483 14811
imp 14812 89
spec 14802 0 1764
* 193 0
+ 14815 0
= 14816 0
spec 14808 0 1764
* 6 0
+ 14819 0
= 14820 1
mul0 193
law 14822
add0 14815
law 14824
subst 14821 14815 0 14823 14825
mp 14817 14818 14826
intro 14827
mp 14810 13344 14828
intro 14829
mp 14813 14814 14830
intro 14831
mp 14804 14805 14832
+ 600 5
= 14834 329
imp 14835 89
all 14836
imp 14837 89
imp 14838 89
imp 10815 14839
imp 14840 89
imp 14841 89
all 14842
imp 14843 89
mp 728 1764 1764
intro 14845
intro 14846
mp 730 1764 14847
intro 14848
dne 14849
+ 11927 5
= 14851 420
imp 14852 89
all 14853
imp 14854 89
imp 14855 89
imp 10902 14856
imp 14857 89
imp 14858 89
all 14859
imp 14860 89
= 6 329
imp 14862 89
= 6507 420
imp 14864 89
all 14865
imp 14866 89
+ 600 168
= 14868 329
imp 14869 89
all 14870
imp 14871 89
imp 14872 89
imp 14867 14873
imp 14874 89
spec 14859 6 1764
imp 11751 89
= 1265 5
imp 14878 89
all 14879
imp 14880 89
imp 14877 14881
imp 2831 14882
spec 210 6 1764
spec 14883 329 14884
mp 7864 14885 1764
mp 14863 14886 1764
mp 14867 1764 14887
+ 616 6
= 14889 168
spec 14870 1 1764
+ 421 168
= 14892 1
s 629
+ 421 17
s 14895
= 14896 193
refl 14894
law 14898
subst 14897 629 17 1764 14899
addS 616 5
law 14901
subst 14893 14894 168 14900 14902
mp 14890 14891 14903
intro 14904
mp 14872 14888 14905
intro 14906
mp 14875 14876 14907
intro 14908
mp 14861 1764 14909
intro 14910
+ 600 0
= 14912 329
imp 14913 89
all 14914
imp 14915 89
imp 14916 89
imp 8742 14917
imp 14918 89
spec 14859 0 1764
spec 483 112 1764
mp 8742 1764 14921
* 329 193
+ 14923 0
= 14924 168
spec 14914 193 1764
* 420 6
+ 14927 0
= 14928 1
+ 616 329
+ 421 420
= 14931 1
+ 64 1
+ 64 168
= 14933 14934
= 1 420
subst 13403 6 329 1764 13634
refl 329
law 14938
subst 14936 329 6 14937 14939
+ 58 6
refl 14941
law 14942
subst 14935 6 329 14940 14943
subst 14932 14889 168 14903 14944
mulS 329 1
law 14946
add0 14923
law 14948
subst 14929 14923 14930 14947 14949
subst 14929 14930 168 14945 14950
mp 14925 14926 14951
intro 14952
mp 14916 14922 14953
intro 14954
mp 14919 14920 14955
intro 14956
mp 14861 1764 14957
intro 14958
mp 14863 14911 14959
intro 14960
dne 14961
mp 14861 1764 14962
intro 14963
gen 14964
mp 727 14850 14965
intro 14966
dne 14967
intro 14968
mp 628 1764 1764
intro 14970
intro 14971
mp 730 1764 14972
intro 14973
dne 14974
mp 628 14969 14975
mp 14844 1764 14976
intro 14977
gen 14978
mp 733 1764 14979
intro 14980
dne 14981
intro 14982
gen 14983
mp 14789 14833 14984
gen 14985
mp 736 14777 14986
intro 14987
= 5 51
= 17 51
= 563 6468
imp 14991 89
all 14992
imp 14993 89
+ 6473 127
= 112 14995
imp 14996 89
all 14997
imp 14998 89
imp 14999 89
imp 14994 15000
imp 15001 89
= 112 1
imp 6481 15003
imp 15002 15004
= 169 6430
imp 15006 89
all 15007
imp 15008 89
+ 6435 17
= 127 15010
imp 15011 89
all 15012
imp 15013 89
imp 15014 89
imp 15009 15015
imp 15016 89
= 7 6430
imp 15018 89
all 15019
imp 15020 89
+ 6435 5
= 127 15022
imp 15023 89
all 15024
imp 15025 89
imp 15026 89
imp 15021 15027
imp 15028 89
imp 15029 104
imp 15017 15030
all 15031
= 395 664
imp 15033 89
all 15034
imp 15035 89
imp 15036 89
imp 662 15037
imp 15038 89
= 395 676
imp 15040 89
all 15041
imp 15042 89
imp 15043 89
imp 675 15044
imp 15045 89
imp 15046 104
imp 15039 15047
all 15048
all 15049
all 15050
spec 689 5 1764
spec 15051 1 15052
spec 687 0 15053
spec 15032 17 15054
spec 15005 51 15055
mp 342 15056 1764
mp 232 15057 1764
intro 15058
mp 342 1764 1764
intro 15060
intro 15061
mp 710 1764 15062
intro 15063
dne 15064
mp 342 15059 15065
intro 15066
mp 709 1764 1764
intro 15068
intro 15069
mp 710 1764 15070
intro 15071
dne 15072
mp 709 15067 15073
intro 15074
mp 711 1764 1764
intro 15076
intro 15077
mp 713 1764 15078
intro 15079
dne 15080
mp 711 15075 15081
intro 15082
mp 713 1764 7106
intro 15084
dne 15085
mp 232 15083 15086
intro 15087
mp 714 15088 1764
mp 14990 1764 15089
intro 15090
gen 15091
mp 716 1764 15092
intro 15093
dne 15094
mp 14989 1764 15095
intro 15096
gen 15097
mp 719 1764 15098
intro 15099
dne 15100
intro 15101
gen 15102
gen 15103
mp 724 14988 15104
intro 15105
+ 1032 17
= 15107 252
imp 15108 89
all 15109
imp 15110 89
imp 15111 89
imp 662 15112
imp 15113 89
+ 8795 112
= 15115 395
imp 15116 89
all 15117
imp 15118 89
imp 15119 89
imp 8603 15120
imp 15121 89
= 7 7968
imp 15123 89
all 15124
imp 15125 89
+ 8795 5
= 15127 395
imp 15128 89
all 15129
imp 15130 89
imp 15131 89
imp 15126 15132
imp 15133 89
imp 15134 1769
imp 15122 15135
+ 8807 17
= 15137 309
imp 15138 89
all 15139
imp 15140 89
imp 15141 89
imp 8003 15142
imp 15143 89
= 7 7999
imp 15145 89
all 15146
imp 15147 89
+ 8807 5
= 15149 309
imp 15150 89
all 15151
imp 15152 89
imp 15153 89
imp 15148 15154
imp 15155 89
imp 15156 104
imp 15144 15157
all 15158
= 617 400
imp 15160 89
all 15161
imp 15162 89
imp 15163 89
imp 615 15164
imp 15165 89
= 629 400
imp 15167 89
all 15168
imp 15169 89
imp 15170 89
imp 628 15171
imp 15172 89
imp 15173 104
imp 15166 15174
all 15175
all 15176
spec 641 127 1764
spec 15177 237 15178
spec 15159 5 15179
spec 15136 1 15180
+ 7973 5
= 395 15182
imp 15183 89
all 15184
imp 15185 89
imp 15186 89
imp 15126 15187
imp 15188 89
imp 15189 15134
+ 8829 5
= 15191 309
imp 15192 89
all 15193
imp 15194 89
imp 15195 89
imp 1075 15196
imp 15197 89
imp 1084 15198
all 15199
= 400 244
imp 15201 89
all 15202
imp 15203 89
imp 15204 89
imp 242 15205
imp 15206 89
= 644 400
imp 15208 89
all 15209
imp 15210 89
imp 15211 89
imp 242 15212
imp 15213 89
imp 15207 15214
all 15215
all 15216
spec 655 127 1764
spec 15217 112 15218
spec 15200 17 15219
spec 15190 5 15220
mp 671 15221 1764
mp 15114 15181 15222
spec 15190 1 15220
mp 683 15224 1764
mp 14687 15223 15225
intro 15226
intro 15227
gen 15228
gen 15229
gen 15230
gen 15231
gen 15232
mp 690 15106 15233
intro 15234
mp 250 1764 14737
intro 15236
dne 15237
mp 242 1764 15238
spec 15109 1 1764
= 14750 1
subst 15241 244 127 8544 14757
mp 645 15240 15242
intro 15243
mp 15111 1764 15244
intro 15245
gen 15246
mp 247 8535 15247
intro 15248
dne 15249
mp 648 15239 15250
intro 15251
intro 15252
gen 15253
gen 15254
gen 15255
gen 15256
mp 656 15235 15257
intro 15258
imp 602 89
all 15260
= 598 14895
= 1775 4698
= 127 112
imp 15263 15264
= 4677 13
= 252 5
imp 15266 15267
all 15268
spec 46 112 1764
spec 15269 17 15270
spec 15265 421 15271
+ 12388 127
= 15273 1
= 395 1
+ 11927 112
+ 12388 112
= 15276 15277
= 330 531
imp 15279 89
all 15280
imp 15281 89
= 563 748
imp 15283 89
all 15284
imp 15285 89
+ 532 112
= 15287 395
+ 11927 127
= 15289 395
imp 15290 204
imp 15288 15291
imp 15286 15292
= 1557 1835
imp 15294 89
all 15295
imp 15296 89
+ 1449 127
= 15298 309
* 748 1
+ 15300 252
= 15301 309
imp 15302 204
imp 15299 15303
imp 15297 15304
all 15305
= 1834 1895
imp 15307 89
all 15308
imp 15309 89
+ 1836 252
= 15311 400
* 1835 1
+ 15313 17
= 15314 400
imp 15315 204
imp 15312 15316
imp 15310 15317
all 15318
all 15319
= 563 3289
imp 15321 89
all 15322
imp 15323 89
+ 1896 112
= 15325 511
* 1895 1
+ 15327 17
= 15328 511
imp 15329 204
imp 15326 15330
imp 15324 15331
all 15332
all 15333
all 15334
= 598 1509
= 601 1509
imp 15337 204
imp 15336 15338
imp 597 15339
all 15340
all 15341
all 15342
all 15343
spec 610 252 1764
spec 15344 127 15345
spec 15335 17 15346
spec 15320 112 15347
spec 15306 1 15348
spec 15293 5 15349
mp 15282 15350 1764
mp 602 15351 1764
mp 599 15352 1764
mp 108 2403 15353
= 1557 748
imp 15355 89
all 15356
imp 15357 89
= 15273 395
= 15276 395
imp 15360 451
imp 15359 15361
imp 15358 15362
= 1834 1835
imp 15364 89
all 15365
imp 15366 89
+ 1449 252
= 15368 309
+ 15300 127
= 15370 309
imp 15371 204
imp 15369 15372
imp 15367 15373
all 15374
= 2572 1895
imp 15376 89
all 15377
imp 15378 89
+ 1836 395
= 15380 400
imp 15381 15316
imp 15379 15382
all 15383
all 15384
spec 15335 112 15346
spec 15385 17 15386
spec 15375 5 15387
spec 15363 1 15388
mp 597 15389 1764
mp 599 15390 1764
mp 602 15391 1764
mp 204 15354 15392
subst 1670 5 1 15393 4588
subst 2996 1 5 15394 3058
refl 14895
law 15396
subst 15278 5 1 15395 15397
= 1 15287
refl 601
law 15400
subst 15399 601 252 1764 15401
subst 15275 601 14895 15398 15402
subst 15274 252 14895 15403 1764
mp 15262 15272 15404
mp 5186 1764 15405
intro 15406
gen 15407
mp 15261 1764 15408
intro 15409
dne 15410
mp 37 1764 15411
intro 15412
gen 15413
mp 620 1764 15414
intro 15415
dne 15416
intro 15417
mp 633 1764 1764
intro 15419
intro 15420
mp 635 1764 15421
intro 15422
dne 15423
mp 633 15418 15424
intro 15425
mp 635 1764 14972
intro 15427
dne 15428
mp 628 15426 15429
intro 15430
mp 636 15431 1764
intro 15432
mp 621 1764 1764
intro 15434
intro 15435
mp 623 1764 15436
intro 15437
dne 15438
mp 621 15433 15439
intro 15440
mp 615 1764 1764
intro 15442
intro 15443
mp 623 1764 15444
intro 15445
dne 15446
mp 615 15441 15447
intro 15448
mp 624 15449 1764
intro 15450
intro 15451
gen 15452
gen 15453
gen 15454
gen 15455
mp 642 15259 15456
intro 15457
s 15273
+ 15459 1
= 15460 15273
imp 15461 89
all 15462
imp 15463 89
spec 181 598 1764
+ 15287 1
= 15466 15273
imp 15467 89
all 15468
imp 15469 89
= 15460 15287
imp 15471 89
all 15472
imp 15473 89
+ 14565 252
s 15475
+ 15476 1
+ 14095 127
= 15477 15478
imp 15479 89
all 15480
imp 15481 89
+ 15478 1
= 15483 5
imp 15484 89
all 15485
imp 15486 89
= 15477 5
imp 15488 89
all 15489
imp 15490 89
imp 15487 15491
imp 15482 15492
* 1835 127
+ 15494 395
s 15495
+ 15496 1
= 15497 17
imp 15498 89
all 15499
imp 15500 89
= 15497 5
imp 15502 89
all 15503
imp 15504 89
imp 108 15505
imp 15501 15506
all 15507
s 598
spec 125 15509 1764
spec 15508 601 15510
spec 15493 598 15511
+ 12388 531
+ 15513 1
= 15514 15287
imp 15515 89
all 15516
imp 15517 89
= 15460 15513
imp 15519 89
all 15520
imp 15521 89
+ 14565 748
= 15477 15523
imp 15524 89
all 15525
imp 15526 89
+ 15523 1
= 15528 5
imp 15529 89
all 15530
imp 15531 89
imp 15532 15491
imp 15527 15533
spec 15508 14931 15510
spec 15534 601 15535
+ 12388 420
+ 15537 1
= 15538 15513
imp 15539 89
all 15540
imp 15541 89
= 15460 15537
imp 15543 89
all 15544
imp 15545 89
+ 14565 531
= 15477 15547
imp 15548 89
all 15549
imp 15550 89
+ 15547 1
= 15552 5
imp 15553 89
all 15554
imp 15555 89
imp 15556 15491
imp 15551 15557
+ 421 329
spec 15508 15559 15510
spec 15558 14931 15560
= 15509 15559
= 15459 1
imp 15563 15491
spec 110 15509 1764
spec 15564 15559 15565
= 1 15537
addS 421 112
law 15568
refl 15559
law 15570
subst 15567 15559 15509 15569 15571
mp 15562 15566 15572
mp 15546 15561 15573
+ 12388 1
= 15575 12388
imp 15576 89
all 15577
imp 15578 89
+ 14565 1
= 15580 14565
imp 15581 89
all 15582
imp 15583 89
+ 14565 5
= 15552 15585
imp 15586 89
all 15587
imp 15588 89
imp 2466 15589
imp 15584 15590
+ 15494 1
= 15592 15494
imp 15593 89
all 15594
imp 15595 89
+ 15494 17
+ 15597 1
+ 15494 5
= 15598 15599
imp 15600 89
all 15601
imp 15602 89
imp 108 15603
imp 15596 15604
all 15605
+ 6967 1
= 15607 112
imp 15608 89
all 15609
imp 15610 89
+ 6967 17
+ 15612 1
= 15613 135
imp 15614 89
all 15615
imp 15616 89
imp 108 15617
imp 15611 15618
all 15619
all 15620
spec 144 421 1764
spec 15621 421 15622
spec 15606 329 15623
spec 15591 420 15624
spec 92 421 1764
mp 15579 15625 15626
mp 597 15627 1764
mp 15542 15574 15628
mp 15522 15536 15629
+ 532 1
= 15631 15287
imp 15632 89
all 15633
imp 15634 89
= 15514 532
imp 15636 89
all 15637
imp 15638 89
= 15528 14095
imp 15640 89
all 15641
imp 15642 89
= 14096 5
imp 15644 89
all 15645
imp 15646 89
imp 15647 15532
imp 15643 15648
+ 15494 1835
+ 15650 1
= 15651 17
imp 15652 89
all 15653
imp 15654 89
= 15651 5
imp 15656 89
all 15657
imp 15658 89
imp 108 15659
imp 15655 15660
all 15661
spec 125 14931 1764
spec 15662 600 15663
spec 15649 601 15664
* 531 168
+ 15666 1
= 15667 532
imp 15668 89
all 15669
imp 15670 89
= 15514 15666
imp 15672 89
all 15673
imp 15674 89
* 748 329
= 15528 15676
imp 15677 89
all 15678
imp 15679 89
+ 15676 1
= 15681 5
imp 15682 89
all 15683
imp 15684 89
imp 15685 15532
imp 15680 15686
spec 15662 14927 15663
spec 15687 600 15688
= 14931 14927
= 15513 1
imp 15691 15532
spec 110 14931 1764
spec 15692 14927 15693
= 1 15666
mulS 420 5
law 15696
refl 14927
law 15698
subst 15695 14927 14931 15697 15699
mp 15690 15694 15700
mp 15675 15689 15701
= 15681 1449
imp 15703 89
all 15704
imp 15705 89
imp 2831 15706
imp 14564 15707
= 2572 1835
imp 15709 89
all 15710
imp 15711 89
= 14105 1836
imp 15713 89
all 15714
imp 15715 89
imp 108 15716
imp 15712 15717
all 15718
= 2655 112
imp 15720 89
all 15721
imp 15722 89
* 1895 17
+ 15724 1
= 15725 148
imp 15726 89
all 15727
imp 15728 89
imp 108 15729
imp 15723 15730
all 15731
all 15732
spec 157 420 1764
spec 15733 420 15734
spec 15719 6 15735
spec 15708 1 15736
mp 14560 15737 14598
mp 186 15738 1764
mp 15671 15702 15739
mp 15639 15665 15740
= 601 601
spec 15633 17 1764
mp 15742 15743 15401
intro 15744
mp 15635 15741 15745
mp 15518 15630 15746
mp 15474 15512 15747
= 601 598
= 15287 1
imp 15750 15487
spec 110 601 1764
spec 15751 598 15752
= 1 15273
refl 598
law 15755
subst 15754 598 252 1764 15756
subst 15750 252 598 15757 1764
mp 15749 15753 15758
mp 15470 15748 15759
mp 15464 15465 15760
intro 15761
imp 204 89
spec 486 1 1764
spec 485 5 15764
mp 15763 15765 1764
mp 186 15762 15766
intro 15767
dne 15768
intro 15769
intro 15770
intro 15771
gen 15772
gen 15773
gen 15774
gen 15775
gen 15776
gen 15777
mp 611 15458 15778
intro 15779
imp 2983 1253
imp 1500 15781
spec 5601 112 5602
spec 15782 51 15783
mp 495 15784 1764
mp 503 15785 1764
mp 1681 5596 15786
intro 15787
dne 15788
intro 15789
mp 504 1764 15790
= 113 0
imp 15792 89
all 15793
imp 15794 89
imp 1117 308
imp 945 15796
spec 3490 17 3491
spec 15797 0 15798
mp 499 15799 1764
imp 15003 1117
spec 110 17 1764
spec 15801 0 15802
mp 505 15803 1764
mp 15795 15800 15804
mp 1302 5623 15805
intro 15806
dne 15807
intro 15808
mp 506 1764 15809
spec 574 1 1764
mp 456 7929 1764
intro 15812
mp 459 6182 15813
intro 15814
mp 462 15811 15815
intro 15816
intro 15817
intro 15818
mp 578 15810 15819
intro 15820
mp 581 15791 15821
intro 15822
intro 15823
intro 15824
intro 15825
intro 15826
intro 15827
gen 15828
gen 15829
gen 15830
gen 15831
mp 593 15780 15832
intro 15833
mp 186 1764 15766
intro 15835
dne 15836
intro 15837
gen 15838
gen 15839
mp 491 15834 15840
intro 15841
imp 2996 89
spec 209 5 11019
imp 912 451
spec 206 5 1764
spec 15845 1 15846
mp 200 15847 1764
mp 204 15844 15848
spec 13533 1 13534
subst 2996 1 5 1764 3058
mp 104 15850 15851
mp 108 1764 15852
intro 15853
mp 15843 15849 15854
intro 15855
gen 15856
gen 15857
mp 487 15842 15858
intro 15859
imp 97 483
spec 175 0 1764
spec 15861 1 15862
mp 97 15863 5434
gen 15864
mp 484 15860 15865
intro 15866
mp 470 1764 1764
intro 15868
intro 15869
mp 472 1764 15870
intro 15871
dne 15872
mp 467 1764 1764
intro 15874
intro 15875
mp 469 15873 15876
intro 15877
dne 15878
mp 383 15879 1764
mp 387 15880 1764
intro 15881
intro 15882
intro 15883
gen 15884
gen 15885
gen 15886
mp 479 15867 15887
intro 15888
imp 709 276
imp 15890 89
imp 15891 89
imp 232 15892
imp 15893 89
imp 15894 89
all 15895
imp 15896 89
imp 15897 89
all 15898
imp 15899 89
= 7 6467
imp 15901 89
all 15902
imp 15903 89
imp 15904 89
imp 308 15905
imp 15906 89
imp 15907 89
imp 15900 15908
imp 15909 89
spec 366 51 1764
spec 287 5 1764
mp 15900 1764 15912
= 1 6467
refl 218
law 15915
subst 15914 218 5 10610 15916
subst 186 5 218 15917 1764
mp 15904 7819 15918
intro 15919
mp 15907 15913 15920
intro 15921
mp 15910 15911 15922
intro 15923
intro 15924
intro 15925
mp 370 5595 15926
intro 15927
mp 373 5594 15928
intro 15929
intro 15930
gen 15931
gen 15932
mp 379 15889 15933
intro 15934
= 51 225
imp 15936 89
all 15937
imp 15938 89
imp 15939 89
imp 223 15940
imp 15941 89
= 51 244
imp 15943 89
all 15944
imp 15945 89
imp 15946 89
imp 242 15947
imp 15948 89
s 452
+ 15950 1
= 15951 258
imp 15952 89
all 15953
imp 15954 89
+ 263 452
= 51 15956
imp 15957 89
all 15958
imp 15959 89
imp 15960 89
imp 15955 15961
imp 15962 89
imp 15949 15963
imp 236 15964
all 15965
all 15966
imp 15942 89
imp 15967 15968
imp 15969 89
imp 15970 89
imp 15942 15971
imp 15972 89
imp 15973 89
all 15974
imp 15975 89
spec 285 51 1764
s 11313
= 217 15978
imp 15979 89
all 15980
imp 15981 89
* 1 15978
+ 15983 51
= 51 15984
imp 15985 89
all 15986
imp 15987 89
imp 15988 89
imp 15982 15989
imp 15990 89
* 168 51
s 15992
= 7 15993
imp 15994 89
all 15995
imp 15996 89
* 1 15993
+ 15998 5
= 51 15999
imp 16000 89
all 16001
imp 16002 89
imp 16003 89
imp 15997 16004
imp 16005 89
+ 13949 1
* 256 51
s 16008
= 16007 16009
imp 16010 89
all 16011
imp 16012 89
* 1 16009
+ 16014 355
= 51 16015
imp 16016 89
all 16017
imp 16018 89
imp 16019 89
imp 16013 16020
imp 16021 89
imp 16006 16022
imp 236 16023
all 16024
all 16025
imp 15991 89
imp 16026 16027
imp 16028 89
imp 16029 89
imp 15991 16030
imp 16031 89
spec 15974 51 1764
+ 216 0
= 16034 15978
spec 15980 0 1764
= 16034 1
+ 51 51
= 1 15978
= 15978 1
= 1 16038
= 16038 1
+ 51 0
s 16043
= 16044 193
add0 51
law 16046
refl 16044
law 16048
subst 16045 16043 51 16047 16049
addS 51 0
law 16051
subst 16042 16044 216 16050 16052
refl 16038
law 16054
subst 16041 16038 216 16053 16055
= 15978 193
refl 15978
law 16058
subst 16057 11313 51 11328 16059
subst 16040 216 16038 16056 16060
subst 16039 15978 16038 16061 16059
+ 16038 0
add0 16038
law 16064
= 16034 11785
refl 16034
law 16067
subst 16066 216 16038 16056 16068
subst 16037 16063 16038 16065 16069
subst 16037 16038 15978 16062 16070
mp 16035 16036 16071
intro 16072
mp 15982 1764 16073
* 0 15978
+ 16075 51
= 51 16076
spec 15986 0 1764
= 1 16076
= 16076 1
+ 0 51
spec 3 51 1764
= 16076 11780
= 16075 1
* 0 16038
spec 49 16038 1764
= 16075 48
refl 16075
law 16088
subst 16087 15978 16038 16061 16089
subst 16084 16085 0 16086 16090
refl 16076
law 16092
subst 16083 16075 0 16091 16093
subst 16080 16081 51 16082 16094
subst 16079 16076 51 16095 16093
mp 16077 16078 16096
intro 16097
mp 15988 16074 16098
intro 16099
mp 15991 1764 16100
mp 16026 1764 7924
mp 15991 16102 16100
intro 16103
mp 16029 16101 16104
intro 16105
mp 16032 16033 16106
intro 16107
mp 15976 15977 16108
intro 16109
gen 16110
mp 288 15935 16111
intro 16112
spec 7911 1 7912
spec 10792 5 16114
spec 6790 1 6791
mp 108 16116 1764
mp 187 16117 1764
mp 186 16115 16118
mp 204 16119 1764
mp 7901 7902 16120
intro 16121
dne 16122
intro 16123
intro 16124
gen 16125
gen 16126
mp 215 16113 16127
intro 16128
spec 838 1 1764
+ 420 5
= 16131 1
= 1 133
refl 135
law 16134
subst 16133 135 17 1764 16135
subst 2014 17 135 16136 2016
= 16131 128
+ 51 4698
+ 112 193
+ 127 6
= 1 16141
= 16141 1
+ 127 9386
= 16144 1
+ 51 4748
= 16146 304
spec 1776 1 1777
refl 4728
law 16149
subst 16147 113 4698 16148 16150
+ 127 304
+ 51 128
= 16152 16153
spec 9624 51 9625
spec 16154 1 16155
subst 16145 4728 16139 16151 16156
= 16141 128
refl 16140
law 16159
subst 16158 193 304 11799 16160
subst 16143 4727 16139 16157 16161
subst 16142 16140 16139 16162 16160
+ 1772 1
+ 4725 5
= 16165 1
+ 4725 1
= 16167 16153
spec 11188 112 11189
spec 16168 1 16169
subst 16166 4728 16139 16151 16170
= 16131 13
refl 330
law 16173
subst 16172 329 1772 1797 16174
subst 16132 16164 16139 16171 16175
subst 16132 16139 16140 16163 16176
subst 16138 193 5 5505 16177
subst 16132 135 17 16137 16178
mp 1579 16130 16179
intro 16180
mp 840 1764 16181
intro 16182
gen 16183
mp 196 5477 16184
intro 16185
dne 16186
mp 1582 1764 16187
intro 16188
= 112 113
subst 16190 0 1 3758 4421
subst 15003 25 5 1764 16191
mp 37 1764 16192
intro 16193
dne 16194
mp 1582 1764 16195
intro 16196
mp 192 16189 16197
intro 16198
dne 16199
mp 1582 1764 16200
intro 16201
gen 16202
mp 107 1764 16203
intro 16204
dne 16205
intro 16206
intro 16207
gen 16208
gen 16209
mp 211 16129 16210
intro 16211
= 8 168
imp 16213 89
all 16214
imp 16215 89
imp 488 16216
all 16217
imp 206 16218
all 16219
imp 97 89
imp 16221 1306
all 16222
ind 206
mp 97 1764 5434
intro 16225
dne 16226
intro 16227
gen 16228
mp 16223 16224 16229
= 25 329
imp 16231 89
all 16232
imp 16233 89
spec 175 1 1764
spec 174 17 16235
imp 5532 562
spec 16237 1 1764
= 563 6
imp 16239 89
all 16240
imp 16241 89
imp 1117 16242
spec 175 17 1764
spec 16243 1 16244
mp 121 16245 1764
subst 1586 193 5 5505 16246
mp 1582 1764 16247
intro 16248
mp 912 16238 16249
mp 451 16236 16250
subst 5791 193 5 5505 16251
mp 16234 1764 16252
intro 16253
gen 16254
mp 196 5477 16255
intro 16256
dne 16257
mp 16216 1764 16258
intro 16259
spec 97 6 1764
subst 1263 0 1 3758 16261
mp 16216 1764 16262
intro 16263
mp 192 16260 16264
intro 16265
dne 16266
intro 16267
gen 16268
intro 16269
gen 16270
mp 16220 16230 16271
mp 207 16212 16272
intro 16273
= 193 0
imp 16275 89
imp 1799 89
all 16277
imp 16278 89
imp 16276 16279
imp 198 16280
all 16281
imp 297 89
= 0 193
imp 16284 89
all 16285
imp 16286 89
imp 16283 16287
ind 198
mp 297 1764 2973
intro 16290
dne 16291
intro 16292
mp 16288 16289 16293
= 193 193
spec 16277 1 1764
mp 16295 16296 1954
intro 16297
intro 16298
intro 16299
gen 16300
mp 16282 16294 16301
mp 199 16274 16302
intro 16303
mp 186 16115 1764
spec 110 1 1764
spec 109 5 16306
subst 1670 5 1 1764 4588
mp 2996 16307 16308
mp 204 16305 16309
mp 7901 7902 16310
intro 16311
intro 16312
gen 16313
gen 16314
mp 190 16304 16315
intro 16316
nz 1
law 16318
+ 5 193
= 16320 11756
+ 1 6
= 16322 11785
imp 16323 1254
+ 1 168
= 16325 13
= 168 5
imp 16326 16327
all 16328
spec 46 193 1764
spec 16329 0 16330
spec 16324 5 16331
+ 17 6
= 16333 1
= 1 4415
refl 11756
law 16336
subst 16335 11756 5 11760 16337
subst 11736 5 11756 16338 1764
+ 17 9386
= 16340 1
+ 17 304
= 16342 11745
spec 9468 51 9469
spec 16343 1 16344
subst 16341 10652 11733 11743 16345
= 16333 25
refl 16320
law 16348
subst 16347 193 304 11799 16349
subst 16334 10651 11733 16346 16350
subst 16334 11733 7 11775 16351
subst 16334 7 11756 16339 16352
mp 16321 16332 16353
mp 16275 16319 16354
mp 89 1764 16355
intro 16356
gen 16357
mp 179 1764 16358
intro 16359
dne 16360
intro 16361
gen 16362
mp 182 16317 16363
intro 16364
spec 13644 1 1764
+ 329 5
= 16367 193
= 1 135
refl 25
law 16370
subst 16369 25 5 1764 16371
subst 1670 5 25 16372 4588
= 16367 1
+ 51 42
s 25
s 135
= 1 16377
= 16377 1
+ 42 51
+ 5 112
+ 16381 51
= 16382 1
+ 1 4670
spec 10653 17 10655
+ 1 4697
+ 5 1767
= 16387 8
refl 16386
law 16389
subst 16388 4697 4670 4701 16390
+ 16381 1
= 16392 9466
spec 22 17 9171
spec 16393 51 16394
subst 16383 16386 16384 16391 16395
subst 16383 16384 16375 16385 16396
s 42
= 1 16382
+ 42 0
s 16400
+ 16381 0
s 16402
= 16403 193
add0 42
law 16405
refl 16401
law 16407
subst 16404 16400 42 16406 16408
addS 42 0
law 16410
subst 16383 16401 16398 16409 16411
refl 16380
law 16413
subst 16399 16380 16398 16412 16414
= 16377 193
spec 4699 1 4700
refl 16376
law 16418
subst 16416 25 42 16417 16419
subst 16379 16398 16380 16415 16420
subst 16379 16380 16375 16397 16421
subst 16378 16376 16375 16422 16419
+ 1772 5
= 16424 1
+ 51 135
= 16426 304
refl 11745
law 16428
subst 16427 25 42 16417 16429
= 16164 4728
spec 11188 17 11189
spec 16431 1 16432
subst 16425 11745 16375 16430 16433
= 16367 13
refl 169
law 16436
subst 16435 168 4670 4715 16437
subst 16374 11744 16375 16434 16438
subst 16374 16375 16376 16423 16439
subst 16368 25 5 16373 16440
mp 170 16366 16441
intro 16442
mp 13646 1764 16443
intro 16444
gen 16445
mp 107 1764 16446
intro 16447
dne 16448
intro 16449
gen 16450
gen 16451
mp 176 16365 16452
intro 16453
spec 130 1 1764
+ 113 5
= 16456 18
= 4749 113
= 4748 112
imp 16458 16459
= 7368 8
= 7367 5
imp 16461 16462
all 16463
spec 40 113 1764
spec 16464 17 16465
spec 16460 5 16466
+ 4748 17
= 16468 1
+ 1 16381
+ 133 5
= 1 16471
= 16471 1
+ 4665 5
= 16474 1
+ 5 4698
spec 32 112 9484
+ 17 4748
= 16478 25
refl 9466
law 16480
subst 16479 113 4698 16148 16481
+ 4665 1
+ 17 128
= 16483 16484
spec 9129 112 9130
spec 16485 1 16486
subst 16475 9466 16476 16482 16487
subst 16475 16476 16470 16477 16488
= 16471 13
spec 1776 5 1777
refl 159
law 16492
subst 16490 135 16381 16491 16493
subst 16473 16392 16470 16489 16494
subst 16472 159 16470 16495 16493
+ 4698 5
+ 5 127
+ 16498 17
= 16499 1
+ 1 135
+ 5 133
= 16502 8
refl 16501
law 16504
subst 16503 135 16381 16491 16505
+ 16498 1
= 16507 4731
spec 22 112 9171
spec 16508 5 16509
subst 16500 16501 16470 16506 16510
= 16468 42
refl 16456
law 16513
subst 16512 113 4698 16148 16514
subst 16469 16497 16470 16511 16515
subst 16469 16470 159 16496 16516
subst 16469 159 18 1764 16517
mp 16457 16467 16518
mp 114 16455 16519
intro 16520
mp 132 1764 16521
intro 16522
gen 16523
mp 162 1764 16524
intro 16525
dne 16526
intro 16527
gen 16528
gen 16529
gen 16530
mp 167 16454 16531
intro 16532
= 14019 146
imp 16534 89
all 16535
imp 16536 89
= 14031 1403
imp 16538 89
all 16539
imp 16540 89
+ 355 3780
+ 1403 16542
= 16543 146
spec 16539 16542 1764
+ 6302 64
+ 4513 16546
= 16547 798
= 1 9017
refl 1037
law 16550
subst 16549 1037 127 1764 16551
subst 1923 127 1037 16552 8543
* 9017 5
+ 6302 16554
+ 4513 16555
* 9017 1
= 16556 16557
= 1 4748
refl 113
law 16560
subst 16559 113 17 1764 16561
subst 2014 17 113 16562 2016
= 16556 1
+ 355 1219
+ 3231 16565
+ 64 16566
* 1037 113
* 9017 4748
= 1 16569
= 16569 1
+ 5 252
* 16572 4698
+ 17 395
* 16574 16498
= 16575 1
+ 64 355
+ 3231 1219
+ 16577 16578
+ 1307 6302
+ 691 6210
+ 16580 16581
= 16582 1
+ 355 16578
+ 64 16584
+ 6302 16581
+ 1307 16586
= 16587 9877
+ 6302 3207
+ 691 11173
= 16589 16590
spec 12207 3231 12208
spec 16591 1219 16592
refl 16585
law 16594
subst 16588 16584 16566 16593 16595
+ 16580 1
+ 1307 11173
= 16597 16598
spec 9987 355 9988
spec 16599 16578 16600
subst 16583 16585 16567 16596 16601
* 5 4698
* 252 4698
+ 16603 16604
* 17 16498
* 395 16498
+ 16606 16607
= 16608 1
+ 16577 16604
+ 16580 16607
= 16611 16597
= 16607 1
+ 3785 1403
+ 9689 4513
= 16615 1
+ 3231 1403
+ 691 4513
= 16618 3207
spec 9696 112 9697
refl 16617
law 16621
subst 16619 1403 1219 16620 16622
+ 1 4513
= 16615 16624
refl 16614
law 16626
subst 16625 3785 3231 9698 16627
subst 16616 16617 16578 16623 16628
* 395 8
+ 9689 9695
= 16630 16631
* 309 8
* 309 5
+ 16634 12351
= 16633 16635
all 16636
spec 74 252 1764
spec 16637 1 16638
spec 16632 112 16639
subst 16613 16614 16578 16629 16640
refl 16610
law 16642
subst 16612 16604 16578 16641 16643
+ 1 16607
= 16608 16645
= 16606 1
+ 59 355
+ 69 6302
= 16649 12044
refl 16648
law 16651
subst 16650 59 64 11233 16652
spec 9239 1 9240
spec 72 112 16654
subst 16647 16648 16577 16653 16655
refl 16605
law 16657
subst 16646 16603 16577 16656 16658
subst 16609 16610 16579 16644 16659
* 16574 1
+ 70 9695
= 16661 16662
* 135 1
+ 882 59
= 16664 16665
all 16666
spec 80 5 1764
spec 16667 252 16668
spec 16663 4698 16669
subst 16576 16605 16579 16660 16670
subst 16576 16579 16567 16602 16671
* 16572 113
* 16574 4748
= 16674 16661
refl 16673
law 16676
subst 16675 113 4698 16148 16677
* 1 4748
= 16569 16679
spec 9331 5 9332
refl 16568
law 16682
subst 16680 1037 16572 16681 16683
subst 16571 16673 16573 16678 16684
subst 16571 16573 16567 16672 16685
subst 16570 16568 16567 16686 16683
+ 3231 355
+ 64 16688
+ 1219 16689
+ 691 6302
+ 1307 16691
+ 6210 16692
= 16693 1
+ 1219 16688
+ 64 16695
+ 6210 16691
+ 1307 16697
= 16698 9877
= 16697 1
+ 1219 355
+ 3231 16701
+ 6210 6302
+ 691 16703
= 16704 3207
+ 6210 1
+ 1 6210
= 16706 16707
spec 15 1219 1764
spec 16708 355 16709
refl 16702
law 16711
subst 16705 16701 16565 16710 16712
+ 6210 3207
+ 691 16706
= 16714 16715
+ 6237 8
+ 6237 1
+ 5 16718
= 16717 16719
all 16720
spec 34 1219 1764
spec 16721 3231 16722
spec 16716 355 16723
subst 16700 16702 16566 16713 16724
refl 16696
law 16726
subst 16699 16695 16566 16725 16727
+ 6210 9877
+ 1307 16706
= 16729 16730
spec 16721 64 16722
spec 16731 16688 16732
subst 16694 16696 16567 16728 16733
* 1037 1
+ 355 16735
+ 1219 16736
+ 6210 16555
= 16738 16706
= 16555 1
+ 64 3231
+ 355 16741
+ 1307 691
+ 6302 16743
= 16744 1
+ 355 3231
+ 64 16746
+ 6302 691
+ 1307 16748
= 16749 9877
spec 12045 3231 12046
refl 16747
law 16752
subst 16750 16746 16688 16751 16753
+ 6302 9877
= 16755 16598
spec 12207 64 12208
spec 16756 3231 16757
subst 16745 16747 16689 16754 16758
= 16555 11173
= 16554 1
* 16572 1
* 16574 5
= 16763 1
+ 59 3785
+ 69 9689
= 16766 1
+ 64 3785
+ 1307 9689
= 16769 9877
refl 16768
law 16771
subst 16770 3785 3231 9698 16772
= 16766 9702
refl 16765
law 16775
subst 16774 59 64 11233 16776
subst 16767 16768 16741 16773 16777
spec 16663 1 16669
subst 16764 16765 16741 16778 16779
= 16554 64
refl 16735
law 16782
subst 16781 1037 16572 16681 16783
subst 16761 16762 16741 16780 16784
refl 16736
law 16786
subst 16760 16735 16741 16785 16787
subst 16740 16742 16689 16759 16788
refl 16737
law 16790
subst 16739 16736 16689 16789 16791
+ 1 16555
= 16556 16793
+ 1403 16736
refl 16795
law 16796
subst 16794 1403 1219 16620 16797
subst 16564 16737 16690 16792 16798
subst 16564 16690 16567 16734 16799
subst 16564 16567 16568 16687 16800
subst 16558 113 17 16563 16801
subst 16548 1037 127 16553 16802
mp 16544 16545 16803
intro 16804
mp 16541 1764 16805
intro 16806
gen 16807
mp 116 1764 16808
intro 16809
dne 16810
mp 16537 1764 16811
intro 16812
gen 16813
mp 131 1764 16814
intro 16815
dne 16816
intro 16817
intro 16818
gen 16819
gen 16820
gen 16821
gen 16822
mp 158 16533 16823
intro 16824
+ 4662 1
= 16826 133
imp 16827 89
all 16828
imp 16829 89
+ 1406 1
= 16831 4662
imp 16832 89
all 16833
imp 16834 89
+ 4662 8
= 16836 133
spec 16833 8 1764
+ 1406 18
= 16839 4698
+ 9017 1
= 16839 16841
= 16839 1
+ 5 4722
+ 1 16844
+ 1037 113
+ 9017 4748
= 1 16847
= 16847 1
+ 16572 4698
+ 16574 16498
= 16851 1
+ 1 4722
+ 5 16853
spec 32 4722 9484
+ 252 4698
+ 5 16856
+ 395 16498
+ 17 16858
= 16859 25
= 16858 1
+ 1 4662
+ 5 1406
= 16863 8
spec 9331 112 9332
refl 16862
law 16866
subst 16864 4662 4722 16865 16867
+ 309 8
+ 5 2222
= 16869 16870
all 16871
spec 34 252 1764
spec 16872 1 16873
spec 4689 112 16874
subst 16861 16862 16853 16868 16875
refl 16857
law 16877
subst 16860 16856 16853 16876 16878
+ 16574 1
+ 17 2128
= 16880 16881
spec 9129 252 9130
spec 16882 4698 16883
subst 16852 16857 16854 16879 16884
subst 16852 16854 16845 16855 16885
+ 16572 113
+ 16574 4748
= 16888 16880
refl 16887
law 16890
subst 16889 113 4698 16148 16891
+ 1 4748
= 16847 16893
refl 16846
law 16895
subst 16894 1037 16572 16681 16896
subst 16849 16887 16850 16892 16897
subst 16849 16850 16845 16886 16898
subst 16848 16846 16845 16899 16896
+ 4722 13
+ 127 395
+ 16902 9180
= 16903 1
+ 1 16572
+ 112 16905
+ 5 16574
+ 127 16907
= 16908 1
+ 112 16572
+ 1 16910
+ 127 16574
+ 5 16912
= 16913 8
+ 127 25
= 16915 16484
spec 9624 5 9625
spec 16916 252 16917
refl 16911
law 16919
subst 16914 16910 16844 16918 16920
spec 4732 16572 9632
subst 16909 16911 16845 16921 16922
+ 252 13
+ 112 16924
+ 395 9180
+ 127 16926
= 16927 128
= 16926 1
+ 1 1037
+ 5 9017
= 16931 8
refl 16930
law 16933
subst 16932 1037 16572 16681 16934
spec 4689 5 16874
subst 16929 16930 16905 16935 16936
refl 16925
law 16938
subst 16928 16924 16905 16937 16939
+ 16902 1
+ 127 2128
= 16941 16942
+ 1037 1
= 16944 9621
all 16945
spec 23 112 1764
spec 16946 252 16947
spec 16943 13 16948
subst 16904 16925 16906 16940 16949
subst 16904 16906 16845 16923 16950
+ 4722 8
+ 16902 18
= 16953 16941
refl 16952
law 16955
subst 16954 8 13 9426 16956
+ 1 18
= 16839 16958
refl 16836
law 16960
subst 16959 4662 4722 16865 16961
subst 16843 16952 16901 16957 16962
subst 16843 16901 16845 16951 16963
subst 16843 16845 16846 16900 16964
subst 16842 113 17 16563 16965
subst 16840 1037 127 16553 16966
mp 16837 16838 16967
intro 16968
mp 16835 1764 16969
intro 16970
gen 16971
mp 116 1764 16972
intro 16973
dne 16974
mp 16830 1764 16975
intro 16976
gen 16977
mp 131 1764 16978
intro 16979
dne 16980
intro 16981
intro 16982
gen 16983
gen 16984
gen 16985
gen 16986
mp 145 16825 16987
intro 16988
= 4730 17
spec 13556 8 1764
+ 252 18
= 16992 1
= 16992 13
= 1 7367
subst 16995 4748 112 1764 7501
refl 112
law 16997
subst 1885 112 4748 16996 16998
+ 1 16498
+ 7367 5
= 1 17001
= 17001 1
+ 7665 5
= 17004 1
+ 5 1775
spec 32 127 9484
+ 17 1037
= 17008 25
spec 4678 1 4679
refl 4731
law 17011
subst 17009 128 1775 17010 17012
+ 7665 1
+ 17 1501
= 17014 17015
spec 9129 127 9130
spec 17016 1 17017
subst 17005 4731 17006 17013 17018
subst 17005 17006 17000 17007 17019
= 17001 13
spec 4678 5 4679
refl 4749
law 17023
subst 17021 4748 16498 17022 17024
subst 17003 16507 17000 17020 17025
subst 17002 4749 17000 17026 17024
+ 127 13
+ 252 9180
= 17029 1
+ 5 7367
= 17031 8
refl 16893
law 17033
subst 17032 4748 16498 17022 17034
spec 4690 1 4691
spec 9623 5 17036
subst 17030 16893 17000 17035 17037
= 16992 1501
refl 4730
law 17040
subst 17039 8 13 9426 17041
subst 16993 17028 17000 17038 17042
subst 16993 17000 4749 17027 17043
subst 16994 4748 112 16999 17044
subst 16993 113 17 16563 17045
mp 16990 16991 17046
intro 17047
mp 13558 1764 17048
intro 17049
gen 17050
mp 116 1764 17051
intro 17052
dne 17053
mp 8685 1764 17054
intro 17055
gen 17056
mp 116 1764 17057
intro 17058
dne 17059
intro 17060
intro 17061
gen 17062
gen 17063
gen 17064
mp 126 16989 17065
intro 17066
= 11756 1
spec 106 0 1764
= 4415 1
subst 17070 5 1 1764 11760
mp 17068 17069 17071
intro 17072
intro 17073
gen 17074
gen 17075
mp 111 17067 17076
intro 17077
= 11780 193
spec 100 51 1764
= 1 6
subst 17081 193 304 11799 1954
subst 11784 304 193 17082 11782
mp 17079 17080 17083
intro 17084
gen 17085
mp 103 17078 17086
intro 17087
spec 95 1 1764
spec 3 1 1764
mp 3 17089 17090
intro 17091
gen 17092
mp 98 17088 17093
intro 17094
= 11785 1
spec 90 0 1764
mp 17096 17097 11789
intro 17098
gen 17099
mp 93 17095 17100
intro 17101
* 69 193
* 5 193
* 17 17104
= 17103 17105
imp 84 17106
all 17107
* 59 0
* 1 0
* 5 17110
= 17109 17111
ind 84
* 69 0
= 17114 1
* 5 0
= 5449 70
= 1 17116
mul0 1
law 17119
refl 17110
law 17121
subst 17118 17110 0 17120 17122
refl 17116
law 17124
subst 17117 0 17110 17123 17125
= 1 5449
mul0 5
law 17128
subst 17127 17116 0 17129 17125
subst 1971 17116 17111 17126 17130
mul0 59
law 17132
subst 17115 0 17111 17131 17133
mp 17112 17113 17134
* 934 6
= 17136 1
+ 82 69
* 934 5
+ 17139 934
= 17140 1
+ 83 69
+ 12459 934
= 17143 1
+ 59 5
* 17 17145
+ 69 17
* 112 17147
= 17148 882
* 17 6
= 1 17150
mulS 5 1
law 17152
refl 17104
law 17154
subst 17151 17104 17145 17153 17155
refl 17146
law 17157
subst 17149 17145 17104 17156 17158
= 1 17148
+ 69 1
* 112 17161
+ 12459 882
= 17162 17163
spec 10053 59 10054
spec 17164 5 17165
subst 17160 17146 17142 17166 17158
subst 17144 17146 17105 17159 17167
= 17140 11538
refl 17138
law 17170
subst 17169 82 83 1764 17171
subst 17141 17142 17105 17168 17172
mulS 69 1
law 17174
subst 17137 17138 17105 17173 17175
intro 17176
gen 17177
mp 17108 17135 17178
gen 17179
gen 17180
mp 87 17102 17181
intro 17182
+ 112 17
* 17184 5
= 17185 1
* 1 18
* 5 17184
= 17188 1
+ 5320 64
+ 355 1307
= 17191 1
+ 70 64
+ 148 1307
= 17194 5397
spec 66 1 1764
spec 65 5 17196
refl 17193
law 17198
subst 17195 64 59 17197 17199
+ 1 1307
= 17191 17201
spec 65 17 17196
refl 17190
law 17204
subst 17202 5320 70 17203 17205
subst 17192 17193 77 17200 17206
* 5 113
+ 355 59
= 17208 17209
spec 73 17 9275
spec 17210 5 17211
subst 17189 17190 77 17207 17212
* 17184 1
* 1 17184
= 17214 17215
spec 66 18 1764
spec 17216 1 17217
subst 17186 17187 77 17213 17218
gen 17219
gen 17220
gen 17221
mp 81 17183 17222
intro 17223
* 17 16320
* 17 193
+ 69 17226
= 17225 17227
imp 72 17228
all 17229
* 5 11785
+ 59 17116
= 17231 17232
ind 72
* 17 11756
= 17235 1
= 69 1
+ 59 0
+ 69 0
= 17239 17161
refl 17238
law 17241
subst 17240 0 17116 17130 17242
= 1 17239
add0 59
law 17245
subst 17244 17238 59 17246 17242
subst 17237 17238 17232 17243 17247
= 17235 70
refl 17231
law 17250
subst 17249 11785 1 11789 17251
subst 17236 59 17232 17248 17252
mp 17233 17234 17253
* 112 16333
= 17255 1
* 17 9
s 18
* 112 17258
= 17259 1
+ 68 17
* 112 18
+ 17262 112
= 17263 1
+ 71 17
+ 934 148
+ 17266 112
= 17267 1
+ 70 17
+ 69 17269
+ 148 112
+ 934 17271
+ 934 1
= 17272 17273
* 112 6
= 1 17275
mulS 17 1
law 17277
refl 17226
law 17279
subst 17276 17226 17269 17278 17280
refl 17270
law 17282
subst 17274 17269 17226 17281 17283
+ 17266 1
+ 934 5397
= 17285 17286
+ 4290 5
+ 17288 1
+ 4290 8
= 17289 17290
all 17291
spec 23 69 1764
spec 17292 70 17293
spec 17287 17 17294
subst 17268 17270 17227 17284 17295
= 17263 4698
refl 17261
law 17298
subst 17297 68 71 1764 17299
subst 17264 17265 17227 17296 17300
mulS 17 8
law 17302
subst 17260 17261 17227 17301 17303
= 17255 882
addS 5 1
law 17306
refl 17225
law 17308
subst 17305 16320 9 17307 17309
subst 17256 17257 17227 17304 17310
intro 17311
gen 17312
mp 17230 17254 17313
gen 17314
gen 17315
mp 75 17224 17316
intro 17317
= 17104 14674
imp 65 17319
all 17320
= 17110 48
ind 65
= 17116 1
* 0 5
= 1 17325
spec 49 1 1764
refl 48
law 17328
subst 17326 48 0 17327 17329
subst 17324 0 48 17330 17120
mp 17322 17323 17331
= 17150 1
= 17147 1
+ 64 5
* 6 17
= 1 17336
spec 62 1 1764
spec 61 5 17338
refl 14674
law 17340
subst 17337 14674 17335 17339 17341
= 17147 42
refl 17145
law 17344
subst 17343 59 64 1764 17345
subst 17334 17335 14674 17342 17346
subst 17333 17145 14674 17347 17153
intro 17348
gen 17349
mp 17321 17332 17350
gen 17351
mp 67 17318 17352
intro 17353
* 6 193
+ 17104 193
= 17355 17356
imp 61 17357
all 17358
+ 17110 0
= 14815 17360
ind 61
= 14819 1
+ 17116 0
= 1 17364
add0 17110
law 17366
refl 17360
law 17368
subst 17365 17360 17110 17367 17369
subst 1971 17110 17360 17370 17123
subst 17363 0 17360 17371 14823
mp 17361 17362 17372
* 168 6
= 17374 1
+ 12009 168
= 17376 1
+ 60 6
+ 69 5
+ 17379 168
= 17380 1
+ 60 5
s 17382
+ 17379 17
s 17384
= 17385 1
+ 17145 1
s 17387
+ 17147 5
s 17389
= 17390 1
+ 17145 193
+ 17147 6
= 17393 16322
refl 17392
law 17395
subst 17394 17145 17104 17156 17396
= 1 17393
addS 17145 1
law 17399
subst 17398 17392 17388 17400 17396
subst 17391 17392 17356 17397 17401
= 17385 193
+ 17379 1
+ 17161 5
= 17404 17405
+ 1020 1
+ 17273 5
= 17407 17408
all 17409
spec 29 59 1764
spec 17410 1 17411
spec 17406 5 17412
refl 17383
law 17414
subst 17403 17382 17387 17413 17415
subst 17386 17388 17356 17402 17416
addS 60 5
law 17418
subst 17381 17383 17356 17417 17419
= 17376 16325
subst 17421 58 60 1764 14943
subst 17377 17378 17356 17420 17422
mulS 6 1
law 17424
subst 17375 14941 17356 17423 17425
intro 17426
gen 17427
mp 17359 17373 17428
gen 17429
mp 63 17354 17430
intro 17431
* 51 193
= 17433 193
imp 56 17434
all 17435
* 51 0
= 17437 0
ind 56
mul0 51
law 17440
mp 17438 17439 17441
* 51 6
= 17443 1
+ 55 51
+ 218 51
= 17446 1
+ 55 0
s 17448
+ 218 0
s 17450
= 17451 1
subst 13789 55 1 1764 13791
= 17451 193
add0 55
law 17455
refl 17449
law 17457
subst 17454 17448 55 17456 17458
subst 17452 13782 193 17453 17459
addS 55 0
law 17461
subst 17447 17449 193 17460 17462
mulS 51 1
law 17464
subst 17444 17445 193 17463 17465
intro 17466
gen 17467
mp 17436 17442 17468
mp 57 17432 17469
intro 17470
= 9222 1
+ 17110 1
+ 17116 5
= 17474 1
= 17474 13
refl 17473
law 17477
subst 17476 17110 0 17120 17478
subst 17475 2 1 17090 17479
mulS 1 0
law 17481
subst 17472 17473 1 17480 17482
gen 17483
mp 54 17471 17484
intro 17485
* 0 193
= 17487 0
imp 49 17488
all 17489
* 0 0
= 17491 0
ind 49
mul0 0
law 17494
mp 17492 17493 17495
* 0 6
= 17497 1
+ 48 0
+ 17325 0
= 17500 1
add0 48
law 17502
subst 17501 48 0 1764 17503
mulS 0 1
law 17505
subst 17498 17499 0 17504 17506
intro 17507
gen 17508
mp 17490 17496 17509
mp 50 17486 17510
intro 17511
= 113 25
imp 17513 5186
= 128 8
= 127 5
imp 17515 17516
all 17517
spec 40 17 1764
spec 17518 5 17519
spec 17514 1 17520
= 135 1
= 16381 1
spec 14 5 11781
subst 17523 13 8 17524 1764
subst 17522 42 8 17525 16417
mp 36 17521 17526
intro 17527
gen 17528
gen 17529
gen 17530
mp 47 17512 17531
intro 17532
+ 17 193
= 17534 16320
imp 17535 37
imp 38 17536
all 17537
= 11756 11785
imp 17539 104
ind 38
subst 17070 11785 1 11789 1764
subst 1769 11756 1 17542 16338
intro 17543
mp 17540 17541 17544
= 16376 9
inj 25 8
law 17547
+ 112 6
= 17549 1
subst 17550 16320 9 17307 1764
= 1 17549
addS 17 1
law 17553
refl 17534
law 17555
subst 17552 17534 16376 17554 17556
subst 16379 17534 9 17551 17557
mp 17546 17548 17558
mp 36 1764 17559
intro 17560
intro 17561
gen 17562
mp 17538 17545 17563
gen 17564
gen 17565
mp 41 17533 17566
intro 17567
+ 112 18
= 17569 1
+ 17184 5
= 17571 1
+ 9180 1
+ 17 112
+ 17574 1
= 17575 9904
spec 9129 17 9130
spec 17576 1 17577
= 17571 13
spec 4699 5 4700
refl 19
law 17581
subst 17579 18 9180 17580 17582
subst 17572 17573 31 17578 17583
= 1 17571
+ 17184 1
= 17586 9903
spec 4751 5 4752
spec 17587 1 17588
subst 17585 19 20 17589 17582
subst 17570 19 31 17584 17590
gen 17591
gen 17592
gen 17593
mp 35 17568 17594
intro 17595
+ 17 13
+ 135 17
= 1 17598
spec 4751 1 4752
spec 9128 5 17600
refl 26
law 17602
subst 17599 26 17597 17601 17603
= 17569 113
refl 20
law 17606
subst 17605 8 13 9426 17607
subst 17570 17597 26 17604 17608
subst 17572 20 26 17609 17589
gen 17610
gen 17611
gen 17612
mp 30 17596 17613
intro 17614
+ 18 193
+ 17 16320
= 17616 17617
imp 21 17618
all 17619
+ 8 0
+ 5 11785
= 17621 17622
ind 21
+ 18 0
= 17625 1
= 18 25
= 1 11756
refl 11785
law 17629
subst 17628 11785 1 11789 17630
refl 8
law 17632
subst 17627 1 11785 17631 17633
add0 8
law 17635
subst 17626 8 17622 17634 17636
mp 17623 17624 17637
+ 17184 6
= 17639 1
s 19
s 17571
= 17642 1
s 20
s 17569
= 17645 1
+ 17 9
+ 112 17258
= 17648 113
= 1 16333
subst 17650 16320 9 17307 16349
refl 17647
law 17652
subst 17649 9 16320 17651 17653
= 1 17648
addS 17 8
law 17656
subst 17655 17647 17644 17657 17653
subst 17646 17647 17617 17654 17658
= 17642 193
refl 17641
law 17661
subst 17660 19 20 1764 17662
subst 17643 17644 17617 17659 17663
addS 18 1
law 17665
subst 17640 17641 17617 17664 17666
intro 17667
gen 17668
mp 17620 17638 17669
gen 17670
gen 17671
mp 24 17615 17672
intro 17673
= 16320 11728
imp 14 17675
all 17676
= 11785 2
ind 14
+ 0 5
= 1 17680
refl 2
law 17682
subst 17681 2 1 17090 17683
subst 17068 1 2 17684 11789
mp 17678 17679 17685
= 17258 1
s 13
= 1 11731
spec 11 1 1764
spec 10 5 17690
subst 17689 11728 17688 17691 11801
= 17258 193
refl 9
law 17694
subst 17693 8 13 1764 17695
subst 17687 17688 11728 17692 17696
subst 16334 9 11728 17697 17307
intro 17698
gen 17699
mp 17677 17686 17700
gen 17701
mp 16 17674 17702
intro 17703
+ 6 193
s 16320
= 17705 17706
imp 10 17707
all 17708
+ 193 0
= 17710 11786
ind 10
+ 6 0
= 17713 1
subst 1799 1 11785 17631 1954
add0 193
law 17716
subst 17714 193 11786 17715 17717
mp 17711 17712 17718
+ 168 6
= 17720 1
s 7
s 11734
= 17723 1
s 9
s 17258
= 17726 193
refl 17725
law 17728
subst 17727 9 16320 17651 17729
= 17723 193
refl 17722
law 17732
subst 17731 7 9 1764 17733
subst 17724 17725 17706 17730 17734
addS 6 1
law 17736
subst 17721 17722 17706 17735 17737
intro 17738
gen 17739
mp 17709 17719 17740
gen 17741
mp 12 17704 17742
intro 17743
+ 0 193
= 17745 193
imp 3 17746
all 17747
+ 0 0
= 17749 0
ind 3
add0 0
law 17752
mp 17750 17751 17753
+ 0 6
= 17755 1
s 2
s 17680
= 17758 193
refl 17757
law 17760
subst 17759 2 1 1764 17761
addS 0 1
law 17763
subst 17756 17757 193 17762 17764
intro 17765
gen 17766
mp 17748 17754 17767
mp 4 17744 17768"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n0) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * (Nat.succ (Nat.succ 0)))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n1) + n5) = (Nat.succ ((Nat.succ n0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n1 = 0) → (n2 = 0)) → ((((n1 = 0) → False) → (∀ n3 : Nat, ((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → (((((n1 = 0) → (n3 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n3) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * (Nat.succ (Nat.succ 0)))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, (((n4 + n5) = n1) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n1) + n5) = (n4 * (Nat.succ (Nat.succ 0)))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → (n2 = (Nat.succ n3))))) → False)) → False) → (n2 = (n0 + (Nat.succ 0)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n0)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * (Nat.succ (Nat.succ 0)))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n1) + n5) = (Nat.succ ((Nat.succ n0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n1)))))))) → ((((n1 = 0) → (n2 = 0)) ∧ (((n1 = 0) → False) → (∀ n3 : Nat, ((((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ 0))) → (n3 = 0)) ∧ (((n1 = 0) → (n3 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ (Nat.succ 0)))) → ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n1)) → (∃ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n3)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * (Nat.succ (Nat.succ 0)))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)))))))) ∧ ((∃ n5 : Nat, ((n4 + n5) = n1)) ∧ (∃ n5 : Nat, (((Nat.succ n1) + n5) = (n4 * (Nat.succ (Nat.succ 0)))))))))))) → (n2 = (Nat.succ n3)))))) → (n2 = (n0 + (Nat.succ 0)))))))) :=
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
