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
z
s 3
= 2 4
bot
imp 5 6
all 7
imp 8 6
s 4
+ 10 1
v n1
* 4 12
s 13
= 11 14
imp 15 6
all 16
imp 17 6
v n2
* 1 14
+ 20 4
= 19 21
imp 22 6
all 23
imp 24 6
imp 25 6
imp 18 26
imp 27 6
s 19
+ 29 1
v n7
= 30 31
imp 32 6
all 33
imp 34 6
s 12
+ 36 1
* 29 0
s 38
= 37 39
imp 40 6
all 41
imp 42 6
v n4
* 1 39
+ 45 12
= 44 46
imp 47 6
all 48
imp 49 6
imp 50 6
imp 43 51
imp 52 6
* 12 10
s 54
+ 55 1
s 29
* 57 0
s 58
= 56 59
imp 60 6
all 61
imp 62 6
* 1 59
+ 64 54
= 44 65
imp 66 6
all 67
imp 68 6
imp 69 6
imp 63 70
imp 71 6
imp 53 72
imp 35 73
all 74
all 75
s 44
+ 77 1
v n5
s 79
* 80 12
s 81
= 78 82
imp 83 6
all 84
imp 85 6
* 1 82
+ 87 44
= 19 88
imp 89 6
all 90
imp 91 6
imp 92 6
imp 86 93
imp 94 6
imp 95 6
imp 76 96
imp 97 6
imp 98 6
imp 28 99
imp 100 6
imp 101 6
all 102
imp 103 6
imp 104 6
all 105
imp 106 6
+ 79 1
+ 44 79
* 109 19
= 108 110
imp 111 6
all 112
imp 113 6
+ 44 1
+ 0 44
* 116 12
= 115 117
imp 114 118
+ 110 1
= 120 79
imp 121 6
all 122
imp 123 6
= 1 3
imp 124 125
imp 126 6
imp 119 127
imp 128 6
imp 129 125
imp 107 130
all 131
all 132
imp 133 6
v n9
= 30 135
imp 136 6
all 137
imp 138 6
imp 139 73
all 140
all 141
v n6
s 143
+ 144 1
s 31
* 146 12
s 147
= 145 148
imp 149 6
all 150
imp 151 6
* 1 148
+ 153 143
= 19 154
imp 155 6
all 156
imp 157 6
imp 158 6
imp 152 159
imp 160 6
imp 161 6
imp 142 162
imp 163 6
imp 164 6
imp 28 165
imp 166 6
imp 167 6
all 168
imp 169 6
imp 170 6
all 171
imp 172 6
+ 31 1
+ 143 31
* 175 44
= 174 176
imp 177 6
all 178
imp 179 6
+ 143 19
+ 79 143
* 182 0
= 181 183
imp 180 184
+ 176 1
= 186 31
imp 187 6
all 188
imp 189 6
= 19 3
imp 190 191
imp 192 6
imp 185 193
imp 194 6
= 12 3
imp 191 196
imp 191 6
= 11 4
imp 199 6
all 200
imp 201 6
imp 202 125
= 0 3
imp 204 125
= 11 10
imp 206 6
all 207
imp 208 6
+ 4 1
= 210 44
imp 211 6
all 212
imp 213 6
= 30 143
imp 215 6
all 216
imp 217 6
imp 218 73
all 219
all 220
s 0
+ 222 1
* 77 12
s 224
= 223 225
imp 226 6
all 227
imp 228 6
* 1 225
+ 230 0
= 19 231
imp 232 6
all 233
imp 234 6
imp 235 6
imp 229 236
imp 237 6
imp 238 6
imp 221 239
imp 240 6
imp 241 6
imp 28 242
imp 243 6
imp 244 6
all 245
imp 246 6
imp 247 6
all 248
imp 249 6
+ 12 1
= 251 79
imp 252 6
all 253
imp 254 6
+ 80 1
= 256 54
imp 257 6
all 258
imp 259 6
imp 260 6
imp 255 261
imp 262 6
imp 263 6
imp 250 264
imp 265 6
imp 266 6
all 267
imp 268 6
imp 214 269
imp 209 270
imp 271 6
imp 205 272
imp 273 6
imp 274 6
imp 203 275
imp 276 6
s 1
= 19 278
imp 277 279
all 280
imp 198 281
imp 282 6
imp 197 283
imp 284 6
= 79 3
imp 286 125
imp 286 6
= 143 3
imp 289 125
= 210 31
imp 291 6
all 292
imp 293 6
v n8
= 251 295
imp 296 6
all 297
imp 298 6
s 295
+ 300 1
= 301 54
imp 302 6
all 303
imp 304 6
imp 305 6
imp 299 306
imp 307 6
imp 308 6
imp 250 309
imp 310 6
imp 311 6
all 312
imp 313 6
imp 294 314
imp 209 315
imp 316 6
imp 290 317
imp 318 6
imp 319 6
imp 203 320
imp 321 6
= 12 278
imp 322 323
all 324
imp 288 325
imp 326 6
imp 287 327
imp 328 6
+ 1 44
= 12 330
imp 329 331
imp 285 332
imp 195 333
imp 173 334
all 335
all 336
all 337
all 338
imp 134 339
imp 9 340
all 341
all 342
all 343"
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
imp 505 89
= 217 51
imp 1339 89
all 1340
imp 1341 89
imp 1342 191
= 112 0
imp 1344 191
= 217 216
imp 1346 89
all 1347
imp 1348 89
* 5 216
s 1350
+ 1351 1
= 1352 258
imp 1353 89
all 1354
imp 1355 89
+ 263 1350
= 127 1357
imp 1358 89
all 1359
imp 1360 89
imp 1361 89
imp 1356 1362
imp 1363 89
imp 251 1364
imp 399 1365
all 1366
all 1367
imp 1368 436
imp 1369 89
imp 1370 89
imp 232 1371
imp 1372 89
imp 1373 89
all 1374
imp 1375 89
imp 1376 89
all 1377
imp 1378 89
= 8 252
imp 1380 89
all 1381
imp 1382 89
+ 531 1
= 1384 1350
imp 1385 89
all 1386
imp 1387 89
imp 1388 89
imp 1383 1389
imp 1390 89
imp 1391 89
imp 1379 1392
imp 1393 89
imp 1394 89
all 1395
imp 1396 89
imp 945 1397
imp 1349 1398
imp 1399 89
imp 1345 1400
imp 1401 89
imp 1402 89
imp 1343 1403
imp 1404 89
= 17 193
imp 1405 1406
all 1407
imp 1338 1408
imp 1409 89
imp 506 1410
imp 1411 89
imp 505 191
imp 1405 194
all 1414
imp 1338 1415
imp 1416 89
imp 1413 1417
imp 1418 89
imp 1419 104
imp 1412 1420
all 1421
all 1422
all 1423
+ 112 17
= 25 1425
imp 1426 89
all 1427
imp 1428 89
= 8 18
imp 1429 1430
+ 1425 1
= 1432 17
imp 1433 89
all 1434
imp 1435 89
imp 1436 191
imp 1437 89
imp 1431 1438
imp 1439 89
= 1 17
imp 1440 1441
all 1442
all 1443
all 1444
imp 831 89
all 1446
imp 1447 89
all 1448
all 1449
imp 956 201
imp 117 191
imp 1452 89
imp 1451 1453
imp 1454 89
imp 1455 89
all 1456
imp 1457 89
all 1458
all 1459
= 70 5
imp 1461 89
all 1462
imp 1463 89
imp 192 108
imp 1464 1465
all 1466
all 1467
= 563 533
imp 1469 89
all 1470
imp 1471 89
+ 538 127
= 17 1473
imp 1474 89
all 1475
imp 1476 89
imp 1477 89
imp 1472 1478
imp 1479 89
imp 1480 89
imp 786 1481
imp 1482 89
imp 1483 89
imp 232 1484
imp 1485 89
imp 1486 89
all 1487
imp 1488 89
imp 1489 89
all 1490
imp 1491 89
imp 797 104
imp 1492 1493
all 1494
all 1495
all 1496
all 1497
imp 399 527
all 1499
all 1500
imp 1501 436
imp 1502 89
imp 1503 89
imp 232 1504
imp 1505 89
imp 1506 89
all 1507
imp 1508 89
imp 1509 89
all 1510
imp 1511 89
+ 400 395
= 169 1513
imp 1514 89
all 1515
imp 1516 89
imp 1517 527
all 1518
all 1519
* 252 112
s 1521
+ 1522 1
+ 395 127
s 1524
* 1525 5
s 1526
= 1523 1527
imp 1528 89
all 1529
imp 1530 89
* 1 1527
+ 1532 1521
= 17 1533
imp 1534 89
all 1535
imp 1536 89
imp 1537 89
imp 1531 1538
imp 1539 89
imp 1540 89
imp 1520 1541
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
imp 1512 1552
all 1553
all 1554
imp 831 1555
all 1556
all 1557
all 1558
= 169 400
imp 1560 89
all 1561
imp 1562 89
imp 1563 527
all 1564
all 1565
* 748 5
s 1567
= 563 1568
imp 1569 89
all 1570
imp 1571 89
* 1 1568
+ 1573 127
= 17 1574
imp 1575 89
all 1576
imp 1577 89
imp 1578 89
imp 1572 1579
imp 1580 89
imp 1581 89
imp 1566 1582
imp 1583 89
imp 1584 89
imp 232 1585
imp 1586 89
imp 1587 89
all 1588
imp 1589 89
imp 1590 89
all 1591
imp 1592 89
imp 558 1464
imp 1593 1594
imp 132 1595
all 1596
all 1597
all 1598
all 1599
all 1600
= 304 252
imp 1602 89
all 1603
imp 1604 89
imp 558 108
imp 1593 1606
imp 132 1607
imp 1605 1608
all 1609
all 1610
all 1611
all 1612
all 1613
= 217 252
imp 1615 89
all 1616
imp 1617 89
+ 252 1
= 1619 51
imp 1620 89
all 1621
imp 1622 89
imp 1623 505
imp 1344 505
v n10
* 5 1626
s 1627
+ 1628 1
= 1629 258
imp 1630 89
all 1631
imp 1632 89
+ 263 1627
= 127 1634
imp 1635 89
all 1636
imp 1637 89
imp 1638 89
imp 1633 1639
imp 1640 89
imp 251 1641
imp 1563 1642
all 1643
all 1644
= 330 1568
imp 1646 89
all 1647
imp 1648 89
+ 1573 112
= 17 1650
imp 1651 89
all 1652
imp 1653 89
imp 1654 89
imp 1649 1655
imp 1656 89
imp 1657 89
imp 1645 1658
imp 1659 89
imp 1660 89
imp 232 1661
imp 1662 89
imp 1663 89
all 1664
imp 1665 89
imp 1666 89
all 1667
imp 1668 89
= 1384 691
imp 1670 89
all 1671
imp 1672 89
imp 1673 89
imp 1383 1674
imp 1675 89
imp 1676 89
imp 1669 1677
imp 1678 89
imp 1679 89
all 1680
imp 1681 89
imp 945 1682
imp 1618 1683
imp 1684 89
imp 1625 1685
imp 1686 89
imp 1687 89
imp 1624 1688
imp 1689 89
= 330 17
imp 1691 89
all 1692
imp 1693 89
= 563 5
imp 1695 89
all 1696
imp 1697 89
imp 1512 1698
imp 1694 1699
imp 1690 1700
imp 945 1701
imp 1618 1702
all 1703
all 1704
all 1705
all 1706
all 1707
imp 296 191
imp 297 191
= 304 355
imp 1711 89
all 1712
imp 1713 89
imp 1714 89
imp 1306 1715
imp 1716 89
imp 1717 89
imp 831 1718
imp 1719 89
imp 1720 89
all 1721
imp 1722 89
imp 1302 1723
imp 303 1724
imp 1725 89
imp 1710 1726
imp 1727 89
imp 1728 89
imp 1709 1729
imp 1730 89
imp 1731 191
all 1732
all 1733
imp 473 191
imp 391 1735
all 1736
all 1737
all 1738
imp 503 191
imp 1512 571
imp 1741 89
imp 1742 89
all 1743
imp 1744 89
imp 499 1745
imp 495 1746
imp 1747 89
imp 1413 1748
imp 1749 89
imp 1750 89
imp 1740 1751
imp 1752 89
imp 1753 104
imp 584 1754
all 1755
all 1756
all 1757
all 1758
imp 393 89
= 563 1350
imp 1761 89
all 1762
imp 1763 89
imp 1764 89
imp 562 1765
imp 1766 89
imp 1767 89
imp 1379 1768
imp 1769 89
imp 1770 89
all 1771
imp 1772 89
imp 499 1773
imp 1349 1774
imp 1775 89
imp 1413 1776
imp 1777 89
imp 1778 89
imp 1343 1779
imp 1780 89
imp 1781 194
all 1782
imp 1760 1783
imp 1784 89
imp 394 1785
imp 1786 89
imp 1787 89
all 1788
imp 1789 89
all 1790
= 169 51
imp 1792 89
all 1793
imp 1794 89
imp 1795 272
all 1796
all 1797
* 216 5
s 1799
= 330 1800
imp 1801 89
all 1802
imp 1803 89
* 1 1800
+ 1805 112
= 17 1806
imp 1807 89
all 1808
imp 1809 89
imp 1810 89
imp 1804 1811
imp 1812 89
imp 1813 89
imp 1798 1814
imp 1815 89
imp 1816 89
imp 232 1817
imp 1818 89
imp 1819 89
all 1820
imp 1821 89
imp 1822 89
all 1823
imp 1824 89
all 1825
imp 473 308
imp 117 1827
imp 383 1828
all 1829
all 1830
all 1831
= 113 127
imp 1833 89
all 1834
imp 1835 89
= 18 112
imp 1836 1837
imp 132 393
imp 1839 89
imp 1838 1840
imp 1841 89
= 159 127
imp 1843 89
all 1844
imp 1845 89
imp 1846 204
imp 1842 1847
all 1848
all 1849
all 1850
all 1851
imp 562 956
imp 1512 1853
imp 1690 1854
imp 1618 1855
all 1856
all 1857
all 1858
all 1859
all 1860
+ 69 1
= 1862 112
imp 1863 89
imp 1000 1864
imp 1865 89
imp 1866 89
all 1867
imp 1868 89
imp 1869 89
all 1870
imp 1871 89
imp 308 1872
all 1873
all 1874
= 1 112
imp 505 1876
+ 882 5
= 1878 127
imp 1879 89
all 1880
imp 1881 89
imp 1882 89
imp 1000 1883
imp 1884 89
imp 499 1885
imp 1886 89
imp 1877 1887
imp 1888 89
imp 1866 1889
all 1890
all 1891
all 1892
all 1893
imp 393 1441
+ 70 5
= 1896 112
imp 1897 89
all 1898
imp 1899 89
imp 1900 89
imp 292 1901
imp 1902 89
imp 387 1903
imp 1904 89
imp 1895 1905
imp 1906 89
imp 1907 89
all 1908
imp 1909 89
all 1910
all 1911
= 330 252
imp 1913 89
all 1914
imp 1915 89
* 127 112
+ 1917 17
= 1918 252
imp 1919 89
imp 1916 1920
imp 1921 89
= 7 252
imp 1923 89
all 1924
imp 1925 89
* 127 5
+ 1927 1
= 1928 252
imp 1929 89
imp 1926 1930
imp 1931 89
= 112 5
= 17 1
imp 1934 89
imp 1933 1935
imp 1936 89
imp 1932 1937
imp 1922 1938
all 1939
all 1940
all 1941
all 1942
all 1943
all 1944
= 7 127
imp 1946 89
all 1947
imp 1948 89
+ 934 1
= 1950 127
imp 1951 89
imp 1949 1952
imp 1953 89
imp 1954 89
all 1955
imp 1956 89
imp 499 1957
imp 1958 89
imp 506 1959
imp 1960 89
imp 1889 1866
imp 1961 1962
imp 499 1963
all 1964
all 1965
all 1966
all 1967
imp 1889 1863
imp 1961 1969
all 1970
all 1971
all 1972
all 1973
imp 387 1869
imp 1975 89
imp 394 1976
imp 1977 89
all 1864
imp 1979 89
imp 1978 1980
all 1981
all 1982
all 1983
s 133
+ 1985 1
= 1986 135
imp 1987 89
all 1988
imp 1989 89
imp 108 1990
imp 840 1991
all 1992
all 1993
all 1994
all 1995
* 17 6
= 330 1997
imp 1998 89
all 1999
imp 2000 89
imp 1978 2001
imp 387 2002
all 2003
all 2004
all 2005
+ 148 1
= 2007 127
imp 2008 89
all 2009
imp 2010 89
imp 204 2011
imp 2011 204
imp 2013 89
imp 2012 2014
imp 2015 89
imp 1961 2016
imp 499 2017
all 2018
all 2019
all 2020
all 2021
imp 1512 562
imp 956 2023
imp 1690 2024
imp 945 2025
imp 1618 2026
all 2027
all 2028
all 2029
all 2030
all 2031
imp 1306 191
all 2033
all 2026
all 2035
all 2036
all 2037
all 2038
imp 1949 2009
imp 2040 89
imp 2041 89
all 2042
imp 2043 89
imp 499 2044
imp 2045 89
imp 1413 2046
imp 2047 89
imp 2048 104
imp 1961 2049
all 2050
all 2051
all 2052
all 2053
= 1862 0
imp 2055 89
imp 1000 2056
imp 2057 89
imp 2058 89
all 2059
imp 2060 89
imp 387 2061
imp 2062 89
imp 394 2063
imp 2064 89
imp 2065 191
all 2066
all 2067
= 169 1626
imp 2069 89
all 2070
imp 2071 89
v n12
* 5 2073
s 2074
+ 2075 1
= 2076 258
imp 2077 89
all 2078
imp 2079 89
+ 263 2074
= 127 2081
imp 2082 89
all 2083
imp 2084 89
imp 2085 89
imp 2080 2086
imp 2087 89
imp 251 2088
imp 2072 2089
all 2090
all 2091
s 309
+ 2093 1
s 400
* 2095 5
s 2096
= 2094 2097
imp 2098 89
all 2099
imp 2100 89
* 1 2097
+ 2102 309
= 17 2103
imp 2104 89
all 2105
imp 2106 89
imp 2107 89
imp 2101 2108
imp 2109 89
imp 2110 89
imp 2092 2111
imp 2112 89
imp 2113 89
imp 232 2114
imp 2115 89
imp 2116 89
all 2117
imp 2118 89
imp 2119 89
all 2120
imp 2121 89
= 127 0
imp 2123 1344
= 7 395
imp 2125 89
all 2126
imp 2127 89
* 252 127
+ 2129 1
= 2130 309
imp 2131 89
imp 2128 2132
imp 2133 89
imp 2134 89
all 2135
imp 2136 89
imp 1605 2137
imp 2138 89
imp 2124 2139
imp 2140 89
+ 400 1
= 2142 51
imp 2143 89
all 2144
imp 2145 89
imp 2146 505
= 217 400
imp 2148 89
all 2149
imp 2150 89
v n13
* 5 2152
s 2153
+ 2154 1
= 2155 258
imp 2156 89
all 2157
imp 2158 89
+ 263 2153
= 127 2160
imp 2161 89
all 2162
imp 2163 89
imp 2164 89
imp 2159 2165
imp 2166 89
imp 251 2167
imp 1563 2168
all 2169
all 2170
imp 2171 1658
imp 2172 89
imp 2173 89
imp 232 2174
imp 2175 89
imp 2176 89
all 2177
imp 2178 89
imp 2179 89
all 2180
imp 2181 89
= 1384 512
imp 2183 89
all 2184
imp 2185 89
imp 2186 89
imp 1383 2187
imp 2188 89
imp 2189 89
imp 2182 2190
imp 2191 89
imp 2192 89
all 2193
imp 2194 89
imp 945 2195
imp 2151 2196
imp 2197 89
imp 1625 2198
imp 2199 89
imp 2200 89
imp 2147 2201
imp 2202 89
imp 2146 393
= 395 0
imp 2205 393
= 304 309
imp 2207 89
all 2208
imp 2209 89
imp 510 2168
all 2211
all 2212
imp 2213 547
imp 2214 89
imp 2215 89
imp 232 2216
imp 2217 89
imp 2218 89
all 2219
imp 2220 89
imp 2221 89
all 2222
imp 2223 89
= 8 400
imp 2225 89
all 2226
imp 2227 89
+ 2095 1
= 2229 512
imp 2230 89
all 2231
imp 2232 89
imp 2233 89
imp 2228 2234
imp 2235 89
imp 2236 89
imp 2224 2237
imp 2238 89
imp 2239 89
all 2240
imp 2241 89
imp 2210 2242
imp 2151 2243
imp 2244 89
imp 2206 2245
imp 2246 89
imp 2247 89
imp 2204 2248
imp 2249 89
+ 395 1
= 2251 17
imp 2252 89
all 2253
imp 2254 89
= 1619 5
imp 2255 2256
= 25 395
imp 2258 89
all 2259
imp 2260 89
imp 2261 191
imp 2262 89
imp 2257 2263
imp 2264 89
imp 2265 1934
imp 2250 2266
imp 2203 2267
imp 2141 2268
imp 2122 2269
all 2270
all 2271
all 2272
all 2273
all 2274
all 2275
all 2276
all 2277
= 252 0
imp 2279 1344
= 304 395
imp 2281 89
all 2282
imp 2283 89
= 7 309
imp 2285 89
all 2286
imp 2287 89
* 395 127
+ 2289 1
= 2290 252
imp 2291 89
imp 2288 2292
imp 2293 89
imp 2294 89
all 2295
imp 2296 89
imp 2284 2297
imp 2298 89
imp 2280 2299
imp 2300 89
= 2251 51
imp 2302 89
all 2303
imp 2304 89
imp 2305 505
= 217 395
imp 2307 89
all 2308
imp 2309 89
v n11
* 5 2311
s 2312
+ 2313 1
= 2314 258
imp 2315 89
all 2316
imp 2317 89
+ 263 2312
= 127 2319
imp 2320 89
all 2321
imp 2322 89
imp 2323 89
imp 2318 2324
imp 2325 89
imp 251 2326
imp 1563 2327
all 2328
all 2329
imp 2330 1658
imp 2331 89
imp 2332 89
imp 232 2333
imp 2334 89
imp 2335 89
all 2336
imp 2337 89
imp 2338 89
all 2339
imp 2340 89
= 1384 310
imp 2342 89
all 2343
imp 2344 89
imp 2345 89
imp 1383 2346
imp 2347 89
imp 2348 89
imp 2341 2349
imp 2350 89
imp 2351 89
all 2352
imp 2353 89
imp 945 2354
imp 2310 2355
imp 2356 89
imp 1625 2357
imp 2358 89
imp 2359 89
imp 2306 2360
imp 2361 89
imp 2305 393
imp 2123 393
imp 510 2327
all 2365
all 2366
imp 2367 547
imp 2368 89
imp 2369 89
imp 232 2370
imp 2371 89
imp 2372 89
all 2373
imp 2374 89
imp 2375 89
all 2376
imp 2377 89
= 8 395
imp 2379 89
all 2380
imp 2381 89
+ 748 1
= 2383 310
imp 2384 89
all 2385
imp 2386 89
imp 2387 89
imp 2382 2388
imp 2389 89
imp 2390 89
imp 2378 2391
imp 2392 89
imp 2393 89
all 2394
imp 2395 89
imp 1605 2396
imp 2310 2397
imp 2398 89
imp 2364 2399
imp 2400 89
imp 2401 89
imp 2363 2402
imp 2403 89
imp 387 305
imp 1709 89
imp 2405 2406
imp 2407 89
imp 2408 1934
imp 2404 2409
imp 2362 2410
imp 2301 2411
all 2412
all 2413
all 2414
all 2415
all 2416
all 2417
= 1619 127
imp 2419 89
all 2420
imp 2421 89
imp 2123 505
+ 1521 1
= 2424 127
imp 2425 89
imp 2128 2426
imp 2427 89
imp 2428 89
all 2429
imp 2430 89
imp 1605 2431
imp 2432 89
imp 2423 2433
imp 2434 89
imp 1623 393
imp 1344 393
imp 510 1642
all 2438
all 2439
imp 2440 547
imp 2441 89
imp 2442 89
imp 232 2443
imp 2444 89
imp 2445 89
all 2446
imp 2447 89
imp 2448 89
all 2449
imp 2450 89
imp 2451 1677
imp 2452 89
imp 2453 89
all 2454
imp 2455 89
imp 945 2456
imp 1618 2457
imp 2458 89
imp 2437 2459
imp 2460 89
imp 2461 89
imp 2436 2462
imp 2463 89
imp 1623 191
imp 399 1642
all 2466
all 2467
imp 2468 436
imp 2469 89
imp 2470 89
imp 232 2471
imp 2472 89
imp 2473 89
all 2474
imp 2475 89
imp 2476 89
all 2477
imp 2478 89
= 563 691
imp 2480 89
all 2481
imp 2482 89
imp 2483 89
imp 562 2484
imp 2485 89
imp 2486 89
imp 2479 2487
imp 2488 89
imp 2489 89
all 2490
imp 2491 89
imp 499 2492
imp 1618 2493
imp 2494 89
imp 1413 2495
imp 2496 89
imp 2497 89
imp 2465 2498
imp 2499 89
+ 1 51
= 5 2501
imp 2500 2502
imp 2464 2503
imp 2435 2504
imp 2422 2505
imp 1618 2506
all 2507
all 2508
all 2509
all 2510
all 2511
imp 1866 1961
all 2513
all 2514
all 2515
all 2516
imp 1342 393
* 216 17
+ 2519 112
= 2520 0
imp 2521 393
* 216 112
+ 2523 127
= 304 2524
imp 2525 89
all 2526
imp 2527 89
imp 510 1365
all 2529
all 2530
imp 2531 547
imp 2532 89
imp 2533 89
imp 232 2534
imp 2535 89
imp 2536 89
all 2537
imp 2538 89
imp 2539 89
all 2540
imp 2541 89
* 216 127
+ 2543 252
= 8 2544
imp 2545 89
all 2546
imp 2547 89
s 2544
+ 2549 1
= 2550 1350
imp 2551 89
all 2552
imp 2553 89
imp 2554 89
imp 2548 2555
imp 2556 89
imp 2557 89
imp 2542 2558
imp 2559 89
imp 2560 89
all 2561
imp 2562 89
imp 2528 2563
imp 1349 2564
imp 2565 89
imp 2522 2566
imp 2567 89
imp 2568 89
imp 2518 2569
imp 2570 89
imp 1781 2502
imp 2571 2572
all 2573
all 2574
imp 192 2575
imp 296 2576
all 2577
all 2578
* 216 1
+ 2580 5
= 2581 0
imp 2582 89
imp 2521 89
= 2524 0
imp 2585 191
= 304 2544
imp 2587 89
all 2588
imp 2589 89
* 216 252
+ 2591 395
= 8 2592
imp 2593 89
all 2594
imp 2595 89
s 2592
+ 2597 1
= 2598 1350
imp 2599 89
all 2600
imp 2601 89
imp 2602 89
imp 2596 2603
imp 2604 89
imp 2605 89
imp 1379 2606
imp 2607 89
imp 2608 89
all 2609
imp 2610 89
imp 2590 2611
imp 1349 2612
imp 2613 89
imp 2586 2614
imp 2615 89
imp 2616 89
imp 1343 2617
imp 2618 89
imp 2619 1406
all 2620
imp 2584 2621
imp 2622 89
imp 2522 2623
imp 2624 89
imp 1419 194
imp 2625 2626
all 2627
all 2628
imp 2583 2629
imp 296 2630
all 2631
all 2632
imp 1455 1451
all 2634
all 2635
all 2636
= 169 2093
imp 2638 89
all 2639
imp 2640 89
imp 2641 416
all 2642
all 2643
s 531
* 2645 5
s 2646
= 330 2647
imp 2648 89
all 2649
imp 2650 89
* 1 2647
+ 2652 112
= 17 2653
imp 2654 89
all 2655
imp 2656 89
imp 2657 89
imp 2651 2658
imp 2659 89
imp 2660 89
imp 2644 2661
imp 2662 89
imp 2663 89
imp 232 2664
imp 2665 89
imp 2666 89
all 2667
imp 2668 89
imp 2669 89
all 2670
imp 2671 89
= 1 355
imp 2672 2673
imp 1492 2674
all 2675
all 2676
all 2677
all 2678
= 51 0
imp 2680 191
imp 2680 89
= 304 51
imp 2683 89
all 2684
imp 2685 89
= 217 1350
imp 2687 89
all 2688
imp 2689 89
imp 2690 89
imp 1296 2691
imp 2692 89
imp 2693 89
imp 1379 2694
imp 2695 89
imp 2696 89
all 2697
imp 2698 89
imp 2686 2699
imp 1349 2700
imp 2701 89
imp 2681 2702
imp 2703 89
imp 2704 89
imp 1343 2705
imp 2706 89
imp 2707 194
all 2708
imp 2682 2709
imp 2710 89
imp 2681 2711
imp 2712 89
imp 2713 721
all 2714
= 169 511
imp 2716 89
all 2717
imp 2718 89
imp 2719 1365
all 2720
all 2721
* 2093 5
s 2723
= 2383 2724
imp 2725 89
all 2726
imp 2727 89
* 1 2724
+ 2729 395
= 17 2730
imp 2731 89
all 2732
imp 2733 89
imp 2734 89
imp 2728 2735
imp 2736 89
imp 2737 89
imp 2722 2738
imp 2739 89
imp 2740 89
imp 232 2741
imp 2742 89
imp 2743 89
all 2744
imp 2745 89
imp 2746 89
all 2747
imp 2748 89
+ 309 1
+ 395 309
* 2751 127
= 2750 2752
imp 2753 89
all 2754
imp 2755 89
+ 395 17
+ 252 395
* 2758 112
= 2757 2759
imp 2756 2760
+ 2752 1
= 2762 309
imp 2763 89
all 2764
imp 2765 89
imp 2766 505
imp 2767 89
imp 2761 2768
imp 2769 89
imp 2279 191
imp 2279 89
imp 2205 191
= 2229 1350
imp 2774 89
all 2775
imp 2776 89
imp 2777 89
imp 2228 2778
imp 2779 89
imp 2780 89
imp 1379 2781
imp 2782 89
imp 2783 89
all 2784
imp 2785 89
imp 2210 2786
imp 1349 2787
imp 2788 89
imp 2773 2789
imp 2790 89
imp 2791 89
imp 1343 2792
imp 2793 89
imp 2794 194
all 2795
imp 2772 2796
imp 2797 89
imp 2771 2798
imp 2799 89
+ 1 127
= 5 2801
imp 2800 2802
imp 1412 2803
imp 1338 2804
imp 2770 2805
imp 2749 2806
all 2807
all 2808
all 2809
all 2810
all 2811
imp 296 2812
all 2813
all 2814
imp 1836 953
imp 132 191
imp 2817 89
imp 2816 2818
imp 2819 89
imp 2820 104
imp 1842 2821
all 2822
all 2823
all 2824
all 2825
imp 2072 1365
all 2827
all 2828
imp 2829 2111
imp 2830 89
imp 2831 89
imp 232 2832
imp 2833 89
imp 2834 89
all 2835
imp 2836 89
imp 2837 89
all 2838
imp 2839 89
+ 309 400
* 2841 252
= 2142 2842
imp 2843 89
all 2844
imp 2845 89
+ 309 112
= 2847 2752
imp 2846 2848
+ 2842 1
= 2850 400
imp 2851 89
all 2852
imp 2853 89
imp 2854 1344
imp 2855 89
imp 2849 2856
imp 2857 89
imp 1344 89
imp 2123 191
= 2383 1350
imp 2861 89
all 2862
imp 2863 89
imp 2864 89
imp 2382 2865
imp 2866 89
imp 2867 89
imp 1379 2868
imp 2869 89
imp 2870 89
all 2871
imp 2872 89
imp 1605 2873
imp 1349 2874
imp 2875 89
imp 2860 2876
imp 2877 89
imp 2878 89
imp 1343 2879
imp 2880 89
= 112 193
imp 2881 2882
all 2883
imp 2859 2884
imp 2885 89
imp 1625 2886
imp 2887 89
imp 2205 89
= 309 0
imp 2890 191
= 304 400
imp 2892 89
all 2893
imp 2894 89
= 8 511
imp 2896 89
all 2897
imp 2898 89
s 511
+ 2900 1
= 2901 1350
imp 2902 89
all 2903
imp 2904 89
imp 2905 89
imp 2899 2906
imp 2907 89
imp 2908 89
imp 1379 2909
imp 2910 89
imp 2911 89
all 2912
imp 2913 89
imp 2895 2914
imp 1349 2915
imp 2916 89
imp 2891 2917
imp 2918 89
imp 2919 89
imp 1343 2920
imp 2921 89
imp 2922 194
all 2923
imp 2889 2924
imp 2925 89
imp 2773 2926
imp 2927 89
+ 1 252
= 17 2929
imp 2928 2930
imp 2888 2931
imp 2859 2932
imp 2858 2933
imp 2840 2934
= 169 2311
imp 2936 89
all 2937
imp 2938 89
imp 2939 1365
all 2940
all 2941
* 2900 5
s 2943
= 2229 2944
imp 2945 89
all 2946
imp 2947 89
* 1 2944
+ 2949 400
= 17 2950
imp 2951 89
all 2952
imp 2953 89
imp 2954 89
imp 2948 2955
imp 2956 89
imp 2957 89
imp 2942 2958
imp 2959 89
imp 2960 89
imp 232 2961
imp 2962 89
imp 2963 89
all 2964
imp 2965 89
imp 2966 89
all 2967
imp 2968 89
+ 511 1
+ 400 511
* 2971 395
= 2970 2972
imp 2973 89
all 2974
imp 2975 89
+ 400 127
= 2977 2842
imp 2976 2978
+ 2972 1
= 2980 511
imp 2981 89
all 2982
imp 2983 89
imp 2984 2123
imp 2985 89
imp 2979 2986
imp 2987 89
imp 2123 89
= 8 309
imp 2990 89
all 2991
imp 2992 89
= 2094 1350
imp 2994 89
all 2995
imp 2996 89
imp 2997 89
imp 2993 2998
imp 2999 89
imp 3000 89
imp 1379 3001
imp 3002 89
imp 3003 89
all 3004
imp 3005 89
imp 2284 3006
imp 1349 3007
imp 3008 89
imp 2771 3009
imp 3010 89
imp 3011 89
imp 1343 3012
imp 3013 89
imp 3014 1406
all 3015
imp 2989 3016
imp 3017 89
imp 2364 3018
imp 3019 89
imp 2890 89
= 400 0
imp 3022 191
= 304 511
imp 3024 89
all 3025
imp 3026 89
= 8 1626
imp 3028 89
all 3029
imp 3030 89
s 1626
+ 3032 1
= 3033 1350
imp 3034 89
all 3035
imp 3036 89
imp 3037 89
imp 3031 3038
imp 3039 89
imp 3040 89
imp 1379 3041
imp 3042 89
imp 3043 89
all 3044
imp 3045 89
imp 3027 3046
imp 1349 3047
imp 3048 89
imp 3023 3049
imp 3050 89
imp 3051 89
imp 1343 3052
imp 3053 89
imp 3054 194
all 3055
imp 3021 3056
imp 3057 89
imp 2891 3058
imp 3059 89
+ 1 395
= 5 3061
imp 3060 3062
imp 3020 3063
imp 2989 3064
imp 2988 3065
imp 2969 3066
all 3067
= 169 2073
imp 3069 89
all 3070
imp 3071 89
imp 3072 1365
all 3073
all 3074
* 3032 5
s 3076
= 2901 3077
imp 3078 89
all 3079
imp 3080 89
* 1 3077
+ 3082 511
= 17 3083
imp 3084 89
all 3085
imp 3086 89
imp 3087 89
imp 3081 3088
imp 3089 89
imp 3090 89
imp 3075 3091
imp 3092 89
imp 3093 89
imp 232 3094
imp 3095 89
imp 3096 89
all 3097
imp 3098 89
imp 3099 89
all 3100
imp 3101 89
+ 1626 1
+ 511 1626
* 3104 309
= 3103 3105
imp 3106 89
all 3107
imp 3108 89
+ 511 17
= 3110 2972
imp 3109 3111
+ 3105 1
= 3113 1626
imp 3114 89
all 3115
imp 3116 89
imp 3117 505
imp 3118 89
imp 3112 3119
imp 3120 89
imp 3022 89
= 511 0
imp 3123 191
= 304 1626
imp 3125 89
all 3126
imp 3127 89
= 8 2311
imp 3129 89
all 3130
imp 3131 89
s 2311
+ 3133 1
= 3134 1350
imp 3135 89
all 3136
imp 3137 89
imp 3138 89
imp 3132 3139
imp 3140 89
imp 3141 89
imp 1379 3142
imp 3143 89
imp 3144 89
all 3145
imp 3146 89
imp 3128 3147
imp 1349 3148
imp 3149 89
imp 3124 3150
imp 3151 89
imp 3152 89
imp 1343 3153
imp 3154 89
imp 3155 194
all 3156
imp 3122 3157
imp 3158 89
imp 3023 3159
imp 3160 89
+ 1 309
= 5 3162
imp 3161 3163
imp 1412 3164
imp 1338 3165
imp 3121 3166
imp 3102 3167
all 3168
all 3169
= 169 2152
imp 3171 89
all 3172
imp 3173 89
imp 3174 1365
all 3175
all 3176
* 3133 5
s 3178
= 2383 3179
imp 3180 89
all 3181
imp 3182 89
* 1 3179
+ 3184 395
= 17 3185
imp 3186 89
all 3187
imp 3188 89
imp 3189 89
imp 3183 3190
imp 3191 89
imp 3192 89
imp 3177 3193
imp 3194 89
imp 3195 89
imp 232 3196
imp 3197 89
imp 3198 89
all 3199
imp 3200 89
imp 3201 89
all 3202
imp 3203 89
+ 2311 1
+ 1626 2311
* 3206 127
= 3205 3207
imp 3208 89
all 3209
imp 3210 89
+ 1626 17
* 3104 112
= 3212 3213
imp 3211 3214
+ 3207 1
= 3216 2311
imp 3217 89
all 3218
imp 3219 89
imp 3220 505
imp 3221 89
imp 3215 3222
imp 3223 89
imp 3123 89
= 1626 0
imp 3226 191
= 304 2311
imp 3228 89
all 3229
imp 3230 89
= 8 2073
imp 3232 89
all 3233
imp 3234 89
s 2073
+ 3236 1
= 3237 1350
imp 3238 89
all 3239
imp 3240 89
imp 3241 89
imp 3235 3242
imp 3243 89
imp 3244 89
imp 1379 3245
imp 3246 89
imp 3247 89
all 3248
imp 3249 89
imp 3231 3250
imp 1349 3251
imp 3252 89
imp 3227 3253
imp 3254 89
imp 3255 89
imp 1343 3256
imp 3257 89
imp 3258 194
all 3259
imp 3225 3260
imp 3261 89
imp 3124 3262
imp 3263 89
+ 1 400
= 5 3265
imp 3264 3266
imp 1412 3267
imp 1338 3268
imp 3224 3269
imp 3204 3270
all 3271
all 3272
all 3273
+ 2073 1
+ 2311 2073
* 3276 127
= 3275 3277
imp 3278 89
all 3279
imp 3280 89
+ 2311 17
* 3206 112
= 3282 3283
imp 3281 3284
+ 3277 1
= 3286 2073
imp 3287 89
all 3288
imp 3289 89
imp 3290 505
imp 3291 89
imp 3285 3292
imp 3293 89
imp 3226 89
= 2311 0
imp 3296 191
= 304 2073
imp 3298 89
all 3299
imp 3300 89
= 8 2152
imp 3302 89
all 3303
imp 3304 89
s 2152
+ 3306 1
= 3307 1350
imp 3308 89
all 3309
imp 3310 89
imp 3311 89
imp 3305 3312
imp 3313 89
imp 3314 89
imp 1379 3315
imp 3316 89
imp 3317 89
all 3318
imp 3319 89
imp 3301 3320
imp 1349 3321
imp 3322 89
imp 3297 3323
imp 3324 89
imp 3325 89
imp 1343 3326
imp 3327 89
imp 3328 194
all 3329
imp 3295 3330
imp 3331 89
imp 3227 3332
imp 3333 89
imp 3334 2802
imp 1412 3335
imp 1338 3336
imp 3294 3337
imp 2749 3338
all 3339
all 3340
all 3341
all 3342
= 2750 51
imp 3344 89
all 3345
imp 3346 89
+ 2152 1
+ 395 2152
* 3349 127
= 3348 3350
imp 3351 89
all 3352
imp 3353 89
+ 2073 17
+ 252 2073
* 3356 112
= 3355 3357
imp 3354 3358
+ 3350 1
= 3360 2152
imp 3361 89
all 3362
imp 3363 89
imp 3364 505
imp 3365 89
imp 3359 3366
imp 3367 89
imp 3368 2805
imp 2749 3369
all 3370
all 3371
all 3372
all 3373
all 3374
imp 2146 3375
hyp
spec 2814 395 3377
spec 3376 252 3378
mp 3347 3379 3377
spec 3343 127 3380
spec 3274 112 3381
spec 3170 17 3382
spec 3068 5 3383
spec 2935 1 3384
mp 2749 3385 3377
mp 2770 3386 3377
= 563 2944
imp 3388 89
all 3389
imp 3390 89
+ 2949 127
= 17 3392
imp 3393 89
all 3394
imp 3395 89
imp 3396 89
imp 3391 3397
imp 3398 89
imp 3399 89
imp 2942 3400
imp 3401 89
imp 3402 89
imp 232 3403
imp 3404 89
imp 3405 89
all 3406
imp 3407 89
imp 3408 89
all 3409
imp 3410 89
* 2971 17
= 2970 3412
imp 3413 89
all 3414
imp 3415 89
* 2841 5
= 2142 3417
imp 3416 3418
+ 3412 1
= 3420 511
imp 3421 89
all 3422
imp 3423 89
imp 3424 191
imp 3425 89
imp 3419 3426
imp 3427 89
imp 3428 191
imp 3411 3429
all 3430
all 3431
imp 2976 2843
imp 2984 191
imp 3434 89
imp 3433 3435
imp 3436 89
+ 511 5
= 3438 2972
imp 3109 3439
imp 3117 393
imp 3441 89
imp 3440 3442
imp 3443 89
imp 3109 2973
imp 3117 191
imp 3446 89
imp 3445 3447
imp 3448 89
imp 3449 104
imp 3444 3450
* 3206 400
= 3205 3452
imp 3453 89
all 3454
imp 3455 89
+ 1626 5
= 3457 3105
imp 3456 3458
+ 3452 1
= 3460 2311
imp 3461 89
all 3462
imp 3463 89
imp 3464 393
imp 3465 89
imp 3459 3466
imp 3467 89
imp 3456 3106
imp 3464 191
imp 3470 89
imp 3469 3471
imp 3472 89
imp 3473 104
imp 3468 3474
all 3475
* 3276 511
= 113 3477
imp 3478 89
all 3479
imp 3480 89
= 18 3452
imp 3481 3482
+ 3477 1
= 3484 112
imp 3485 89
all 3486
imp 3487 89
imp 3488 393
imp 3489 89
imp 3483 3490
imp 3491 89
= 25 3452
imp 3481 3493
imp 3488 191
imp 3495 89
imp 3494 3496
imp 3497 89
imp 3498 104
imp 3492 3499
all 3500
all 3501
spec 2825 2842 3377
spec 3502 400 3503
spec 3476 1 3504
spec 3451 127 3505
= 3103 5
imp 3507 89
all 3508
imp 3509 89
= 3438 1
imp 3510 3511
imp 3031 393
imp 3513 89
imp 3512 3514
imp 3515 89
* 2971 1
= 3412 3517
= 1384 3077
imp 3519 89
all 3520
imp 3521 89
+ 3082 252
= 17 3523
imp 3524 89
all 3525
imp 3526 89
imp 3527 89
imp 3522 3528
imp 3529 89
imp 3530 89
imp 3075 3531
imp 3532 89
imp 3533 89
imp 232 3534
imp 3535 89
imp 3536 89
all 3537
imp 3538 89
imp 3539 89
all 3540
imp 3541 89
= 330 3077
imp 3543 89
all 3544
imp 3545 89
+ 3082 112
= 17 3547
imp 3548 89
all 3549
imp 3550 89
imp 3551 89
imp 3546 3552
imp 3553 89
imp 3554 89
imp 3075 3555
imp 3556 89
imp 3557 89
imp 232 3558
imp 3559 89
imp 3560 89
all 3561
imp 3562 89
imp 3563 89
all 3564
imp 3565 89
imp 3566 1934
imp 3542 3567
= 563 3179
imp 3569 89
all 3570
imp 3571 89
+ 3184 127
= 17 3573
imp 3574 89
all 3575
imp 3576 89
imp 3577 89
imp 3572 3578
imp 3579 89
imp 3580 89
imp 3177 3581
imp 3582 89
imp 3583 89
imp 232 3584
imp 3585 89
imp 3586 89
all 3587
imp 3588 89
imp 3589 89
all 3590
imp 3591 89
= 330 3179
imp 3593 89
all 3594
imp 3595 89
+ 3184 112
= 17 3597
imp 3598 89
all 3599
imp 3600 89
imp 3601 89
imp 3596 3602
imp 3603 89
imp 3604 89
imp 3177 3605
imp 3606 89
imp 3607 89
imp 232 3608
imp 3609 89
imp 3610 89
all 3611
imp 3612 89
imp 3613 89
all 3614
imp 3615 89
imp 3616 104
imp 3592 3617
all 3618
imp 2531 1481
imp 3620 89
imp 3621 89
imp 232 3622
imp 3623 89
imp 3624 89
all 3625
imp 3626 89
imp 3627 89
all 3628
imp 3629 89
imp 2542 104
imp 3630 3631
all 3632
all 3633
spec 1497 216 3377
spec 3634 395 3635
spec 3619 5 3636
spec 3568 252 3637
mp 3411 3638 3377
mp 2969 3639 3377
refl 3417
law 3641
subst 3518 5 252 3640 3642
subst 3516 3417 2842 3643 3377
mp 3437 3506 3644
mp 2988 3645 3377
subst 104 127 0 3377 3646
intro 3647
intro 3648
gen 3649
gen 3650
mp 3432 3377 3651
intro 3652
mp 1338 3387 3653
mp 1412 3654 3377
mp 2800 3655 3377
intro 3656
intro 3657
intro 3658
intro 3659
gen 3660
gen 3661
gen 3662
gen 3663
intro 3664
intro 3665
gen 3666
gen 3667
gen 3668
intro 3669
imp 132 89
= 18 25
+ 1 112
= 3673 13
imp 3674 1933
all 3675
spec 46 5 3377
spec 3676 1 3677
spec 44 17 3678
= 1425 1
= 1 135
mp 2816 3377 3377
intro 3682
intro 3683
mp 2819 3377 3684
intro 3685
dne 3686
imp 2256 89
all 3688
imp 3689 89
imp 3690 89
imp 3691 1383
spec 206 112 3377
spec 3692 17 3693
mp 3671 3694 3377
mp 1836 3687 3695
refl 25
law 3697
subst 3681 25 112 3696 3698
mp 1838 3377 3377
intro 3700
intro 3701
mp 1841 3377 3702
intro 3703
dne 3704
mp 1836 3705 3695
subst 3680 112 25 3699 3706
mp 3672 3679 3707
mp 104 3377 3708
intro 3709
= 1 5
mp 2817 3377 3377
intro 3712
intro 3713
mp 2819 3377 3714
intro 3715
dne 3716
mp 132 3717 3377
refl 1
law 3719
subst 3711 1 0 3718 3720
mp 1839 3377 3377
intro 3722
intro 3723
mp 1841 3377 3724
intro 3725
dne 3726
mp 132 3727 3377
subst 1934 0 1 3721 3728
mp 104 3377 3729
intro 3730
mp 3671 3710 3731
intro 3732
dne 3733
intro 3734
intro 3735
gen 3736
gen 3737
gen 3738
gen 3739
mp 2826 3670 3740
intro 3741
= 169 2900
imp 3743 89
all 3744
imp 3745 89
imp 3746 1365
all 3747
all 3748
s 2093
* 3750 5
s 3751
= 2383 3752
imp 3753 89
all 3754
imp 3755 89
* 1 3752
+ 3757 395
= 17 3758
imp 3759 89
all 3760
imp 3761 89
imp 3762 89
imp 3756 3763
imp 3764 89
imp 3765 89
imp 3749 3766
imp 3767 89
imp 3768 89
imp 232 3769
imp 3770 89
imp 3771 89
all 3772
imp 3773 89
imp 3774 89
all 3775
imp 3776 89
+ 1 420
= 5 3778
imp 2800 3779
imp 1412 3780
imp 1338 3781
imp 2770 3782
imp 3777 3783
all 3784
all 3785
all 3786
all 3787
imp 2811 3788
all 3789
imp 236 1365
all 3791
all 3792
= 2383 219
imp 3794 89
all 3795
imp 3796 89
+ 224 395
= 17 3798
imp 3799 89
all 3800
imp 3801 89
imp 3802 89
imp 3797 3803
imp 3804 89
imp 3805 89
imp 3793 3806
imp 3807 89
imp 3808 89
imp 232 3809
imp 3810 89
imp 3811 89
all 3812
imp 3813 89
imp 3814 89
all 3815
imp 3816 89
* 2758 127
= 2251 3818
imp 3819 89
all 3820
imp 3821 89
+ 252 17
+ 127 252
* 3824 112
= 3823 3825
imp 3822 3826
+ 3818 1
= 3828 395
imp 3829 89
all 3830
imp 3831 89
imp 3832 505
imp 3833 89
imp 3827 3834
imp 3835 89
imp 3014 194
all 3837
imp 2989 3838
imp 3839 89
imp 2860 3840
imp 3841 89
+ 1 0
= 5 3843
imp 3842 3844
imp 1412 3845
imp 1338 3846
imp 3836 3847
imp 3817 3848
all 3849
all 3850
all 3851
all 3852
ind 2811
+ 5 0
= 1 3855
add0 1
law 3857
refl 3843
law 3859
subst 3856 3843 1 3858 3860
imp 2279 505
imp 2794 2882
all 3863
imp 2772 3864
imp 3865 89
imp 3862 3866
imp 3867 89
imp 2800 1934
imp 3868 3869
imp 2922 1406
all 3871
imp 2889 3872
imp 3873 89
imp 2206 3874
imp 3875 89
imp 2928 104
imp 3876 3877
all 3878
spec 1423 127 3377
spec 3879 5 3880
spec 3870 1 3881
imp 191 505
= 330 1350
imp 3884 89
all 3885
imp 3886 89
imp 3887 89
imp 451 3888
imp 3889 89
imp 3890 89
imp 1379 3891
imp 3892 89
imp 3893 89
all 3894
imp 3895 89
imp 387 3896
imp 1349 3897
imp 3898 89
imp 394 3899
imp 3900 89
imp 3901 89
imp 1343 3902
imp 3903 89
imp 3904 2882
all 3905
imp 192 3906
imp 3907 89
imp 3883 3908
imp 3909 89
= 2251 2758
imp 3911 89
all 3912
imp 3913 89
= 3823 3824
imp 3914 3915
+ 2758 1
= 3917 395
imp 3918 89
all 3919
imp 3920 89
imp 3921 505
imp 3922 89
imp 3916 3923
imp 3924 89
= 2750 2751
imp 3926 89
all 3927
imp 3928 89
imp 3929 3911
+ 2751 1
= 3931 309
imp 3932 89
all 3933
imp 3934 89
imp 3935 191
imp 3936 89
imp 3930 3937
imp 3938 89
= 1 252
imp 3939 3940
+ 309 17
= 25 3942
imp 3943 89
all 3944
imp 3945 89
+ 395 5
= 8 3947
imp 3946 3948
+ 3942 1
= 3950 17
imp 3951 89
all 3952
imp 3953 89
imp 3954 191
imp 3955 89
imp 3949 3956
imp 3957 89
= 1 395
imp 3958 3959
all 3960
spec 1444 127 3377
spec 3961 252 3962
spec 3941 17 3963
= 2750 5
imp 3965 89
all 3966
imp 3967 89
+ 395 112
= 3969 1
imp 3968 3970
imp 2993 1344
imp 3972 89
imp 3971 3973
imp 3974 89
* 2758 1
= 3976 2758
= 1 127
imp 3793 343
imp 3979 89
imp 3980 89
imp 232 3981
imp 3982 89
imp 3983 89
all 3984
imp 3985 89
imp 3986 89
all 3987
imp 3988 89
imp 3989 721
spec 723 216 3377
spec 3990 112 3991
mp 3817 3992 3377
refl 112
law 3994
subst 3978 112 51 3993 3995
* 2758 51
= 3997 1
* 127 51
* 252 51
+ 3999 4000
* 395 51
+ 4000 4002
= 4003 1
+ 127 4000
+ 252 4002
= 4006 1619
spec 53 252 3377
refl 4005
law 4009
subst 4007 4000 252 4008 4010
+ 1 4002
= 4003 4012
spec 53 127 3377
refl 4001
law 4015
subst 4013 3999 127 4014 4016
subst 4004 4005 3824 4011 4017
* 252 1
* 395 1
+ 4019 4020
= 3976 4021
* 3947 1
+ 4020 59
= 4023 4024
all 4025
spec 80 127 3377
spec 4026 252 4027
spec 4022 51 4028
subst 3998 4001 3824 4018 4029
subst 3977 51 112 3996 4030
subst 3975 3825 3824 4031 3377
mp 3925 3964 4032
subst 3910 17 127 4033 3377
mp 3020 3882 4034
mp 3842 4035 3377
subst 1934 1 3843 3861 4036
intro 4037
intro 4038
intro 4039
intro 4040
intro 4041
gen 4042
gen 4043
gen 4044
gen 4045
mp 3853 3854 4046
= 330 2097
imp 4048 89
all 4049
imp 4050 89
+ 2102 112
= 17 4052
imp 4053 89
all 4054
imp 4055 89
imp 4056 89
imp 4051 4057
imp 4058 89
imp 4059 89
imp 2829 4060
imp 4061 89
imp 4062 89
imp 232 4063
imp 4064 89
imp 4065 89
all 4066
imp 4067 89
imp 4068 89
all 4069
imp 4070 89
imp 4071 89
all 4072
imp 1379 89
all 4074
imp 4075 89
spec 1449 216 3377
spec 4076 127 4077
+ 5 531
= 17 4079
imp 3428 89
all 4081
= 25 3213
imp 4083 89
all 4084
imp 4085 89
= 8 3412
imp 4086 4087
+ 3213 1
= 4089 17
imp 4090 89
all 4091
imp 4092 89
imp 4093 191
imp 4094 89
imp 4088 4095
imp 4096 89
imp 4097 89
all 4098
imp 4099 89
* 2751 1
spec 1459 4101 3377
spec 4100 309 4102
+ 17 748
= 112 4104
spec 1790 1 3377
+ 112 2093
= 127 4107
= 252 1
= 6 1
+ 112 309
s 4111
+ 127 400
s 4113
= 4114 1
+ 51 4111
+ 127 2095
= 1 4117
= 4117 1
+ 51 309
+ 112 4120
+ 127 304
+ 51 128
= 4122 4123
+ 252 8
+ 5 1619
= 4125 4126
all 4127
spec 34 112 3377
spec 4128 51 4129
spec 4124 309 4130
= 4117 128
= 2095 1
+ 309 51
= 2142 3265
spec 15 309 3377
spec 4135 51 4136
+ 400 51
= 1 4138
= 4138 1
+ 309 0
s 4141
+ 400 0
s 4143
= 4144 193
add0 309
law 4146
refl 4142
law 4148
subst 4145 4141 309 4147 4149
addS 309 0
law 4151
subst 4140 4142 2093 4150 4152
refl 4134
law 4154
subst 4139 4134 2093 4153 4155
subst 4133 4134 4120 4137 4156
refl 4107
law 4158
subst 4132 2093 4120 4157 4159
subst 4119 4121 4116 4131 4160
subst 4118 4107 4116 4161 4159
+ 4111 51
+ 4113 51
= 4164 1
+ 112 4134
+ 127 4138
= 4167 128
refl 4166
law 4169
subst 4168 4134 4120 4137 4170
+ 4113 1
+ 127 2142
= 4172 4173
+ 1037 1
= 4175 4125
all 4176
spec 23 112 3377
spec 4177 309 4178
spec 4174 51 4179
subst 4165 4166 4121 4171 4180
subst 4165 4121 4116 4131 4181
= 1 4164
+ 4111 0
s 4184
+ 4113 0
s 4186
= 4187 193
add0 4111
law 4189
refl 4185
law 4191
subst 4188 4184 4111 4190 4192
addS 4111 0
law 4194
subst 4165 4185 4112 4193 4195
refl 4163
law 4197
subst 4183 4163 4112 4196 4198
subst 4115 4163 4116 4182 4199
subst 4115 4116 4107 4162 4200
= 6 193
imp 3022 1344
= 127 193
imp 3155 4204
all 4205
imp 3122 4206
imp 4207 89
imp 4203 4208
imp 4209 89
= 3103 3213
imp 4211 89
all 4212
imp 4213 89
= 3438 3412
imp 4214 4215
= 4089 1626
imp 4217 89
all 4218
imp 4219 89
imp 4220 393
imp 4221 89
imp 4216 4222
imp 4223 89
v n14
= 169 4225
imp 4226 89
all 4227
imp 4228 89
imp 4229 1365
all 4230
all 4231
* 3236 5
s 4233
= 2094 4234
imp 4235 89
all 4236
imp 4237 89
* 1 4234
+ 4239 309
= 17 4240
imp 4241 89
all 4242
imp 4243 89
imp 4244 89
imp 4238 4245
imp 4246 89
imp 4247 89
imp 4232 4248
imp 4249 89
imp 4250 89
imp 232 4251
imp 4252 89
imp 4253 89
all 4254
imp 4255 89
imp 4256 89
all 4257
imp 4258 89
* 3276 252
= 3275 4260
imp 4261 89
all 4262
imp 4263 89
+ 2311 112
= 4265 3207
imp 4264 4266
+ 4260 1
= 4268 2073
imp 4269 89
all 4270
imp 4271 89
imp 4272 1344
imp 4273 89
imp 4267 4274
imp 4275 89
imp 2881 1406
all 4277
imp 2859 4278
imp 4279 89
imp 2437 4280
imp 4281 89
+ 1 511
= 5 4283
imp 3334 4284
imp 4282 4285
imp 2859 4286
imp 4276 4287
imp 4259 4288
all 4289
v n15
= 169 4291
imp 4292 89
all 4293
imp 4294 89
imp 4295 1365
all 4296
all 4297
* 3306 5
s 4299
= 2229 4300
imp 4301 89
all 4302
imp 4303 89
* 1 4300
+ 4305 400
= 17 4306
imp 4307 89
all 4308
imp 4309 89
imp 4310 89
imp 4304 4311
imp 4312 89
imp 4313 89
imp 4298 4314
imp 4315 89
imp 4316 89
imp 232 4317
imp 4318 89
imp 4319 89
all 4320
imp 4321 89
imp 4322 89
all 4323
imp 4324 89
+ 2073 2152
* 4326 395
= 3348 4327
imp 4328 89
all 4329
imp 4330 89
= 3355 4260
imp 4331 4332
+ 4327 1
= 4334 2152
imp 4335 89
all 4336
imp 4337 89
imp 4338 505
imp 4339 89
imp 4333 4340
imp 4341 89
imp 3296 89
= 2073 0
imp 4344 191
= 304 2152
imp 4346 89
all 4347
imp 4348 89
= 8 4225
imp 4350 89
all 4351
imp 4352 89
s 4225
+ 4354 1
= 4355 1350
imp 4356 89
all 4357
imp 4358 89
imp 4359 89
imp 4353 4360
imp 4361 89
imp 4362 89
imp 1379 4363
imp 4364 89
imp 4365 89
all 4366
imp 4367 89
imp 4349 4368
imp 1349 4369
imp 4370 89
imp 4345 4371
imp 4372 89
imp 4373 89
imp 1343 4374
imp 4375 89
imp 4376 194
all 4377
imp 4343 4378
imp 4379 89
imp 3297 4380
imp 4381 89
+ 1 1626
= 5 4383
imp 4382 4384
imp 1412 4385
imp 1338 4386
imp 4342 4387
imp 4325 4388
all 4389
all 4390
v n16
= 169 4392
imp 4393 89
all 4394
imp 4395 89
imp 4396 1365
all 4397
all 4398
* 4354 5
s 4400
= 2383 4401
imp 4402 89
all 4403
imp 4404 89
* 1 4401
+ 4406 395
= 17 4407
imp 4408 89
all 4409
imp 4410 89
imp 4411 89
imp 4405 4412
imp 4413 89
imp 4414 89
imp 4399 4415
imp 4416 89
imp 4417 89
imp 232 4418
imp 4419 89
imp 4420 89
all 4421
imp 4422 89
imp 4423 89
all 4424
imp 4425 89
+ 4225 1
+ 2152 4225
* 4428 127
= 4427 4429
imp 4430 89
all 4431
imp 4432 89
+ 2152 17
* 4326 112
= 4434 4435
imp 4433 4436
+ 4429 1
= 4438 4225
imp 4439 89
all 4440
imp 4441 89
imp 4442 505
imp 4443 89
imp 4437 4444
imp 4445 89
imp 4344 89
= 2152 0
imp 4448 191
= 304 4225
imp 4450 89
all 4451
imp 4452 89
= 8 4291
imp 4454 89
all 4455
imp 4456 89
s 4291
+ 4458 1
= 4459 1350
imp 4460 89
all 4461
imp 4462 89
imp 4463 89
imp 4457 4464
imp 4465 89
imp 4466 89
imp 1379 4467
imp 4468 89
imp 4469 89
all 4470
imp 4471 89
imp 4453 4472
imp 1349 4473
imp 4474 89
imp 4449 4475
imp 4476 89
imp 4477 89
imp 1343 4478
imp 4479 89
imp 4480 194
all 4481
imp 4447 4482
imp 4483 89
imp 4345 4484
imp 4485 89
+ 1 2311
= 5 4487
imp 4486 4488
imp 1412 4489
imp 1338 4490
imp 4446 4491
imp 4426 4492
all 4493
all 4494
all 4495
spec 4496 17 3377
spec 4391 5 4497
spec 4290 1 4498
spec 3271 112 4499
mp 3542 4500 3377
mp 4224 4501 3377
mp 1760 4502 3377
mp 1787 4503 3377
mp 4210 4504 3377
refl 193
law 4506
subst 4202 1 4111 4505 4507
subst 4110 4112 4107 4201 4508
+ 1799 511
= 4510 0
imp 4511 2123
imp 4511 89
+ 2519 1626
= 4514 0
imp 4515 191
+ 2523 2311
= 304 4517
imp 4518 89
all 4519
imp 4520 89
+ 2543 2073
= 8 4522
imp 4523 89
all 4524
imp 4525 89
s 4522
+ 4527 1
= 4528 1350
imp 4529 89
all 4530
imp 4531 89
imp 4532 89
imp 4526 4533
imp 4534 89
imp 4535 89
imp 1379 4536
imp 4537 89
imp 4538 89
all 4539
imp 4540 89
imp 4521 4541
imp 1349 4542
imp 4543 89
imp 4516 4544
imp 4545 89
imp 4546 89
imp 1343 4547
imp 4548 89
= 252 193
imp 4549 4550
all 4551
imp 4513 4552
imp 4553 89
imp 4512 4554
imp 4555 89
imp 4515 2279
imp 4515 89
= 4517 0
imp 4559 191
= 304 4522
imp 4561 89
all 4562
imp 4563 89
+ 2591 2152
= 8 4565
imp 4566 89
all 4567
imp 4568 89
s 4565
+ 4570 1
= 4571 1350
imp 4572 89
all 4573
imp 4574 89
imp 4575 89
imp 4569 4576
imp 4577 89
imp 4578 89
imp 1379 4579
imp 4580 89
imp 4581 89
all 4582
imp 4583 89
imp 4564 4584
imp 1349 4585
imp 4586 89
imp 4560 4587
imp 4588 89
imp 4589 89
imp 1343 4590
imp 4591 89
= 395 193
imp 4592 4593
all 4594
imp 4558 4595
imp 4596 89
imp 4557 4597
imp 4598 89
imp 1419 4550
imp 4599 4600
imp 4559 393
imp 4559 89
= 4522 0
imp 4604 191
= 304 4565
imp 4606 89
all 4607
imp 4608 89
* 216 395
+ 4610 4225
= 8 4611
imp 4612 89
all 4613
imp 4614 89
s 4611
+ 4616 1
= 4617 1350
imp 4618 89
all 4619
imp 4620 89
imp 4621 89
imp 4615 4622
imp 4623 89
imp 4624 89
imp 1379 4625
imp 4626 89
imp 4627 89
all 4628
imp 4629 89
imp 4609 4630
imp 1349 4631
imp 4632 89
imp 4605 4633
imp 4634 89
imp 4635 89
imp 1343 4636
imp 4637 89
imp 4638 1406
all 4639
imp 4603 4640
imp 4641 89
imp 4602 4642
imp 4643 89
imp 2881 194
all 4645
imp 2859 4646
imp 4647 89
imp 1345 4648
imp 4649 89
imp 4650 194
imp 4644 4651
all 4652
= 3103 51
imp 4654 89
all 4655
imp 4656 89
= 3205 51
imp 4658 89
all 4659
imp 4660 89
+ 2580 1626
= 4662 0
imp 4663 89
+ 2519 2073
= 4665 0
imp 4666 393
imp 4666 89
+ 2523 2152
= 4669 0
imp 4670 191
+ 2543 4225
= 304 4672
imp 4673 89
all 4674
imp 4675 89
+ 2591 4291
= 8 4677
imp 4678 89
all 4679
imp 4680 89
s 4677
+ 4682 1
= 4683 1350
imp 4684 89
all 4685
imp 4686 89
imp 4687 89
imp 4681 4688
imp 4689 89
imp 4690 89
imp 1379 4691
imp 4692 89
imp 4693 89
all 4694
imp 4695 89
imp 4676 4696
imp 1349 4697
imp 4698 89
imp 4671 4699
imp 4700 89
imp 4701 89
imp 1343 4702
imp 4703 89
imp 4704 1406
all 4705
imp 4668 4706
imp 4707 89
imp 4667 4708
imp 4709 89
imp 4710 2626
all 4711
all 4712
imp 4664 4713
imp 4661 4714
spec 2632 511 3377
spec 4715 5 4716
mp 4657 4717 3377
= 395 1
+ 4514 1
= 4720 395
imp 4721 89
all 4722
imp 4723 89
= 2251 4514
imp 4725 89
all 4726
imp 4727 89
imp 2993 4719
imp 3968 4729
spec 214 252 3377
spec 4730 4510 4731
+ 395 1626
+ 4733 1
+ 4514 1626
= 4734 4735
imp 4736 89
all 4737
imp 4738 89
+ 309 5
+ 4740 1
+ 4517 5
= 4741 4742
imp 4743 89
all 4744
imp 4745 89
= 2750 4517
imp 4747 89
all 4748
imp 4749 89
imp 4746 4750
+ 400 5
+ 4752 1
= 4753 18
imp 4754 89
all 4755
imp 4756 89
= 2142 17
imp 4758 89
all 4759
imp 4760 89
imp 4757 4761
all 4762
spec 166 252 3377
spec 4763 4510 4764
spec 4751 511 4765
+ 252 511
+ 4510 511
= 4767 4768
= 4733 1
+ 309 2311
+ 4771 1
= 4772 5
imp 4773 89
all 4774
imp 4775 89
imp 4770 4776
spec 110 4767 3377
spec 4777 4768 4778
+ 511 252
+ 1626 395
= 4781 1
+ 511 4510
+ 1626 4514
= 4784 1
+ 511 511
+ 5 4786
+ 5 4787
= 1 4735
= 4735 1
+ 5 511
+ 5 4791
+ 4792 511
+ 17 1626
+ 17 4794
+ 4795 1626
= 4796 1
+ 4791 511
+ 5 4798
+ 4794 1626
+ 17 4800
= 4801 25
+ 4794 1
+ 17 3103
= 4803 4804
+ 112 8
= 159 4806
all 4807
spec 23 5 3377
spec 4808 511 4809
spec 4805 511 4810
refl 4799
law 4812
subst 4802 4798 4787 4811 4813
+ 4795 1
+ 17 4803
= 4815 4816
spec 4808 4791 4809
spec 4817 511 4818
subst 4797 4799 4788 4814 4819
= 4735 4383
= 4514 1
+ 5 5
+ 4823 511
+ 17 17
+ 4825 1
+ 17 25
= 4826 4827
spec 4808 5 4809
spec 4828 511 4829
= 4514 4383
= 2519 1
+ 51 51
* 4833 5
* 4833 17
= 4835 1
+ 218 218
* 51 17
+ 4838 4838
= 4839 1
+ 5 218
+ 17 4838
= 4842 25
spec 56 5 3377
refl 4841
law 4845
subst 4843 218 5 4844 4846
+ 1 4838
= 4839 4848
refl 4837
law 4850
subst 4849 218 5 4844 4851
subst 4840 4841 4823 4847 4852
* 4833 1
+ 55 55
= 4854 4855
+ 51 5
* 4857 1
+ 55 59
= 4858 4859
all 4860
spec 80 51 3377
spec 4861 51 4862
spec 4856 5 4863
subst 4836 4837 4823 4853 4864
* 1 17
= 2519 4866
= 1 4833
= 4833 1
+ 51 0
s 4870
= 4871 193
add0 51
law 4873
refl 4871
law 4875
subst 4872 4870 51 4874 4876
addS 51 0
law 4878
subst 4869 4871 216 4877 4879
refl 4833
law 4881
subst 4868 4833 216 4880 4882
refl 1799
law 4884
subst 4867 216 4833 4883 4885
subst 4832 4834 4823 4865 4886
refl 4510
law 4888
subst 4831 1799 4823 4887 4889
subst 4822 4824 4792 4830 4890
refl 4768
law 4892
subst 4821 4510 4792 4891 4893
subst 4790 4793 4788 4820 4894
subst 4789 4768 4788 4895 4893
+ 511 4792
+ 1626 4795
= 4898 1
+ 511 4791
+ 5 4900
+ 1626 4794
+ 17 4902
= 4903 25
+ 1626 25
= 4905 4804
+ 2311 8
+ 5 3205
= 4907 4908
all 4909
spec 34 511 3377
spec 4910 5 4911
spec 4906 511 4912
refl 4901
law 4914
subst 4904 4900 4787 4913 4915
spec 4906 4791 4912
subst 4899 4901 4788 4916 4917
= 4784 3103
refl 4783
law 4920
subst 4919 4510 4792 4891 4921
subst 4785 4897 4788 4918 4922
subst 4785 4788 4768 4896 4923
= 3105 1
* 17 216
* 2971 4926
* 112 216
* 3104 4928
= 4929 1
* 3412 216
* 3213 216
= 4932 1
* 3438 216
* 3212 216
= 4935 1
= 1 4784
subst 4937 4783 4788 4923 4921
* 4791 4833
* 4794 4833
= 4940 1
+ 4823 4786
spec 4828 4786 4829
* 5 4833
* 511 4833
+ 4944 4945
* 17 4833
* 1626 4833
+ 4947 4948
= 4949 1
+ 4823 4945
+ 4825 4948
= 4952 4826
= 4948 1
* 511 51
+ 4955 4955
* 1626 51
+ 4957 4957
= 4958 1
+ 511 4955
+ 1626 4957
= 4961 3103
spec 53 511 3377
refl 4960
law 4964
subst 4962 4955 511 4963 4965
+ 1 4957
= 4958 4967
refl 4956
law 4969
subst 4968 4955 511 4963 4970
subst 4959 4960 4786 4966 4971
* 1626 304
* 1626 1
+ 4957 4974
= 4973 4975
* 2311 8
* 2311 5
* 2311 1
+ 4978 4979
= 4977 4980
all 4981
spec 74 511 3377
spec 4982 51 4983
spec 4976 51 4984
subst 4954 4956 4786 4972 4985
refl 4951
law 4987
subst 4953 4945 4786 4986 4988
+ 1 4948
= 4949 4990
= 4947 1
* 5 51
+ 4993 4993
* 17 51
+ 4995 4995
= 4996 1
+ 5 4993
+ 17 4995
= 4999 25
spec 53 5 3377
refl 4998
law 5002
subst 5000 4993 5 5001 5003
+ 1 4995
= 4996 5005
refl 4994
law 5007
subst 5006 4993 5 5001 5008
subst 4997 4998 4823 5004 5009
* 17 304
+ 4995 70
= 5011 5012
* 112 8
+ 148 882
= 5014 5015
all 5016
spec 74 5 3377
spec 5017 51 5018
spec 5013 51 5019
subst 4992 4994 4823 5010 5020
refl 4946
law 5022
subst 4991 4944 4823 5021 5023
subst 4950 4951 4942 4989 5024
* 4794 1
+ 70 4974
= 5026 5027
* 135 1
+ 882 59
= 5029 5030
all 5031
spec 80 5 3377
spec 5032 511 5033
spec 5028 4833 5034
subst 4941 4946 4942 5025 5035
subst 4941 4942 4788 4943 5036
* 4791 216
* 4794 216
= 5039 5026
refl 5038
law 5041
subst 5040 216 4833 4883 5042
* 1 216
= 4935 5044
= 3103 4383
spec 15 511 3377
spec 5046 5 5047
refl 4934
law 5049
subst 5045 3438 4791 5048 5050
subst 4936 5038 4939 5043 5051
subst 4936 4939 4788 5037 5052
subst 4936 4788 4783 4938 5053
= 4932 5044
= 1 3212
imp 3211 4211
imp 3220 191
imp 5058 89
imp 5057 5059
imp 5060 89
imp 5061 5057
= 25 4260
imp 5063 89
all 5064
imp 5065 89
= 8 3207
imp 5066 5067
= 4268 17
imp 5069 89
all 5070
imp 5071 89
imp 5072 191
imp 5073 89
imp 5068 5074
imp 5075 89
imp 5076 5068
all 5077
spec 2636 3412 3377
spec 5078 511 5079
spec 5062 5 5080
mp 4224 5081 3377
+ 3104 1
= 5083 3213
imp 5084 89
all 5085
imp 5086 89
= 3103 3104
imp 5088 89
all 5089
imp 5090 89
= 3205 3206
imp 5092 89
all 5093
imp 5094 89
+ 3206 1
= 5096 5
imp 5097 89
all 5098
imp 5099 89
= 3205 5
imp 5101 89
all 5102
imp 5103 89
imp 5100 5104
imp 5095 5105
= 3275 17
imp 5107 89
all 5108
imp 5109 89
= 3275 5
imp 5111 89
all 5112
imp 5113 89
imp 108 5114
imp 5110 5115
all 5116
spec 125 511 3377
spec 5117 2971 5118
spec 5106 3412 5119
+ 0 1626
+ 5121 1
= 5122 3104
imp 5123 89
all 5124
imp 5125 89
= 3103 5121
imp 5127 89
all 5128
imp 5129 89
+ 0 2311
= 3205 5131
imp 5132 89
all 5133
imp 5134 89
+ 5131 1
= 5136 5
imp 5137 89
all 5138
imp 5139 89
imp 5140 5104
imp 5135 5141
+ 0 511
spec 5117 5143 5118
spec 5142 2971 5144
= 511 5143
= 1626 1
imp 5147 5104
spec 110 511 3377
spec 5148 5143 5149
= 1 5121
spec 3 511 3377
refl 5143
law 5153
subst 5151 5143 511 5152 5154
mp 5146 5150 5155
mp 5130 5145 5156
= 5083 3104
imp 5158 89
all 5159
imp 5160 89
= 5136 3206
imp 5162 89
all 5163
imp 5164 89
imp 5100 5140
imp 5165 5166
+ 0 2073
+ 5168 1
= 5169 17
imp 5170 89
all 5171
imp 5172 89
= 5169 5
imp 5174 89
all 5175
imp 5176 89
imp 108 5177
imp 5173 5178
all 5179
spec 125 5143 3377
spec 5180 2971 5181
spec 5167 2971 5182
= 3103 1626
imp 5184 89
all 5185
imp 5186 89
= 2 511
imp 5188 89
all 5189
imp 5190 89
= 2 1626
imp 5192 89
all 5193
imp 5194 89
= 5136 3457
imp 5196 89
all 5197
imp 5198 89
imp 5104 5199
imp 5195 5200
= 2 2311
imp 5202 89
all 5203
imp 5204 89
+ 0 17
+ 5206 1
+ 2311 5
= 5207 5208
imp 5209 89
all 5210
imp 5211 89
imp 108 5212
imp 5205 5213
all 5214
= 2 112
imp 5216 89
all 5217
imp 5218 89
= 5207 135
imp 5220 89
all 5221
imp 5222 89
imp 108 5223
imp 5219 5224
all 5225
all 5226
spec 144 0 3377
spec 5227 400 5228
spec 5215 511 5229
spec 5201 511 5230
spec 97 400 3377
mp 5191 5231 5232
spec 92 511 3377
mp 5187 5233 5234
mp 5126 5183 5235
= 2971 2971
= 3104 1
imp 5238 5100
spec 110 2971 3377
spec 5239 2971 5240
refl 2971
law 5242
mp 5237 5241 5243
mp 5161 5236 5244
mp 5126 5157 5245
mp 5091 5120 5246
* 3104 51
+ 5248 1
= 5249 3213
imp 5250 89
all 5251
imp 5252 89
= 5083 5248
imp 5254 89
all 5255
imp 5256 89
* 3206 51
= 5096 5258
imp 5259 89
all 5260
imp 5261 89
+ 5258 1
= 5263 5
imp 5264 89
all 5265
imp 5266 89
imp 5267 5100
imp 5262 5268
+ 3276 1
= 5270 17
imp 5271 89
all 5272
imp 5273 89
= 5270 5
imp 5275 89
all 5276
imp 5277 89
imp 108 5278
imp 5274 5279
all 5280
* 2971 51
spec 125 2971 3377
spec 5281 5282 5283
spec 5269 3412 5284
= 2971 5282
spec 5239 5282 5240
= 1 5248
= 5248 1
* 400 51
+ 5290 4955
+ 4955 4957
= 5292 1
+ 400 4955
+ 511 4957
= 5295 2970
refl 5294
law 5297
subst 5296 4955 511 4963 5298
= 5292 4967
spec 53 400 3377
refl 5291
law 5302
subst 5300 5290 400 5301 5303
subst 5293 5294 2971 5299 5304
* 3104 1
* 511 1
+ 5307 4974
= 5306 5308
* 3457 1
+ 4974 59
= 5310 5311
all 5312
spec 80 400 3377
spec 5313 511 5314
spec 5309 51 5315
subst 5289 5291 2971 5305 5316
refl 5282
law 5318
subst 5288 5282 2971 5317 5319
mp 5286 5287 5320
mp 5257 5285 5321
= 4089 3213
imp 5323 89
all 5324
imp 5325 89
= 5263 3207
imp 5327 89
all 5328
imp 5329 89
= 3216 5
imp 5331 89
all 5332
imp 5333 89
imp 5334 5267
imp 5330 5335
* 3276 51
+ 5337 1
= 5338 17
imp 5339 89
all 5340
imp 5341 89
= 5338 5
imp 5343 89
all 5344
imp 5345 89
imp 108 5346
imp 5342 5347
all 5348
spec 125 5282 3377
spec 5349 3412 5350
spec 5336 3412 5351
= 5096 3206
imp 5353 89
all 5354
imp 5355 89
* 3206 5
= 5263 5357
imp 5358 89
all 5359
imp 5360 89
imp 308 5361
imp 5356 5362
= 5270 3276
imp 5364 89
all 5365
imp 5366 89
* 3276 17
+ 5368 1
* 3276 5
= 5369 5370
imp 5371 89
all 5372
imp 5373 89
imp 108 5374
imp 5367 5375
all 5376
+ 4326 1
= 5378 112
imp 5379 89
all 5380
imp 5381 89
* 4326 17
+ 5383 1
= 5384 148
imp 5385 89
all 5386
imp 5387 89
imp 108 5388
imp 5382 5389
all 5390
all 5391
spec 157 2971 3377
spec 5392 2971 5393
spec 5377 51 5394
spec 5363 17 5395
spec 92 2971 3377
mp 5161 5396 5397
imp 3616 308
imp 1379 308
all 5400
= 304 216
imp 5402 89
all 5403
imp 5404 89
spec 835 216 3377
spec 483 51 3377
mp 5405 5406 5407
spec 5401 309 5408
spec 5399 17 5409
mp 3542 5410 3377
mp 499 5398 5411
mp 5253 5352 5412
= 3412 3412
= 3213 1
imp 5415 5334
spec 110 3412 3377
spec 5416 3412 5417
refl 3412
law 5419
mp 5414 5418 5420
mp 5326 5413 5421
mp 5253 5322 5422
mp 5087 5247 5423
mp 4214 5082 5424
refl 3438
law 5426
subst 5056 3438 3412 5425 5427
refl 4931
law 5429
subst 5055 3412 3438 5428 5430
subst 4933 4934 4783 5054 5431
* 17 400
* 17 511
+ 5434 5434
+ 5433 5435
+ 5433 5436
= 1 4932
+ 5433 5434
* 5439 4833
* 112 511
* 112 1626
+ 5441 5442
* 5443 4833
= 5444 1
+ 5433 5433
+ 5446 5435
+ 5441 5441
+ 5448 1
+ 5441 1
+ 5441 5450
= 5449 5451
* 127 1626
+ 5453 5
+ 5454 1
+ 5453 8
= 5455 5456
all 5457
spec 23 5433 3377
spec 5458 5433 5459
spec 5452 5435 5460
* 5433 4833
* 5434 4833
+ 5462 5463
* 5441 4833
* 5442 4833
+ 5465 5466
= 5467 1
+ 5446 5463
+ 5448 5466
= 5470 5449
= 5466 1
* 5434 51
+ 5473 5473
* 5442 51
+ 5475 5475
= 5476 1
+ 5434 5473
+ 5442 5475
+ 5442 1
= 5479 5480
spec 53 5434 3377
refl 5478
law 5483
subst 5481 5473 5434 5482 5484
+ 1 5475
= 5476 5486
refl 5474
law 5488
subst 5487 5473 5434 5482 5489
subst 5477 5478 5435 5485 5490
* 5442 304
* 5442 1
+ 5475 5493
= 5492 5494
* 127 2311
* 5496 8
* 5496 5
* 5496 1
+ 5498 5499
= 5497 5500
all 5501
spec 74 5434 3377
spec 5502 51 5503
spec 5495 51 5504
subst 5472 5474 5435 5491 5505
refl 5469
law 5507
subst 5471 5463 5435 5506 5508
+ 1 5466
= 5467 5510
= 5465 1
* 5433 51
+ 5513 5513
* 5441 51
+ 5515 5515
= 5516 1
+ 5433 5513
+ 5441 5515
= 5519 5450
spec 53 5433 3377
refl 5518
law 5522
subst 5520 5513 5433 5521 5523
+ 1 5515
= 5516 5525
refl 5514
law 5527
subst 5526 5513 5433 5521 5528
subst 5517 5518 5446 5524 5529
* 5441 304
* 5441 1
+ 5515 5532
= 5531 5533
* 5453 8
* 5453 5
* 5453 1
+ 5536 5537
= 5535 5538
all 5539
spec 74 5433 3377
spec 5540 51 5541
spec 5534 51 5542
subst 5512 5514 5446 5530 5543
refl 5464
law 5545
subst 5511 5462 5446 5544 5546
subst 5468 5469 5447 5509 5547
* 5443 1
+ 5532 5493
= 5549 5550
* 5454 1
+ 5537 59
= 5552 5553
all 5554
spec 80 5433 3377
spec 5555 5434 5556
spec 5551 4833 5557
subst 5445 5464 5447 5548 5558
subst 5445 5447 5437 5461 5559
* 5439 216
* 5443 216
= 5562 5549
refl 5561
law 5564
subst 5563 216 4833 4883 5565
* 400 17
* 511 17
+ 5567 5568
* 511 112
* 1626 112
+ 5570 5571
= 5572 1
+ 5433 5568
+ 5441 5571
= 5575 5450
* 1 1626
= 4974 5577
spec 66 511 3377
spec 5578 17 5579
refl 5574
law 5581
subst 5576 5568 5434 5580 5582
+ 1 5571
= 5572 5584
* 1 511
= 5307 5586
spec 66 400 3377
spec 5587 17 5588
refl 5569
law 5590
subst 5585 5567 5433 5589 5591
subst 5573 5574 5439 5583 5592
spec 5309 17 5315
subst 5415 5569 5439 5593 5594
subst 5055 3412 5439 5595 5430
subst 4933 5561 5440 5566 5596
subst 4933 5440 5437 5560 5597
subst 5438 4931 5437 5598 5430
* 2971 4825
+ 112 112
* 3104 5601
= 5602 1
* 400 4825
* 511 4825
+ 5604 5605
* 511 5601
* 1626 5601
+ 5607 5608
= 5609 1
+ 5446 5605
+ 5448 5608
= 5612 5449
= 5608 1
+ 5568 5568
+ 5571 5571
= 5616 1
+ 5434 5568
+ 5442 5571
= 5619 5480
refl 5618
law 5621
subst 5620 5568 5434 5580 5622
= 5616 5584
refl 5615
law 5625
subst 5624 5568 5434 5580 5626
subst 5617 5618 5435 5623 5627
* 1626 113
+ 5571 4974
= 5629 5630
spec 4982 17 4983
spec 5631 17 5632
subst 5614 5615 5435 5628 5633
refl 5611
law 5635
subst 5613 5605 5435 5634 5636
+ 1 5608
= 5609 5638
= 5607 1
+ 5567 5567
+ 5570 5570
= 5642 1
+ 5433 5567
+ 5441 5570
= 5645 5450
refl 5644
law 5647
subst 5646 5567 5433 5589 5648
+ 1 5570
= 5642 5650
refl 5641
law 5652
subst 5651 5567 5433 5589 5653
subst 5643 5644 5446 5649 5654
* 511 113
+ 5570 5307
= 5656 5657
* 1626 8
* 1626 5
+ 5660 4974
= 5659 5661
all 5662
spec 74 400 3377
spec 5663 17 5664
spec 5658 17 5665
subst 5640 5641 5446 5655 5666
refl 5606
law 5668
subst 5639 5604 5446 5667 5669
subst 5610 5611 5447 5637 5670
spec 5309 4825 5315
subst 5603 5606 5447 5671 5672
subst 5603 5447 5437 5461 5673
= 4929 5306
= 4928 1
* 112 4833
= 5677 1
* 112 51
+ 5679 5679
= 5680 1
+ 112 5679
= 5682 113
spec 53 17 3377
refl 4999
law 5685
subst 5683 4995 17 5684 5686
+ 1 5679
= 5680 5688
refl 4996
law 5690
subst 5689 4995 17 5684 5691
subst 5681 4999 4825 5687 5692
* 112 304
+ 5679 882
= 5694 5695
* 127 8
* 127 1
+ 1927 5698
= 5697 5699
all 5700
spec 74 17 3377
spec 5701 51 5702
spec 5696 51 5703
subst 5678 4996 4825 5693 5704
= 4928 882
refl 4926
law 5707
subst 5706 216 4833 4883 5708
subst 5676 4947 4825 5705 5709
refl 4927
law 5711
subst 5675 4926 4825 5710 5712
subst 4930 5600 5437 5674 5713
subst 4930 5437 4931 5599 5714
subst 4930 4931 4783 5432 5715
= 3105 5306
= 169 3236
imp 5718 89
all 5719
imp 5720 89
imp 5721 1365
all 5722
all 5723
s 3032
* 5725 5
s 5726
= 2901 5727
imp 5728 89
all 5729
imp 5730 89
* 1 5727
+ 5732 511
= 17 5733
imp 5734 89
all 5735
imp 5736 89
imp 5737 89
imp 5731 5738
imp 5739 89
imp 5740 89
imp 5724 5741
imp 5742 89
imp 5743 89
imp 232 5744
imp 5745 89
imp 5746 89
all 5747
imp 5748 89
imp 5749 89
all 5750
imp 5751 89
= 169 3306
imp 5753 89
all 5754
imp 5755 89
imp 5756 1365
all 5757
all 5758
s 3133
* 5760 5
s 5761
= 330 5762
imp 5763 89
all 5764
imp 5765 89
* 1 5762
+ 5767 112
= 17 5768
imp 5769 89
all 5770
imp 5771 89
imp 5772 89
imp 5766 5773
imp 5774 89
imp 5775 89
imp 5759 5776
imp 5777 89
imp 5778 89
imp 232 5779
imp 5780 89
imp 5781 89
all 5782
imp 5783 89
imp 5784 89
all 5785
imp 5786 89
= 1 4928
imp 5787 5788
imp 3204 5789
= 563 4234
imp 5791 89
all 5792
imp 5793 89
+ 4239 127
= 17 5795
imp 5796 89
all 5797
imp 5798 89
imp 5799 89
imp 5794 5800
imp 5801 89
imp 5802 89
imp 4232 5803
imp 5804 89
imp 5805 89
imp 232 5806
imp 5807 89
imp 5808 89
all 5809
imp 5810 89
imp 5811 89
all 5812
imp 5813 89
= 169 4354
imp 5815 89
all 5816
imp 5817 89
imp 5818 1365
all 5819
all 5820
s 3236
* 5822 5
s 5823
= 330 5824
imp 5825 89
all 5826
imp 5827 89
* 1 5824
+ 5829 112
= 17 5830
imp 5831 89
all 5832
imp 5833 89
imp 5834 89
imp 5828 5835
imp 5836 89
imp 5837 89
imp 5821 5838
imp 5839 89
imp 5840 89
imp 232 5841
imp 5842 89
imp 5843 89
all 5844
imp 5845 89
imp 5846 89
all 5847
imp 5848 89
= 1 1350
imp 5849 5850
imp 5814 5851
all 5852
imp 2641 1365
all 5854
all 5855
imp 5856 2661
imp 5857 89
imp 5858 89
imp 232 5859
imp 5860 89
imp 5861 89
all 5862
imp 5863 89
imp 5864 89
all 5865
imp 5866 89
imp 5867 5850
imp 3630 5868
all 5869
all 5870
spec 2678 216 3377
spec 5871 309 5872
spec 5853 17 5873
spec 5790 395 5874
mp 3542 5875 3377
mp 5752 5876 3377
refl 2972
law 5878
subst 5717 395 4926 5877 5879
subst 4925 4927 4783 5716 5880
= 4780 2972
imp 3109 5882
imp 3117 2279
imp 5884 89
imp 5883 5885
imp 5886 89
imp 3473 3469
= 25 3477
imp 5889 89
all 5890
imp 5891 89
= 8 3452
imp 5892 5893
= 3484 17
imp 5895 89
all 5896
imp 5897 89
imp 5898 191
imp 5899 89
imp 5894 5900
imp 5901 89
imp 5902 5894
all 5903
spec 2636 2972 3377
spec 5904 511 5905
spec 5888 252 5906
mp 5887 5907 3377
= 5083 3105
imp 5909 89
all 5910
imp 5911 89
spec 5106 2972 5119
mp 5091 5913 5246
= 5249 3105
imp 5915 89
all 5916
imp 5917 89
spec 5269 2972 5284
mp 5257 5919 5321
= 3113 3105
imp 5921 89
all 5922
imp 5923 89
= 5263 3452
imp 5925 89
all 5926
imp 5927 89
= 3460 5
imp 5929 89
all 5930
imp 5931 89
imp 5932 5267
imp 5928 5933
spec 5349 2972 5350
spec 5934 2972 5935
spec 5363 395 5395
mp 5161 5937 5397
imp 5787 308
spec 5401 2093 5408
spec 5939 395 5940
mp 5752 5941 3377
mp 2210 5938 5942
mp 5918 5936 5943
= 2972 2972
imp 4925 5932
spec 110 2972 3377
spec 5946 2972 5947
mp 5945 5948 5879
mp 5924 5944 5949
mp 5918 5920 5950
mp 5912 5914 5951
mp 3109 5908 5952
subst 4782 2972 4783 5881 5953
subst 4782 4783 4768 4924 5954
= 1 4781
spec 5046 252 5047
refl 4780
law 5958
subst 5956 4780 4767 5957 5959
subst 4770 4780 4768 5955 5960
mp 4769 4779 5961
mp 4739 4766 5962
mp 4728 4732 5963
+ 4735 1
= 5965 4733
imp 5966 89
all 5967
imp 5968 89
+ 4742 1
= 5970 4740
imp 5971 89
all 5972
imp 5973 89
+ 4517 1
= 5975 309
imp 5976 89
all 5977
imp 5978 89
imp 5974 5979
+ 4522 5
+ 5981 1
= 5982 18
imp 5983 89
all 5984
imp 5985 89
+ 4522 1
= 5987 17
imp 5988 89
all 5989
imp 5990 89
imp 5986 5991
all 5992
spec 166 4510 3377
spec 5993 252 5994
spec 5980 511 5995
= 4768 4767
+ 4517 2311
+ 5998 1
= 5999 5
imp 6000 89
all 6001
imp 6002 89
imp 4790 6003
spec 110 4768 3377
spec 6004 4767 6005
subst 5956 4780 4783 5954 5959
subst 4785 4780 4767 5957 6007
subst 4790 4788 4783 4938 4895
subst 4790 4783 4767 6008 6009
mp 5997 6006 6010
mp 5969 5996 6011
mp 4724 5964 6012
subst 4719 4510 0 3377 6013
mp 2279 3377 6014
intro 6015
mp 4513 4718 6016
spec 4653 127 6017
spec 4601 1 6018
imp 191 2279
imp 3904 4593
all 6021
imp 192 6022
imp 6023 89
imp 6020 6024
imp 6025 89
subst 6026 252 4510 6013 3377
mp 4556 6019 6027
mp 1787 6028 3377
subst 4109 193 4107 4509 6029
mp 4108 3377 6030
intro 6031
+ 1 2095
= 51 6033
mp 4203 3377 3377
intro 6035
intro 6036
mp 4209 3377 6037
intro 6038
dne 6039
mp 3022 6040 3377
subst 3978 112 0 6041 3995
+ 0 193
= 51 6043
= 1 400
spec 181 51 3377
imp 1117 1253
imp 495 6047
imp 108 1253
imp 303 6049
all 6050
spec 125 216 3377
spec 6051 17 6052
spec 6048 51 6053
imp 1795 1365
all 6055
all 6056
s 216
+ 6058 1
= 6059 1800
imp 6060 89
all 6061
imp 6062 89
+ 1805 216
= 17 6064
imp 6065 89
all 6066
imp 6067 89
imp 6068 89
imp 6063 6069
imp 6070 89
imp 6071 89
imp 6057 6072
imp 6073 89
imp 6074 89
imp 232 6075
imp 6076 89
imp 6077 89
all 6078
imp 6079 89
imp 6080 89
all 6081
imp 6082 89
imp 3616 1253
imp 6083 6084
imp 3027 6085
imp 5405 6086
= 563 1800
imp 6088 89
all 6089
imp 6090 89
+ 1805 127
= 17 6092
imp 6093 89
all 6094
imp 6095 89
imp 6096 89
imp 6091 6097
imp 6098 89
imp 6099 89
imp 6057 6100
imp 6101 89
imp 6102 89
imp 232 6103
imp 6104 89
imp 6105 89
all 6106
imp 6107 89
imp 6108 89
all 6109
imp 6110 89
= 330 4234
imp 6112 89
all 6113
imp 6114 89
+ 4239 112
= 17 6116
imp 6117 89
all 6118
imp 6119 89
imp 6120 89
imp 6115 6121
imp 6122 89
imp 6123 89
imp 4232 6124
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
imp 6135 108
imp 6111 6136
imp 3128 6137
imp 5405 6138
all 6139
imp 2542 108
imp 6111 6141
imp 499 6142
imp 5405 6143
all 6144
all 6145
imp 1563 1365
all 6147
all 6148
imp 6149 1582
imp 6150 89
imp 6151 89
imp 232 6152
imp 6153 89
imp 6154 89
all 6155
imp 6156 89
imp 6157 89
all 6158
imp 6159 89
imp 6160 6141
imp 132 6161
imp 5405 6162
all 6163
all 6164
all 6165
spec 1613 216 3377
spec 6166 51 6167
spec 6146 309 6168
spec 6140 216 6169
spec 6087 17 6170
mp 5405 6171 5407
= 0 309
imp 6173 89
= 2 400
imp 6175 89
all 6176
imp 6177 89
= 0 1
imp 6179 89
imp 6180 308
imp 97 6181
spec 210 0 3377
spec 6182 309 6183
spec 97 309 3377
mp 6178 6184 6185
refl 0
law 6187
subst 191 0 309 3377 6188
mp 2890 3377 6189
intro 6190
mp 6174 6186 6191
mp 2895 6172 6192
spec 1825 216 3377
mp 6083 6193 6194
mp 3542 6195 3377
mp 383 6054 6196
= 4089 51
imp 6198 89
all 6199
imp 6200 89
= 113 3213
imp 6202 89
all 6203
imp 6204 89
= 128 3207
imp 6206 89
all 6207
imp 6208 89
imp 5334 1117
imp 6209 6210
= 1619 17
imp 6212 89
all 6213
imp 6214 89
imp 108 3690
imp 6215 6216
all 6217
spec 125 17 3377
spec 6218 3412 6219
spec 6211 51 6220
* 51 112
+ 6222 1
= 6223 3213
imp 6224 89
all 6225
imp 6226 89
= 113 6222
imp 6228 89
all 6229
imp 6230 89
* 51 127
= 128 6232
imp 6233 89
all 6234
imp 6235 89
+ 6232 1
= 6237 5
imp 6238 89
all 6239
imp 6240 89
imp 6241 1117
imp 6236 6242
spec 6218 4838 6219
spec 6243 3412 6244
= 17 4838
= 112 1
imp 6247 1117
spec 110 17 3377
spec 6248 4838 6249
= 1 6222
spec 56 17 3377
refl 4838
law 6253
subst 6251 4838 17 6252 6254
mp 6246 6250 6255
mp 6231 6245 6256
= 6237 3207
imp 6258 89
all 6259
imp 6260 89
imp 5334 6241
imp 6261 6262
* 51 252
+ 6264 1
= 6265 17
imp 6266 89
all 6267
imp 6268 89
= 6265 5
imp 6270 89
all 6271
imp 6272 89
imp 108 6273
imp 6269 6274
all 6275
spec 125 4838 3377
spec 6276 3412 6277
spec 6263 3412 6278
= 113 112
imp 6280 89
all 6281
imp 6282 89
= 304 3104
imp 6284 89
all 6285
imp 6286 89
= 304 3206
imp 6288 89
all 6289
imp 6290 89
= 6237 5357
imp 6292 89
all 6293
imp 6294 89
imp 1117 6295
imp 6291 6296
= 304 3276
imp 6298 89
all 6299
imp 6300 89
+ 4838 1
= 6302 5370
imp 6303 89
all 6304
imp 6305 89
imp 108 6306
imp 6301 6307
all 6308
= 6302 148
imp 6310 89
all 6311
imp 6312 89
imp 108 6313
imp 499 6314
all 6315
all 6316
spec 157 51 3377
spec 6317 2971 6318
spec 6309 17 6319
spec 6297 17 6320
= 1626 4383
= 1 511
= 2970 0
imp 6324 89
all 6325
imp 6326 89
spec 2033 400 3377
= 2901 51
imp 6329 89
all 6330
imp 6331 89
= 3033 6
imp 6333 89
all 6334
imp 6335 89
imp 6336 3510
spec 896 400 3377
spec 6337 0 6338
= 5083 51
imp 6340 89
all 6341
imp 6342 89
= 2901 3104
imp 6344 89
all 6345
imp 6346 89
= 3033 3206
imp 6348 89
all 6349
imp 6350 89
= 3033 5
imp 6352 89
all 6353
imp 6354 89
imp 5100 6355
imp 6351 6356
= 3134 17
imp 6358 89
all 6359
imp 6360 89
= 3134 5
imp 6362 89
all 6363
imp 6364 89
imp 108 6365
imp 6361 6366
all 6367
spec 125 2095 3377
spec 6368 2971 6369
spec 6357 51 6370
= 2095 2971
= 2900 1
imp 6373 6355
spec 110 2095 3377
spec 6374 2971 6375
= 2900 2970
= 1 1626
imp 3132 5147
imp 5104 6379
spec 214 511 3377
spec 6380 51 6381
mp 4657 6382 3377
= 0 511
imp 6384 89
spec 6182 511 6183
spec 97 511 3377
mp 5195 6386 6387
refl 5
law 6389
subst 1441 5 0 3377 6390
* 216 0
+ 6392 1
= 6393 0
refl 511
law 6395
subst 6378 511 0 3377 6396
+ 6392 0
= 6398 1
+ 0 0
add0 0
law 6401
= 6398 3843
= 6392 1
* 4833 0
mul0 4833
law 6406
* 1 0
= 6392 6408
refl 6392
law 6410
subst 6409 216 4833 4883 6411
subst 6404 6405 0 6407 6412
refl 6398
law 6414
subst 6403 6392 0 6413 6415
subst 6399 6400 0 6402 6416
subst 6394 0 511 6397 6417
subst 4663 0 5 6391 6418
subst 4719 4510 0 6419 6013
mp 2279 3377 6420
intro 6421
subst 191 0 511 3377 6188
mp 3123 6422 6423
intro 6424
mp 6385 6388 6425
mp 3128 6383 6426
subst 6378 511 51 6427 6396
+ 51 400
+ 511 51
= 1 6430
= 2970 4283
spec 15 400 3377
spec 6432 51 6433
refl 4138
law 6435
subst 6431 4138 6429 6434 6436
= 6430 1
+ 511 0
s 6439
= 6440 193
add0 400
law 6442
refl 4144
law 6444
subst 6441 4143 400 6443 6445
addS 400 0
law 6447
subst 6438 4144 2095 6446 6448
subst 6431 4138 2095 6449 6436
subst 6373 4138 6429 6434 6450
subst 6373 6429 4138 6437 6451
subst 6377 51 511 6428 6452
mp 6372 6376 6453
mp 6347 6371 6454
= 5096 51
imp 6456 89
all 6457
imp 6458 89
imp 308 5100
imp 6459 6460
spec 5281 51 5283
spec 6461 51 6462
= 5096 3207
imp 6464 89
all 6465
imp 6466 89
imp 5334 5100
imp 6467 6468
spec 5281 3412 5283
spec 6469 51 6470
mp 5087 6471 5423
= 3412 51
spec 5416 51 5417
= 3843 51
subst 6475 51 511 6428 4874
subst 4654 0 5 6391 6476
subst 5415 3438 51 6477 5428
mp 6473 6474 6478
mp 6201 6472 6479
mp 6343 6463 6480
= 51 51
= 51 1
imp 6483 308
spec 110 51 3377
spec 6484 51 6485
refl 51
law 6487
mp 6482 6486 6488
mp 2686 6481 6489
mp 6343 6455 6490
mp 6332 6339 6491
mp 6327 6328 6492
refl 400
law 6494
subst 6323 400 0 6493 6495
subst 6322 0 400 6496 5155
= 51 511
spec 6484 511 6485
mp 6498 6499 6428
subst 308 511 2971 6497 6500
mp 6287 6321 6501
spec 92 17 3377
mp 6283 6502 6503
mp 6227 6279 6504
mp 5326 6505 5421
mp 6227 6257 6506
mp 6205 6221 6507
mp 6201 6508 6479
mp 391 6197 6509
mp 1342 6046 6510
intro 6511
dne 6512
refl 309
law 6514
subst 6045 309 0 6513 6515
+ 0 51
= 1 6517
spec 3 51 3377
refl 6517
law 6520
subst 6518 6517 51 6519 6521
subst 6044 0 309 6516 6522
subst 6034 0 112 6042 6523
imp 2680 2123
imp 2707 4550
all 6526
imp 2682 6527
imp 6528 89
imp 6525 6529
imp 6530 89
spec 2714 127 3377
= 4662 51
= 6393 51
+ 6392 51
= 6535 1
= 6535 2501
refl 6535
law 6538
subst 6537 6392 0 6413 6539
subst 6536 6517 51 6519 6540
subst 6534 51 511 6428 6541
subst 6533 0 5 6391 6542
subst 4719 4510 51 6543 6013
subst 6026 252 51 6544 3377
mp 6531 6532 6545
subst 4109 51 4107 6524 6546
intro 6547
mp 3022 6548 6493
mp 4108 3377 6549
intro 6550
mp 1760 6032 6551
intro 6552
dne 6553
mp 4108 3377 6554
intro 6555
gen 6556
mp 1789 4106 6557
intro 6558
dne 6559
mp 4105 3377 6560
intro 6561
gen 6562
mp 4082 4103 6563
intro 6564
dne 6565
mp 4080 3377 6566
intro 6567
gen 6568
mp 4073 4078 6569
intro 6570
dne 6571
intro 6572
intro 6573
intro 6574
intro 6575
intro 6576
gen 6577
gen 6578
gen 6579
gen 6580
intro 6581
gen 6582
mp 3790 4047 6583
intro 6584
gen 6585
gen 6586
mp 2815 3742 6587
intro 6588
imp 2707 89
all 6590
imp 3904 89
all 6592
imp 6593 89
spec 1336 216 3377
spec 6594 51 6595
= 5 51
imp 1342 297
imp 2680 297
imp 3989 2694
imp 6600 89
imp 6601 89
all 6602
imp 6603 89
imp 2686 6604
imp 1349 6605
imp 6606 89
imp 6599 6607
imp 6608 89
imp 6609 89
imp 6598 6610
imp 6611 89
imp 2680 393
imp 2542 2694
imp 6614 89
imp 6615 89
all 6616
imp 6617 89
imp 2686 6618
imp 1349 6619
imp 6620 89
imp 6613 6621
imp 6622 89
imp 6623 89
imp 2518 6624
imp 6625 89
imp 2707 104
imp 6626 6627
all 6628
imp 2542 1768
imp 6630 89
imp 6631 89
all 6632
imp 6633 89
imp 499 6634
imp 1349 6635
imp 6636 89
imp 506 6637
imp 6638 89
imp 6639 89
imp 2518 6640
imp 6641 89
imp 1781 104
imp 6642 6643
all 6644
all 6645
spec 1758 216 3377
spec 6646 51 6647
spec 6629 1 6648
spec 6628 0 6649
mp 2707 6650 3377
= 7 216
imp 6652 89
all 6653
imp 6654 89
= 169 1350
imp 6656 89
all 6657
imp 6658 89
imp 6659 89
imp 204 6660
imp 6661 89
imp 6662 89
imp 3989 6663
imp 6664 89
imp 6665 89
all 6666
imp 6667 89
imp 308 6668
imp 1349 6669
imp 6670 89
imp 299 6671
imp 6672 89
imp 6673 89
imp 6598 6674
imp 6675 89
imp 6655 6676
spec 378 216 3377
spec 6677 51 6678
spec 92 216 3377
mp 1349 6679 6680
mp 6612 6651 6681
subst 4202 1 0 6682 4507
imp 2707 1406
all 6684
imp 2682 6685
imp 6686 89
imp 6613 6687
mp 6686 3377 3377
intro 6689
intro 6690
mp 6688 3377 6691
intro 6692
dne 6693
= 0 51
imp 308 6180
spec 189 0 3377
spec 6696 51 6697
spec 483 0 3377
mp 2686 6698 6699
subst 721 51 0 3377 6488
mp 6695 6700 6701
intro 6702
mp 2682 6694 6703
spec 6684 1 6704
mp 2707 6705 3377
subst 1934 193 51 6683 6706
mp 6597 3377 6707
intro 6708
gen 6709
mp 6591 6596 6710
intro 6711
dne 6712
intro 6713
gen 6714
mp 2715 6589 6715
intro 6716
* 127 395
s 6718
+ 6719 1
= 6720 2647
imp 6721 89
all 6722
imp 6723 89
+ 2652 6718
= 17 6725
imp 6726 89
all 6727
imp 6728 89
imp 6729 89
imp 6724 6730
imp 6731 89
imp 6732 89
imp 2644 6733
imp 6734 89
imp 6735 89
imp 232 6736
imp 6737 89
imp 6738 89
all 6739
imp 6740 89
imp 6741 89
all 6742
imp 6743 89
= 169 2095
imp 6745 89
all 6746
imp 6747 89
imp 6748 527
all 6749
all 6750
s 748
* 6752 5
s 6753
= 563 6754
imp 6755 89
all 6756
imp 6757 89
* 1 6754
+ 6759 127
= 17 6760
imp 6761 89
all 6762
imp 6763 89
imp 6764 89
imp 6758 6765
imp 6766 89
imp 6767 89
imp 6751 6768
imp 6769 89
imp 6770 89
imp 232 6771
imp 6772 89
imp 6773 89
all 6774
imp 6775 89
imp 6776 89
all 6777
imp 6778 89
= 330 6754
imp 6780 89
all 6781
imp 6782 89
+ 6759 112
= 17 6784
imp 6785 89
all 6786
imp 6787 89
imp 6788 89
imp 6783 6789
imp 6790 89
imp 6791 89
imp 6751 6792
imp 6793 89
imp 6794 89
imp 232 6795
imp 6796 89
imp 6797 89
all 6798
imp 6799 89
imp 6800 89
all 6801
imp 6802 89
imp 6803 104
imp 6779 6804
imp 3746 1642
all 6806
all 6807
= 563 3752
imp 6809 89
all 6810
imp 6811 89
+ 3757 127
= 17 6813
imp 6814 89
all 6815
imp 6816 89
imp 6817 89
imp 6812 6818
imp 6819 89
imp 6820 89
imp 6808 6821
imp 6822 89
imp 6823 89
imp 232 6824
imp 6825 89
imp 6826 89
all 6827
imp 6828 89
imp 6829 89
all 6830
imp 6831 89
= 330 3752
imp 6833 89
all 6834
imp 6835 89
+ 3757 112
= 17 6837
imp 6838 89
all 6839
imp 6840 89
imp 6841 89
imp 6836 6842
imp 6843 89
imp 6844 89
imp 6808 6845
imp 6846 89
imp 6847 89
imp 232 6848
imp 6849 89
imp 6850 89
all 6851
imp 6852 89
imp 6853 89
all 6854
imp 6855 89
imp 6856 104
imp 6832 6857
all 6858
imp 2367 1481
imp 6860 89
imp 6861 89
imp 232 6862
imp 6863 89
imp 6864 89
all 6865
imp 6866 89
imp 6867 89
all 6868
imp 6869 89
imp 2378 104
imp 6870 6871
all 6872
all 6873
spec 1497 112 3377
spec 6874 168 6875
spec 6859 1 6876
spec 6805 355 6877
mp 2672 6878 3377
imp 1566 1658
imp 6880 89
imp 6881 89
imp 232 6882
imp 6883 89
imp 6884 89
all 6885
imp 6886 89
imp 6887 89
all 6888
imp 6889 89
* 112 309
s 6891
+ 6892 1
= 6893 6754
imp 6894 89
all 6895
imp 6896 89
+ 6759 6891
= 17 6898
imp 6899 89
all 6900
imp 6901 89
imp 6902 89
imp 6897 6903
imp 6904 89
imp 6905 89
imp 6751 6906
imp 6907 89
imp 6908 89
imp 232 6909
imp 6910 89
imp 6911 89
all 6912
imp 6913 89
imp 6914 89
all 6915
imp 6916 89
imp 6890 6917
imp 752 1642
all 6919
all 6920
* 112 400
s 6922
+ 6923 1
= 6924 758
imp 6925 89
all 6926
imp 6927 89
+ 763 6922
= 17 6929
imp 6930 89
all 6931
imp 6932 89
imp 6933 89
imp 6928 6934
imp 6935 89
imp 6936 89
imp 6921 6937
imp 6938 89
imp 6939 89
imp 232 6940
imp 6941 89
imp 6942 89
all 6943
imp 6944 89
imp 6945 89
all 6946
imp 6947 89
imp 2479 6948
all 6949
spec 1248 112 3377
spec 6950 17 6951
spec 6918 5 6952
mp 1492 6953 3377
mp 6744 6879 6954
intro 6955
intro 6956
gen 6957
gen 6958
gen 6959
gen 6960
mp 2679 6717 6961
intro 6962
mp 1451 3377 3377
intro 6964
intro 6965
mp 1454 3377 6966
intro 6967
dne 6968
mp 956 6969 3377
intro 6970
intro 6971
gen 6972
gen 6973
gen 6974
mp 2637 6963 6975
intro 6976
imp 2619 89
all 6978
spec 6594 2520 6595
= 17 6
imp 2881 89
all 6982
spec 6594 112 6595
= 112 168
= 127 1
= 168 1
s 2501
+ 5 51
s 6989
= 6990 193
imp 3014 2882
all 6992
imp 2989 6993
imp 6994 89
imp 2423 6995
mp 6994 3377 3377
intro 6997
intro 6998
mp 6996 3377 6999
intro 7000
dne 7001
mp 2989 7002 3377
spec 6992 1 7003
mp 2881 7004 3377
refl 17
law 7006
subst 1876 17 193 7005 7007
= 6990 1
+ 51 304
s 193
s 6
= 1 7012
= 7012 1
+ 304 51
+ 4857 51
= 7016 1
+ 51 2501
+ 51 6989
= 7019 304
spec 15 1 3377
spec 14 51 7021
refl 7018
law 7023
subst 7020 2501 304 7022 7024
+ 4857 1
+ 51 8
= 7026 7027
all 7028
spec 23 51 3377
spec 7029 1 7030
spec 7028 51 7031
subst 7017 7018 7010 7025 7032
s 304
= 1 7016
+ 304 0
s 7036
+ 4857 0
s 7038
= 7039 193
add0 304
law 7041
refl 7037
law 7043
subst 7040 7036 304 7042 7044
addS 304 0
law 7046
subst 7017 7037 7034 7045 7047
refl 7015
law 7049
subst 7035 7015 7034 7048 7050
= 7012 193
= 1 6989
= 6989 1
s 3843
s 3855
= 7056 193
refl 7055
law 7058
subst 7057 3843 1 3858 7059
addS 1 0
law 7061
subst 7054 7055 193 7060 7062
refl 2501
law 7064
subst 7053 2501 193 7063 7065
subst 4110 2501 304 7022 7066
refl 7011
law 7068
subst 7052 193 304 7067 7069
subst 7014 7034 7015 7051 7070
subst 7014 7015 7010 7033 7071
subst 7013 7011 7010 7072 7069
refl 6988
law 7074
subst 6991 2501 304 7022 7075
subst 7009 7034 7015 7051 7076
subst 7009 7015 7010 7033 7077
subst 7009 7010 7011 7073 7078
subst 6991 193 17 7008 7079
= 168 193
= 2544 0
imp 7082 393
= 304 2592
imp 7084 89
all 7085
imp 7086 89
+ 4610 309
= 8 7088
imp 7089 89
all 7090
imp 7091 89
s 7088
+ 7093 1
= 7094 1350
imp 7095 89
all 7096
imp 7097 89
imp 7098 89
imp 7092 7099
imp 7100 89
imp 7101 89
imp 2542 7102
imp 7103 89
imp 7104 89
all 7105
imp 7106 89
imp 7087 7107
imp 1349 7108
imp 7109 89
imp 7083 7110
imp 7111 89
imp 7112 89
imp 2518 7113
imp 7114 89
imp 1342 505
= 2592 0
imp 7117 505
= 304 7088
imp 7119 89
all 7120
imp 7121 89
imp 6149 1658
imp 7123 89
imp 7124 89
imp 232 7125
imp 7126 89
imp 7127 89
all 7128
imp 7129 89
imp 7130 89
all 7131
imp 7132 89
* 216 309
+ 7134 400
= 8 7135
imp 7136 89
all 7137
imp 7138 89
s 7135
+ 7140 1
= 7141 1350
imp 7142 89
all 7143
imp 7144 89
imp 7145 89
imp 7139 7146
imp 7147 89
imp 7148 89
imp 7133 7149
imp 7150 89
imp 7151 89
all 7152
imp 7153 89
imp 7122 7154
imp 1349 7155
imp 7156 89
imp 7118 7157
imp 7158 89
imp 7159 89
imp 7116 7160
imp 7161 89
= 17 2501
imp 3014 7163
imp 7162 7164
= 7088 0
imp 7166 393
= 304 7135
imp 7168 89
all 7169
imp 7170 89
* 216 400
+ 7172 511
= 8 7173
imp 7174 89
all 7175
imp 7176 89
s 7173
+ 7178 1
= 7179 1350
imp 7180 89
all 7181
imp 7182 89
imp 7183 89
imp 7177 7184
imp 7185 89
imp 7186 89
imp 2542 7187
imp 7188 89
imp 7189 89
all 7190
imp 7191 89
imp 7171 7192
imp 1349 7193
imp 7194 89
imp 7167 7195
imp 7196 89
imp 7197 89
imp 2518 7198
imp 7199 89
imp 2794 2502
imp 7200 7201
all 7202
+ 2519 400
= 7204 0
imp 7205 393
+ 2523 511
= 304 7207
imp 7208 89
all 7209
imp 7210 89
+ 2543 1626
= 8 7212
imp 7213 89
all 7214
imp 7215 89
s 7212
+ 7217 1
= 7218 1350
imp 7219 89
all 7220
imp 7221 89
imp 7222 89
imp 7216 7223
imp 7224 89
imp 7225 89
imp 2542 7226
imp 7227 89
imp 7228 89
all 7229
imp 7230 89
imp 7211 7231
imp 1349 7232
imp 7233 89
imp 7206 7234
imp 7235 89
imp 7236 89
imp 2518 7237
imp 7238 89
imp 7239 2572
all 7240
all 7241
imp 192 7242
imp 3347 7243
spec 2578 252 3377
spec 7244 127 7245
mp 2305 7246 3377
mp 2989 7247 3377
spec 7203 5 7248
spec 7165 1 7249
mp 7115 7250 3377
mp 2881 7251 3377
refl 6
law 7253
subst 7081 5 2501 7252 7254
subst 6987 6988 168 7080 7255
imp 7117 191
imp 1379 7149
imp 7258 89
imp 7259 89
all 7260
imp 7261 89
imp 7122 7262
imp 1349 7263
imp 7264 89
imp 7257 7265
imp 7266 89
imp 7267 89
imp 1343 7268
imp 7269 89
imp 7270 4204
imp 7082 89
imp 7082 1344
all 7271
imp 7272 7274
imp 7275 89
imp 7273 7276
mp 7275 3377 3377
intro 7278
intro 7279
mp 7277 3377 7280
intro 7281
dne 7282
mp 7272 7283 3377
spec 7271 5 7284
mp 7115 7285 3377
subst 6986 6 168 7256 7286
mp 6985 3377 7287
intro 7288
gen 7289
mp 6983 6984 7290
intro 7291
dne 7292
mp 6981 3377 7293
intro 7294
gen 7295
mp 6979 6980 7296
intro 7297
dne 7298
mp 194 3377 7299
intro 7300
= 2520 51
= 51 193
mp 2437 3377 3377
intro 7304
intro 7305
mp 4281 3377 7306
intro 7307
dne 7308
mp 1344 7309 3377
subst 1441 5 0 7310 6390
subst 7303 0 5 7311 6488
imp 2585 297
imp 3989 2606
imp 7314 89
imp 7315 89
all 7316
imp 7317 89
imp 2590 7318
imp 1349 7319
imp 7320 89
imp 7313 7321
imp 7322 89
imp 7323 89
imp 6598 7324
imp 7325 89
imp 7082 191
imp 1379 7102
imp 7328 89
imp 7329 89
all 7330
imp 7331 89
imp 7087 7332
imp 1349 7333
imp 7334 89
imp 7327 7335
imp 7336 89
imp 7337 89
imp 1343 7338
imp 7339 89
imp 7340 104
imp 7115 7341
imp 7117 393
imp 2542 7149
imp 7344 89
imp 7345 89
all 7346
imp 7347 89
imp 7122 7348
imp 1349 7349
imp 7350 89
imp 7343 7351
imp 7352 89
imp 7353 89
imp 2518 7354
imp 7355 89
imp 7270 104
imp 7356 7357
all 7358
spec 6646 2524 6647
spec 7359 1 7360
spec 7342 0 7361
mp 2619 7362 3377
= 1 2544
refl 2524
law 7365
subst 7364 2524 51 3377 7366
subst 6676 51 2524 7367 6681
mp 7326 7363 7368
subst 4202 1 0 7369 4507
subst 4110 51 6 7312 7370
imp 7340 2882
imp 2585 89
imp 2585 505
all 7372
imp 7373 7375
imp 7376 89
imp 7374 7377
mp 7376 3377 3377
intro 7379
intro 7380
mp 7378 3377 7381
intro 7382
dne 7383
mp 7373 7384 3377
spec 7372 1 7385
mp 2619 7386 3377
subst 6247 193 6 7371 7387
mp 6981 3377 7388
intro 7389
gen 7390
mp 6979 6980 7391
intro 7392
dne 7393
intro 7394
= 2524 1
imp 1383 6986
imp 3690 7397
spec 214 112 3377
spec 7398 51 7399
mp 503 7400 3377
= 0 112
imp 7402 89
= 2 127
imp 7404 89
all 7405
imp 7406 89
spec 6182 112 6183
spec 97 112 3377
mp 7407 7408 7409
+ 2580 127
= 7411 0
subst 1876 17 0 3377 7007
subst 3978 112 0 3377 3995
subst 6394 0 112 7414 6417
subst 7412 0 17 7413 7415
mp 2521 3377 7416
intro 7417
subst 191 0 112 3377 6188
mp 1344 7418 7419
intro 7420
mp 7403 7410 7421
mp 945 7401 7422
subst 3978 112 51 7423 3995
subst 721 51 112 7424 6488
= 7411 127
+ 6392 127
= 7427 1
+ 0 112
spec 3 112 3377
= 7427 2801
+ 6392 112
refl 7432
law 7433
subst 7431 6392 0 6413 7434
subst 7428 7429 112 7430 7435
subst 7426 0 17 7413 7436
subst 7396 112 51 7425 7437
mp 7302 7395 7438
mp 194 3377 7439
intro 7440
mp 1338 7301 7441
intro 7442
dne 7443
intro 7444
intro 7445
gen 7446
gen 7447
intro 7448
intro 7449
gen 7450
gen 7451
mp 2633 6977 7452
intro 7453
= 216 0
imp 7455 505
+ 2523 1
= 7457 2524
imp 7458 89
imp 6655 7459
imp 7460 89
imp 7461 89
all 7462
imp 7463 89
imp 5405 7464
imp 7465 89
imp 7456 7466
imp 7467 89
= 217 2524
imp 7469 89
all 7470
imp 7471 89
= 217 2544
imp 7473 89
all 7474
imp 7475 89
imp 7455 1344
+ 2543 1
= 7478 2544
imp 7479 89
imp 6655 7480
imp 7481 89
imp 7482 89
all 7483
imp 7484 89
imp 5405 7485
imp 7486 89
imp 7477 7487
imp 7488 89
imp 7133 2606
imp 7490 89
imp 7491 89
all 7492
imp 7493 89
imp 2590 7494
imp 1349 7495
imp 7496 89
imp 7374 7497
imp 7498 89
imp 7499 89
imp 7116 7500
imp 7501 89
imp 1405 7163
imp 7502 7503
imp 7489 7504
imp 7476 7505
imp 1349 7506
= 217 2592
imp 7508 89
all 7509
imp 7510 89
imp 7455 2123
+ 2591 1
= 7513 2592
imp 7514 89
imp 6655 7515
imp 7516 89
imp 7517 89
all 7518
imp 7519 89
imp 5405 7520
imp 7521 89
imp 7512 7522
imp 7523 89
imp 2881 2502
imp 7115 7525
imp 7524 7526
imp 7511 7527
imp 1349 7528
all 7529
= 217 7088
imp 7531 89
all 7532
imp 7533 89
= 7457 7088
imp 7535 89
imp 6655 7536
imp 7537 89
imp 7538 89
all 7539
imp 7540 89
imp 5405 7541
imp 7542 89
imp 7456 7543
imp 7544 89
imp 7356 2572
imp 7545 7546
imp 7534 7547
imp 1349 7548
all 7549
all 7550
= 7457 127
imp 7552 89
imp 6655 7553
imp 7554 89
imp 7555 89
all 7556
imp 7557 89
imp 5405 7558
imp 7559 89
imp 7456 7560
imp 7561 89
imp 2542 1392
imp 7563 89
imp 7564 89
all 7565
imp 7566 89
imp 945 7567
imp 1349 7568
imp 7569 89
imp 2437 7570
imp 7571 89
imp 7572 89
imp 2518 7573
imp 7574 89
imp 7575 2572
imp 7562 7576
imp 495 7577
imp 1349 7578
all 7579
all 7580
all 7581
spec 2511 216 3377
spec 7582 2520 7583
spec 7551 17 7584
spec 7530 5 7585
spec 7507 1 7586
mp 1349 7587 6680
* 216 51
+ 7589 1
= 7590 2524
imp 7591 89
all 7592
imp 7593 89
= 217 7589
imp 7595 89
all 7596
imp 7597 89
= 7590 5
imp 7599 89
all 7600
imp 7601 89
imp 7602 1253
imp 7598 7603
spec 6051 7589 6052
spec 7604 2520 7605
= 216 7589
= 216 1
imp 7608 1253
spec 110 216 3377
spec 7609 7589 7610
= 1 7589
= 7589 1
* 4833 51
= 7614 1
* 51 51
+ 7616 7616
= 7617 1
+ 51 7616
= 7619 304
spec 56 51 3377
refl 7619
law 7622
subst 7620 7616 51 7621 7623
+ 1 7616
= 7617 7625
refl 7617
law 7627
subst 7626 7616 51 7621 7628
subst 7618 7619 4833 7624 7629
spec 4856 51 4863
subst 7615 7617 4833 7630 7631
= 7589 52
refl 7589
law 7634
subst 7633 216 4833 4883 7635
subst 7613 7614 4833 7632 7636
subst 7612 7589 4833 7637 7635
subst 7608 4833 7589 7638 4883
mp 7607 7611 7639
mp 7598 7606 7640
+ 2524 1
= 7642 2524
imp 7643 89
all 7644
imp 7645 89
= 7590 2544
imp 7647 89
all 7648
imp 7649 89
+ 2544 1
= 7651 5
imp 7652 89
all 7653
imp 7654 89
imp 7655 7602
imp 7650 7656
= 7590 17
imp 7658 89
all 7659
imp 7660 89
imp 108 7602
imp 7661 7662
all 7663
spec 125 7589 3377
spec 7664 2520 7665
spec 7657 2520 7666
all 7459
imp 7668 89
= 7590 2523
imp 7670 89
all 7671
imp 7672 89
= 7590 2543
imp 7674 89
all 7675
imp 7676 89
= 7478 5
imp 7678 89
all 7679
imp 7680 89
imp 7681 7602
imp 7677 7682
spec 7664 2519 7665
spec 7683 2520 7684
= 7590 1799
imp 7686 89
all 7687
imp 7688 89
imp 308 7689
imp 1349 7690
+ 2519 1
= 7692 1799
imp 7693 89
all 7694
imp 7695 89
imp 108 7696
imp 1349 7697
all 7698
= 7692 148
imp 7700 89
all 7701
imp 7702 89
imp 108 7703
imp 383 7704
all 7705
all 7706
spec 157 216 3377
spec 7707 216 7708
spec 7699 51 7709
spec 7691 17 7710
mp 1349 7711 6680
= 0 17
imp 7713 89
spec 6182 17 6183
spec 97 17 3377
mp 5219 7715 7716
subst 191 0 17 3377 6188
mp 505 3377 7718
intro 7719
mp 7714 7717 7720
mp 499 7712 7721
mp 7673 7685 7722
+ 2523 0
+ 7724 1
= 7725 2524
imp 7726 89
all 7727
imp 7728 89
= 7457 7724
imp 7730 89
all 7731
imp 7732 89
+ 2543 0
= 7478 7734
imp 7735 89
all 7736
imp 7737 89
+ 7734 1
= 7739 5
imp 7740 89
all 7741
imp 7742 89
imp 7743 7681
imp 7738 7744
= 7513 17
imp 7746 89
all 7747
imp 7748 89
= 7513 5
imp 7750 89
all 7751
imp 7752 89
imp 108 7753
imp 7749 7754
all 7755
+ 2519 0
spec 125 2519 3377
spec 7756 7757 7758
spec 7745 2520 7759
= 2519 7757
= 2523 1
imp 7762 7681
spec 110 2519 3377
spec 7763 7757 7764
= 1 7724
= 7724 1
+ 4825 0
add0 4825
law 7769
= 7724 3843
* 4833 112
= 7772 1
+ 6222 6222
= 7774 1
+ 112 6222
= 7776 113
refl 4842
law 7778
subst 7777 4838 17 6252 7779
+ 1 6222
= 7774 7781
refl 4839
law 7783
subst 7782 4838 17 6252 7784
subst 7775 4842 4825 7780 7785
spec 4856 17 4863
subst 7773 4839 4825 7786 7787
= 2523 798
refl 2519
law 7790
subst 7789 216 4833 4883 7791
subst 7762 4835 4825 7788 7792
refl 7757
law 7794
subst 7771 2519 4825 7793 7795
subst 7767 7768 4825 7770 7796
subst 7766 7757 4825 7797 7795
subst 7762 4825 7757 7798 7793
mp 7761 7765 7799
mp 7733 7760 7800
= 7739 2544
imp 7802 89
all 7803
imp 7804 89
imp 7655 7743
imp 7805 7806
+ 2591 0
+ 7808 1
= 7809 17
imp 7810 89
all 7811
imp 7812 89
= 7809 5
imp 7814 89
all 7815
imp 7816 89
imp 108 7817
imp 7813 7818
all 7819
spec 125 7757 3377
spec 7820 2520 7821
spec 7807 2520 7822
= 7457 2523
imp 7824 89
all 7825
imp 7826 89
= 7478 2543
imp 7828 89
all 7829
imp 7830 89
+ 2543 5
= 7739 7832
imp 7833 89
all 7834
imp 7835 89
imp 97 7836
imp 7831 7837
= 7513 2591
imp 7839 89
all 7840
imp 7841 89
+ 2591 17
+ 7843 1
+ 2591 5
= 7844 7845
imp 7846 89
all 7847
imp 7848 89
imp 108 7849
imp 7842 7850
all 7851
+ 4610 1
= 7853 112
imp 7854 89
all 7855
imp 7856 89
+ 4610 17
+ 7858 1
= 7859 135
imp 7860 89
all 7861
imp 7862 89
imp 108 7863
imp 7857 7864
all 7865
all 7866
spec 144 2519 3377
spec 7867 2519 7868
spec 7852 0 7869
spec 7838 112 7870
spec 92 2519 3377
mp 7827 7871 7872
mp 7407 7873 7409
mp 7729 7823 7874
= 2520 2520
imp 7396 7655
spec 110 2520 3377
spec 7877 2520 7878
refl 2520
law 7880
mp 7876 7879 7881
mp 7646 7875 7882
mp 7729 7801 7883
mp 7669 7723 7884
mp 7594 7667 7885
mp 7646 7886 7882
mp 7594 7641 7887
mp 7472 7588 7888
= 563 216
imp 7890 89
all 7891
imp 7892 89
imp 7876 89
imp 7893 7894
imp 7895 89
imp 7461 7489
+ 1799 1
= 7898 2544
imp 7899 89
imp 6655 7900
imp 7901 89
imp 7455 393
= 7692 2592
imp 7904 89
imp 6655 7905
imp 7906 89
imp 7907 89
all 7908
imp 7909 89
imp 5405 7910
imp 7911 89
imp 7903 7912
imp 7913 89
imp 7902 7914
all 7915
= 1862 2592
imp 7917 89
imp 1000 7918
imp 7919 89
= 1950 7088
imp 7921 89
imp 1949 7922
imp 7923 89
imp 7924 89
all 7925
imp 7926 89
imp 499 7927
imp 7928 89
imp 506 7929
imp 7930 89
imp 7920 7931
all 7932
all 7933
spec 2516 2520 3377
spec 7934 216 7935
spec 7916 17 7936
spec 7897 112 7937
= 1384 6
imp 7939 89
all 7940
imp 7941 89
imp 3690 7942
spec 175 112 3377
spec 7943 51 7944
mp 503 7945 3377
mp 7893 3377 7946
mp 7876 7947 7881
intro 7948
mp 7896 7938 7949
mp 7468 7889 7950
mp 2571 7951 3377
mp 1781 7952 3377
intro 7953
intro 7954
gen 7955
gen 7956
intro 7957
intro 7958
gen 7959
gen 7960
mp 2579 7454 7961
intro 7962
spec 6696 17 6697
imp 186 308
imp 1259 7965
imp 108 308
imp 387 7967
all 7968
spec 125 51 3377
spec 7969 193 7970
spec 7966 17 7971
imp 97 483
spec 175 0 3377
spec 7973 1 7974
spec 97 1 3377
mp 97 7975 7976
mp 483 7972 7977
mp 1000 3377 3377
intro 7979
intro 7980
mp 1865 3377 7981
intro 7982
dne 7983
mp 1000 7978 7984
mp 499 7964 7985
mp 7713 7986 7413
intro 7987
dne 7988
intro 7989
mp 506 3377 7990
spec 1955 1 3377
mp 1866 7992 3377
intro 7993
intro 7994
mp 1958 7991 7995
intro 7996
intro 7997
gen 7998
gen 7999
gen 8000
gen 8001
mp 2517 7963 8002
intro 8003
imp 499 384
imp 392 89
imp 8005 8006
imp 8007 89
imp 8008 89
all 8009
= 25 127
imp 8011 89
all 8012
imp 8013 89
imp 8014 448
= 128 17
imp 8016 89
all 8017
imp 8018 89
imp 8019 191
imp 8020 89
imp 8015 8021
imp 8022 89
imp 8023 89
all 8024
imp 8025 89
spec 1459 5 3377
spec 8026 51 8027
= 17 6989
= 4857 1
+ 17 51
= 1 8031
= 25 42
spec 15 5 3377
spec 8033 51 8034
refl 6989
law 8036
subst 8032 6989 4857 8035 8037
= 4857 304
imp 2341 2391
imp 8040 89
imp 8041 89
all 8042
imp 8043 89
imp 1605 8044
imp 2310 8045
imp 8046 89
imp 2423 8047
imp 8048 89
imp 8049 89
imp 2306 8050
imp 8051 89
imp 2378 2349
imp 8053 89
imp 8054 89
all 8055
imp 8056 89
imp 945 8057
imp 2310 8058
imp 8059 89
imp 2437 8060
imp 8061 89
imp 8062 89
imp 2363 8063
imp 8064 89
imp 2205 2123
= 7 400
imp 8067 89
all 8068
imp 8069 89
* 309 252
+ 8071 1
= 8072 395
imp 8073 89
imp 8070 8074
imp 8075 89
imp 8076 89
all 8077
imp 8078 89
imp 2210 8079
imp 8080 89
imp 8066 8081
imp 8082 89
imp 3347 505
= 217 309
imp 8085 89
all 8086
imp 8087 89
imp 1563 2089
all 8089
all 8090
imp 8091 1658
imp 8092 89
imp 8093 89
imp 232 8094
imp 8095 89
imp 8096 89
all 8097
imp 8098 89
imp 8099 89
all 8100
imp 8101 89
= 2383 401
imp 8103 89
all 8104
imp 8105 89
imp 8106 89
imp 2382 8107
imp 8108 89
imp 8109 89
imp 8102 8110
imp 8111 89
imp 8112 89
all 8113
imp 8114 89
imp 1605 8115
imp 8088 8116
imp 8117 89
imp 2423 8118
imp 8119 89
imp 8120 89
imp 8084 8121
imp 8122 89
imp 3347 1344
imp 2719 2089
all 8125
all 8126
= 330 2724
imp 8128 89
all 8129
imp 8130 89
+ 2729 112
= 17 8132
imp 8133 89
all 8134
imp 8135 89
imp 8136 89
imp 8131 8137
imp 8138 89
imp 8139 89
imp 8127 8140
imp 8141 89
imp 8142 89
imp 232 8143
imp 8144 89
imp 8145 89
all 8146
imp 8147 89
imp 8148 89
all 8149
imp 8150 89
= 2094 401
imp 8152 89
all 8153
imp 8154 89
imp 8155 89
imp 2993 8156
imp 8157 89
imp 8158 89
imp 8151 8159
imp 8160 89
imp 8161 89
all 8162
imp 8163 89
imp 2284 8164
imp 8088 8165
imp 8166 89
imp 2280 8167
imp 8168 89
imp 8169 89
imp 8124 8170
imp 8171 89
imp 945 496
imp 1740 89
imp 8173 8174
imp 8175 89
imp 8176 1934
imp 8172 8177
imp 8123 8178
imp 8083 8179
imp 2890 2279
= 7 511
imp 8182 89
all 8183
imp 8184 89
* 400 395
+ 8186 1
= 8187 309
imp 8188 89
imp 8185 8189
imp 8190 89
imp 8191 89
all 8192
imp 8193 89
imp 2895 8194
imp 8195 89
imp 8181 8196
imp 8197 89
imp 2146 1344
imp 2719 2168
all 8200
all 8201
imp 8202 8140
imp 8203 89
imp 8204 89
imp 232 8205
imp 8206 89
imp 8207 89
all 8208
imp 8209 89
imp 8210 89
all 8211
imp 8212 89
= 2094 512
imp 8214 89
all 8215
imp 8216 89
imp 8217 89
imp 2993 8218
imp 8219 89
imp 8220 89
imp 8213 8221
imp 8222 89
imp 8223 89
all 8224
imp 8225 89
imp 2284 8226
imp 2151 8227
imp 8228 89
imp 2280 8229
imp 8230 89
imp 8231 89
imp 8199 8232
imp 8233 89
imp 2408 6247
imp 2250 8235
imp 8234 8236
imp 8198 8237
all 8238
imp 3022 2205
= 7 1626
imp 8241 89
all 8242
imp 8243 89
* 511 309
+ 8245 1
= 8246 400
imp 8247 89
imp 8244 8248
imp 8249 89
imp 8250 89
all 8251
imp 8252 89
imp 3027 8253
imp 8254 89
imp 8240 8255
imp 8256 89
= 2970 51
imp 8258 89
all 8259
imp 8260 89
imp 8261 505
imp 2205 505
= 217 511
imp 8264 89
all 8265
imp 8266 89
* 5 4225
s 8268
+ 8269 1
= 8270 258
imp 8271 89
all 8272
imp 8273 89
+ 263 8268
= 127 8275
imp 8276 89
all 8277
imp 8278 89
imp 8279 89
imp 8274 8280
imp 8281 89
imp 251 8282
imp 1563 8283
all 8284
all 8285
imp 8286 1658
imp 8287 89
imp 8288 89
imp 232 8289
imp 8290 89
imp 8291 89
all 8292
imp 8293 89
imp 8294 89
all 8295
imp 8296 89
= 2229 1627
imp 8298 89
all 8299
imp 8300 89
imp 8301 89
imp 2228 8302
imp 8303 89
imp 8304 89
imp 8297 8305
imp 8306 89
imp 8307 89
all 8308
imp 8309 89
imp 2210 8310
imp 8267 8311
imp 8312 89
imp 8263 8313
imp 8314 89
imp 8315 89
imp 8262 8316
imp 8317 89
imp 8261 393
imp 2890 393
imp 510 8283
all 8321
all 8322
imp 8323 547
imp 8324 89
imp 8325 89
imp 232 8326
imp 8327 89
imp 8328 89
all 8329
imp 8330 89
imp 8331 89
all 8332
imp 8333 89
= 2901 1627
imp 8335 89
all 8336
imp 8337 89
imp 8338 89
imp 2899 8339
imp 8340 89
imp 8341 89
imp 8334 8342
imp 8343 89
imp 8344 89
all 8345
imp 8346 89
imp 2895 8347
imp 8267 8348
imp 8349 89
imp 8320 8350
imp 8351 89
imp 8352 89
imp 8319 8353
imp 8354 89
imp 8355 2409
imp 8318 8356
imp 8257 8357
all 8358
all 8359
imp 3123 1344
= 7 2311
imp 8362 89
all 8363
imp 8364 89
* 1626 127
+ 8366 1
= 8367 511
imp 8368 89
imp 8365 8369
imp 8370 89
imp 8371 89
all 8372
imp 8373 89
imp 3128 8374
imp 8375 89
imp 8361 8376
imp 8377 89
imp 4657 505
= 217 1626
imp 8380 89
all 8381
imp 8382 89
* 5 4291
s 8384
+ 8385 1
= 8386 258
imp 8387 89
all 8388
imp 8389 89
+ 263 8384
= 127 8391
imp 8392 89
all 8393
imp 8394 89
imp 8395 89
imp 8390 8396
imp 8397 89
imp 251 8398
imp 1563 8399
all 8400
all 8401
imp 8402 1658
imp 8403 89
imp 8404 89
imp 232 8405
imp 8406 89
imp 8407 89
all 8408
imp 8409 89
imp 8410 89
all 8411
imp 8412 89
= 1384 2312
imp 8414 89
all 8415
imp 8416 89
imp 8417 89
imp 1383 8418
imp 8419 89
imp 8420 89
imp 8413 8421
imp 8422 89
imp 8423 89
all 8424
imp 8425 89
imp 945 8426
imp 8383 8427
imp 8428 89
imp 1625 8429
imp 8430 89
imp 8431 89
imp 8379 8432
imp 8433 89
imp 4657 393
imp 3022 393
imp 510 8399
all 8437
all 8438
imp 8439 547
imp 8440 89
imp 8441 89
imp 232 8442
imp 8443 89
imp 8444 89
all 8445
imp 8446 89
imp 8447 89
all 8448
imp 8449 89
= 3033 2312
imp 8451 89
all 8452
imp 8453 89
imp 8454 89
imp 3031 8455
imp 8456 89
imp 8457 89
imp 8450 8458
imp 8459 89
imp 8460 89
all 8461
imp 8462 89
imp 3027 8463
imp 8383 8464
imp 8465 89
imp 8436 8466
imp 8467 89
imp 8468 89
imp 8435 8469
imp 8470 89
imp 8471 2409
imp 8434 8472
imp 8378 8473
all 8474
all 8475
all 8476
imp 3226 1344
= 7 2073
imp 8479 89
all 8480
imp 8481 89
* 2311 127
+ 8483 1
= 8484 252
imp 8485 89
imp 8482 8486
imp 8487 89
imp 8488 89
all 8489
imp 8490 89
imp 3231 8491
imp 8492 89
imp 8478 8493
imp 8494 89
imp 4661 505
= 217 2311
imp 8497 89
all 8498
imp 8499 89
* 5 4392
s 8501
+ 8502 1
= 8503 258
imp 8504 89
all 8505
imp 8506 89
+ 263 8501
= 127 8508
imp 8509 89
all 8510
imp 8511 89
imp 8512 89
imp 8507 8513
imp 8514 89
imp 251 8515
imp 1563 8516
all 8517
all 8518
imp 8519 1658
imp 8520 89
imp 8521 89
imp 232 8522
imp 8523 89
imp 8524 89
all 8525
imp 8526 89
imp 8527 89
all 8528
imp 8529 89
= 1384 2074
imp 8531 89
all 8532
imp 8533 89
imp 8534 89
imp 1383 8535
imp 8536 89
imp 8537 89
imp 8530 8538
imp 8539 89
imp 8540 89
all 8541
imp 8542 89
imp 945 8543
imp 8500 8544
imp 8545 89
imp 1625 8546
imp 8547 89
imp 8548 89
imp 8496 8549
imp 8550 89
imp 4661 393
imp 510 8516
all 8553
all 8554
imp 8555 547
imp 8556 89
imp 8557 89
imp 232 8558
imp 8559 89
imp 8560 89
all 8561
imp 8562 89
imp 8563 89
all 8564
imp 8565 89
= 2383 2074
imp 8567 89
all 8568
imp 8569 89
imp 8570 89
imp 2382 8571
imp 8572 89
imp 8573 89
imp 8566 8574
imp 8575 89
imp 8576 89
all 8577
imp 8578 89
imp 1605 8579
imp 8500 8580
imp 8581 89
imp 2364 8582
imp 8583 89
imp 8584 89
imp 8552 8585
imp 8586 89
imp 8587 2409
imp 8551 8588
imp 8495 8589
all 8590
all 8591
all 8592
all 8593
spec 2417 252 3377
spec 8594 127 8595
spec 8477 112 8596
spec 8360 5 8597
spec 8239 17 8598
spec 8180 1 8599
mp 2301 8600 3377
mp 8065 8601 3377
mp 8052 8602 3377
mp 8008 8603 3377
subst 1441 5 1 8604 6390
refl 304
law 8606
subst 8039 1 5 8605 8607
subst 8030 4857 6989 8038 8608
= 1 4857
mp 8005 3377 3377
intro 8611
intro 8612
mp 8007 3377 8613
intro 8614
dne 8615
= 2251 252
imp 8617 89
all 8618
imp 8619 89
= 2750 395
imp 8621 89
all 8622
imp 8623 89
imp 3347 191
imp 399 2089
all 8626
all 8627
imp 8628 436
imp 8629 89
imp 8630 89
imp 232 8631
imp 8632 89
imp 8633 89
all 8634
imp 8635 89
imp 8636 89
all 8637
imp 8638 89
imp 8639 8159
imp 8640 89
imp 8641 89
all 8642
imp 8643 89
imp 2284 8644
imp 8088 8645
imp 8646 89
imp 2771 8647
imp 8648 89
imp 8649 89
imp 8625 8650
imp 8651 89
imp 8652 308
imp 8624 8653
imp 8088 8654
imp 2146 191
imp 399 2168
all 8657
all 8658
imp 8659 436
imp 8660 89
imp 8661 89
imp 232 8662
imp 8663 89
imp 8664 89
all 8665
imp 8666 89
imp 8667 89
all 8668
imp 8669 89
= 330 512
imp 8671 89
all 8672
imp 8673 89
imp 8674 89
imp 451 8675
imp 8676 89
imp 8677 89
imp 8670 8678
imp 8679 89
imp 8680 89
all 8681
imp 8682 89
imp 387 8683
imp 2151 8684
imp 8685 89
imp 394 8686
imp 8687 89
imp 8688 89
imp 8656 8689
imp 8690 89
imp 8691 308
imp 4761 8692
imp 2151 8693
all 8694
spec 1831 252 3377
spec 8695 127 8696
spec 8655 17 8697
mp 2310 8698 3377
mp 8620 8699 3377
mp 8052 8700 3377
mp 499 8616 8701
subst 8610 304 17 8702 8607
subst 6247 304 6989 8609 8703
mp 8029 3377 8704
intro 8705
gen 8706
mp 8010 8028 8707
intro 8708
dne 8709
intro 8710
intro 8711
intro 8712
intro 8713
intro 8714
gen 8715
gen 8716
gen 8717
gen 8718
gen 8719
mp 2512 8004 8720
intro 8721
imp 1795 1642
all 8723
all 8724
= 2229 1800
imp 8726 89
all 8727
imp 8728 89
+ 1805 400
= 17 8730
imp 8731 89
all 8732
imp 8733 89
imp 8734 89
imp 8729 8735
imp 8736 89
imp 8737 89
imp 8725 8738
imp 8739 89
imp 8740 89
imp 232 8741
imp 8742 89
imp 8743 89
all 8744
imp 8745 89
imp 8746 89
all 8747
imp 8748 89
imp 1795 2327
all 8750
all 8751
= 2901 1800
imp 8753 89
all 8754
imp 8755 89
+ 1805 511
= 17 8757
imp 8758 89
all 8759
imp 8760 89
imp 8761 89
imp 8756 8762
imp 8763 89
imp 8764 89
imp 8752 8765
imp 8766 89
imp 8767 89
imp 232 8768
imp 8769 89
imp 8770 89
all 8771
imp 8772 89
imp 8773 89
all 8774
imp 8775 89
imp 8151 8110
imp 8777 89
imp 8778 89
all 8779
imp 8780 89
imp 1605 8781
imp 8088 8782
imp 8783 89
imp 2124 8784
imp 8785 89
imp 8786 89
imp 8124 8787
imp 8788 89
imp 8102 8159
imp 8790 89
imp 8791 89
all 8792
imp 8793 89
imp 2284 8794
imp 8088 8795
imp 8796 89
imp 3862 8797
imp 8798 89
imp 8799 89
imp 8084 8800
imp 8801 89
imp 8008 6247
imp 8802 8803
imp 8789 8804
imp 8083 8805
imp 8776 8806
imp 1795 2089
all 8808
all 8809
= 3033 1800
imp 8811 89
all 8812
imp 8813 89
+ 1805 1626
= 17 8815
imp 8816 89
all 8817
imp 8818 89
imp 8819 89
imp 8814 8820
imp 8821 89
imp 8822 89
imp 8810 8823
imp 8824 89
imp 8825 89
imp 232 8826
imp 8827 89
imp 8828 89
all 8829
imp 8830 89
imp 8831 89
all 8832
imp 8833 89
imp 2146 2123
imp 2279 2123
imp 2072 2168
all 8837
all 8838
imp 8839 4060
imp 8840 89
imp 8841 89
imp 232 8842
imp 8843 89
imp 8844 89
all 8845
imp 8846 89
imp 8847 89
all 8848
imp 8849 89
imp 8850 8221
imp 8851 89
imp 8852 89
all 8853
imp 8854 89
imp 2284 8855
imp 2151 8856
imp 8857 89
imp 8836 8858
imp 8859 89
imp 8860 89
imp 8835 8861
imp 8862 89
imp 2408 6986
imp 2250 8864
imp 8863 8865
imp 8198 8866
imp 8834 8867
all 8868
imp 1795 2168
all 8870
all 8871
= 3134 1800
imp 8873 89
all 8874
imp 8875 89
+ 1805 2311
= 17 8877
imp 8878 89
all 8879
imp 8880 89
imp 8881 89
imp 8876 8882
imp 8883 89
imp 8884 89
imp 8872 8885
imp 8886 89
imp 8887 89
imp 232 8888
imp 8889 89
imp 8890 89
all 8891
imp 8892 89
imp 8893 89
all 8894
imp 8895 89
imp 8896 8358
all 8897
all 8898
imp 1795 8283
all 8900
all 8901
= 3237 1800
imp 8903 89
all 8904
imp 8905 89
+ 1805 2073
= 17 8907
imp 8908 89
all 8909
imp 8910 89
imp 8911 89
imp 8906 8912
imp 8913 89
imp 8914 89
imp 8902 8915
imp 8916 89
imp 8917 89
imp 232 8918
imp 8919 89
imp 8920 89
all 8921
imp 8922 89
imp 8923 89
all 8924
imp 8925 89
imp 8926 8474
all 8927
all 8928
all 8929
imp 1795 8399
all 8931
all 8932
= 2094 1800
imp 8934 89
all 8935
imp 8936 89
+ 1805 309
= 17 8938
imp 8939 89
all 8940
imp 8941 89
imp 8942 89
imp 8937 8943
imp 8944 89
imp 8945 89
imp 8933 8946
imp 8947 89
imp 8948 89
imp 232 8949
imp 8950 89
imp 8951 89
all 8952
imp 8953 89
imp 8954 89
all 8955
imp 8956 89
= 2130 1626
imp 8958 89
imp 2128 8959
imp 8960 89
imp 8961 89
all 8962
imp 8963 89
imp 1605 8964
imp 8965 89
imp 2124 8966
imp 8967 89
imp 3123 393
= 3134 2074
imp 8970 89
all 8971
imp 8972 89
imp 8973 89
imp 3132 8974
imp 8975 89
imp 8976 89
imp 8566 8977
imp 8978 89
imp 8979 89
all 8980
imp 8981 89
imp 3128 8982
imp 8500 8983
imp 8984 89
imp 8969 8985
imp 8986 89
imp 8987 89
imp 8552 8988
imp 8989 89
imp 8990 2409
imp 8551 8991
imp 8968 8992
imp 8957 8993
all 8994
all 8995
all 8996
all 8997
imp 2072 8516
all 8999
all 9000
imp 9001 2111
imp 9002 89
imp 9003 89
imp 232 9004
imp 9005 89
imp 9006 89
all 9007
imp 9008 89
imp 9009 89
all 9010
imp 9011 89
= 2130 2311
imp 9013 89
imp 2128 9014
imp 9015 89
imp 9016 89
all 9017
imp 9018 89
imp 1605 9019
imp 9020 89
imp 2124 9021
imp 9022 89
= 3275 51
imp 9024 89
all 9025
imp 9026 89
imp 9027 505
= 217 2073
imp 9029 89
all 9030
imp 9031 89
v n17
* 5 9033
s 9034
+ 9035 1
= 9036 258
imp 9037 89
all 9038
imp 9039 89
+ 263 9034
= 127 9041
imp 9042 89
all 9043
imp 9044 89
imp 9045 89
imp 9040 9046
imp 9047 89
imp 251 9048
imp 1563 9049
all 9050
all 9051
imp 9052 1658
imp 9053 89
imp 9054 89
imp 232 9055
imp 9056 89
imp 9057 89
all 9058
imp 9059 89
imp 9060 89
all 9061
imp 9062 89
= 1384 2153
imp 9064 89
all 9065
imp 9066 89
imp 9067 89
imp 1383 9068
imp 9069 89
imp 9070 89
imp 9063 9071
imp 9072 89
imp 9073 89
all 9074
imp 9075 89
imp 945 9076
imp 9032 9077
imp 9078 89
imp 1625 9079
imp 9080 89
imp 9081 89
imp 9028 9082
imp 9083 89
imp 9027 393
imp 3226 393
imp 510 9049
all 9087
all 9088
imp 9089 547
imp 9090 89
imp 9091 89
imp 232 9092
imp 9093 89
imp 9094 89
all 9095
imp 9096 89
imp 9097 89
all 9098
imp 9099 89
= 3237 2153
imp 9101 89
all 9102
imp 9103 89
imp 9104 89
imp 3235 9105
imp 9106 89
imp 9107 89
imp 9100 9108
imp 9109 89
imp 9110 89
all 9111
imp 9112 89
imp 3231 9113
imp 9032 9114
imp 9115 89
imp 9086 9116
imp 9117 89
imp 9118 89
imp 9085 9119
imp 9120 89
imp 9121 2266
imp 9084 9122
imp 9023 9123
imp 9012 9124
all 9125
all 9126
all 9127
all 9128
all 9129
imp 2072 9049
all 9131
all 9132
imp 9133 2111
imp 9134 89
imp 9135 89
imp 232 9136
imp 9137 89
imp 9138 89
all 9139
imp 9140 89
imp 9141 89
all 9142
imp 9143 89
= 3348 51
imp 9145 89
all 9146
imp 9147 89
imp 9148 505
= 217 2152
imp 9150 89
all 9151
imp 9152 89
v n18
* 5 9154
s 9155
+ 9156 1
= 9157 258
imp 9158 89
all 9159
imp 9160 89
+ 263 9155
= 127 9162
imp 9163 89
all 9164
imp 9165 89
imp 9166 89
imp 9161 9167
imp 9168 89
imp 251 9169
imp 1563 9170
all 9171
all 9172
imp 9173 1658
imp 9174 89
imp 9175 89
imp 232 9176
imp 9177 89
imp 9178 89
all 9179
imp 9180 89
imp 9181 89
all 9182
imp 9183 89
= 1384 8268
imp 9185 89
all 9186
imp 9187 89
imp 9188 89
imp 1383 9189
imp 9190 89
imp 9191 89
imp 9184 9192
imp 9193 89
imp 9194 89
all 9195
imp 9196 89
imp 945 9197
imp 9153 9198
imp 9199 89
imp 1625 9200
imp 9201 89
imp 9202 89
imp 9149 9203
imp 9204 89
imp 9148 393
imp 510 9170
all 9207
all 9208
imp 9209 547
imp 9210 89
imp 9211 89
imp 232 9212
imp 9213 89
imp 9214 89
all 9215
imp 9216 89
imp 9217 89
all 9218
imp 9219 89
= 2229 8268
imp 9221 89
all 9222
imp 9223 89
imp 9224 89
imp 2228 9225
imp 9226 89
imp 9227 89
imp 9220 9228
imp 9229 89
imp 9230 89
all 9231
imp 9232 89
imp 2210 9233
imp 9153 9234
imp 9235 89
imp 2206 9236
imp 9237 89
imp 9238 89
imp 9206 9239
imp 9240 89
imp 9241 2266
imp 9205 9242
imp 2141 9243
imp 9144 9244
all 9245
all 9246
all 9247
all 9248
all 9249
all 9250
spec 2277 252 3377
spec 9251 127 9252
spec 9130 51 9253
spec 8998 252 9254
spec 8930 112 9255
spec 8899 17 9256
spec 8869 5 9257
spec 8807 1 9258
spec 1825 252 3377
mp 8749 9259 9260
mp 2301 9261 3377
mp 2362 9262 3377
mp 2404 9263 3377
mp 2408 9264 3377
intro 9265
intro 9266
intro 9267
intro 9268
gen 9269
gen 9270
gen 9271
gen 9272
gen 9273
gen 9274
mp 2418 8722 9275
intro 9276
imp 2146 89
imp 562 6247
imp 1117 9279
spec 214 17 3377
spec 9280 1 9281
imp 2182 89
all 9283
imp 399 8283
all 9285
all 9286
imp 9287 436
imp 9288 89
imp 9289 89
imp 232 9290
imp 9291 89
imp 9292 89
all 9293
imp 9294 89
imp 9295 89
all 9296
imp 9297 89
imp 9298 89
all 9299
imp 9300 89
spec 1449 309 3377
spec 9301 17 9302
+ 309 127
+ 9304 1
= 9305 112
imp 9306 89
all 9307
imp 9308 89
= 2750 112
imp 9310 89
all 9311
imp 9312 89
= 3947 17
imp 9313 9314
= 113 309
imp 9316 89
all 9317
imp 9318 89
imp 9319 393
imp 9320 89
imp 9315 9321
imp 9322 89
= 2142 127
imp 9324 89
all 9325
imp 9326 89
= 3942 112
imp 9327 9328
= 128 400
imp 9330 89
all 9331
imp 9332 89
imp 9333 505
imp 9334 89
imp 9329 9335
imp 9336 89
= 4753 127
imp 9338 89
all 9339
imp 9340 89
imp 9341 451
imp 9337 9342
= 2970 252
imp 9344 89
all 9345
imp 9346 89
= 4752 127
imp 9347 9348
= 1619 511
imp 9350 89
all 9351
imp 9352 89
imp 9353 393
imp 9354 89
imp 9349 9355
imp 9356 89
+ 3438 1
= 9358 252
imp 9359 89
all 9360
imp 9361 89
imp 9362 204
imp 9357 9363
all 9364
= 113 395
imp 9366 89
all 9367
imp 9368 89
= 18 252
imp 9369 9370
= 2251 112
imp 9372 89
all 9373
imp 9374 89
imp 9375 393
imp 9376 89
imp 9371 9377
imp 9378 89
= 159 395
imp 9380 89
all 9381
imp 9382 89
imp 9383 204
imp 9379 9384
all 9385
all 9386
spec 1851 17 3377
spec 9387 395 9388
spec 9365 5 9389
spec 9343 112 9390
mp 9323 9391 3377
* 395 5
+ 9393 1
= 9394 400
imp 9395 89
all 9396
imp 9397 89
+ 2311 400
= 169 9399
imp 9400 89
all 9401
imp 9402 89
imp 9403 2168
all 9404
all 9405
* 400 112
s 9407
+ 9408 1
+ 511 395
s 9410
* 9411 5
s 9412
= 9409 9413
imp 9414 89
all 9415
imp 9416 89
* 1 9413
+ 9418 9407
= 17 9419
imp 9420 89
all 9421
imp 9422 89
imp 9423 89
imp 9417 9424
imp 9425 89
imp 9426 89
imp 9406 9427
imp 9428 89
imp 9429 89
imp 232 9430
imp 9431 89
imp 9432 89
all 9433
imp 9434 89
imp 9435 89
all 9436
imp 9437 89
imp 2890 505
imp 8297 8342
imp 9440 89
imp 9441 89
all 9442
imp 9443 89
imp 2895 9444
imp 8267 9445
imp 9446 89
imp 9439 9447
imp 9448 89
imp 9449 89
imp 8262 9450
imp 9451 89
imp 4657 1344
imp 2719 8399
all 9454
all 9455
imp 9456 8140
imp 9457 89
imp 9458 89
imp 232 9459
imp 9460 89
imp 9461 89
all 9462
imp 9463 89
imp 9464 89
all 9465
imp 9466 89
imp 9467 8458
imp 9468 89
imp 9469 89
all 9470
imp 9471 89
imp 3027 9472
imp 8383 9473
imp 9474 89
imp 4203 9475
imp 9476 89
imp 9477 89
imp 9453 9478
imp 9479 89
+ 2073 511
= 169 9481
imp 9482 89
all 9483
imp 9484 89
imp 9485 8283
all 9486
all 9487
+ 1626 309
s 9489
* 9490 5
s 9491
= 330 9492
imp 9493 89
all 9494
imp 9495 89
* 1 9492
+ 9497 112
= 17 9498
imp 9499 89
all 9500
imp 9501 89
imp 9502 89
imp 9496 9503
imp 9504 89
imp 9505 89
imp 9488 9506
imp 9507 89
imp 9508 89
imp 232 9509
imp 9510 89
imp 9511 89
all 9512
imp 9513 89
imp 9514 89
all 9515
imp 9516 89
+ 400 252
+ 9518 1
= 9519 127
imp 9520 89
all 9521
imp 9522 89
imp 2899 9523
imp 9517 9524
imp 9480 9525
imp 8383 9526
imp 4661 2123
imp 3123 2123
imp 9001 4060
imp 9530 89
imp 9531 89
imp 232 9532
imp 9533 89
imp 9534 89
all 9535
imp 9536 89
imp 9537 89
all 9538
imp 9539 89
imp 9540 8977
imp 9541 89
imp 9542 89
all 9543
imp 9544 89
imp 3128 9545
imp 8500 9546
imp 9547 89
imp 9529 9548
imp 9549 89
imp 9550 89
imp 9528 9551
imp 9552 89
imp 399 8399
all 9554
all 9555
imp 9556 436
imp 9557 89
imp 9558 89
imp 232 9559
imp 9560 89
imp 9561 89
all 9562
imp 9563 89
imp 9564 89
all 9565
imp 9566 89
= 25 252
imp 9568 89
all 9569
imp 9570 89
imp 3031 9571
imp 9567 9572
imp 9553 9573
imp 8500 9574
all 9575
imp 3226 505
imp 9063 9108
imp 9578 89
imp 9579 89
all 9580
imp 9581 89
imp 3231 9582
imp 9032 9583
imp 9584 89
imp 9577 9585
imp 9586 89
imp 9587 89
imp 9028 9588
imp 9589 89
imp 399 8516
all 9591
all 9592
imp 9593 436
imp 9594 89
imp 9595 89
imp 232 9596
imp 9597 89
imp 9598 89
all 9599
imp 9600 89
imp 9601 89
all 9602
imp 9603 89
imp 3132 956
imp 9604 9605
imp 9590 9606
imp 9032 9607
all 9608
all 9609
imp 399 9049
all 9611
all 9612
imp 9613 436
imp 9614 89
imp 9615 89
imp 232 9616
imp 9617 89
imp 9618 89
all 9619
imp 9620 89
imp 9621 89
all 9622
imp 9623 89
imp 9624 1853
imp 9205 9625
imp 9153 9626
all 9627
all 9628
all 9629
spec 1860 400 3377
spec 9630 309 9631
spec 9610 17 9632
spec 9576 3969 9633
spec 9527 4019 9634
mp 8267 9635 3377
mp 9452 9636 3377
imp 2719 8283
all 9638
all 9639
imp 9640 8140
imp 9641 89
imp 9642 89
imp 232 9643
imp 9644 89
imp 9645 89
all 9646
imp 9647 89
imp 9648 89
all 9649
imp 9650 89
s 5570
+ 9652 1
= 9653 9492
imp 9654 89
all 9655
imp 9656 89
+ 9497 5570
= 17 9658
imp 9659 89
all 9660
imp 9661 89
imp 9662 89
imp 9657 9663
imp 9664 89
imp 9665 89
imp 9488 9666
imp 9667 89
imp 9668 89
imp 232 9669
imp 9670 89
imp 9671 89
all 9672
imp 9673 89
imp 9674 89
all 9675
imp 9676 89
imp 9651 9677
+ 2152 395
= 169 9679
imp 9680 89
all 9681
imp 9682 89
imp 9683 8399
all 9684
all 9685
s 5571
+ 9687 1
+ 2311 127
s 9689
* 9690 5
s 9691
= 9688 9692
imp 9693 89
all 9694
imp 9695 89
* 1 9692
+ 9697 5571
= 17 9698
imp 9699 89
all 9700
imp 9701 89
imp 9702 89
imp 9696 9703
imp 9704 89
imp 9705 89
imp 9686 9706
imp 9707 89
imp 9708 89
imp 232 9709
imp 9710 89
imp 9711 89
all 9712
imp 9713 89
imp 9714 89
all 9715
imp 9716 89
imp 9567 9717
all 9718
imp 2939 2168
all 9720
all 9721
imp 9722 2958
imp 9723 89
imp 9724 89
imp 232 9725
imp 9726 89
imp 9727 89
all 9728
imp 9729 89
imp 9730 89
all 9731
imp 9732 89
imp 3072 8283
all 9734
all 9735
imp 9736 3555
imp 9737 89
imp 9738 89
imp 232 9739
imp 9740 89
imp 9741 89
all 9742
imp 9743 89
imp 9744 89
all 9745
imp 9746 89
+ 4225 395
= 169 9748
imp 9749 89
all 9750
imp 9751 89
imp 9752 8516
all 9753
all 9754
+ 2073 127
s 9756
* 9757 5
s 9758
= 1523 9759
imp 9760 89
all 9761
imp 9762 89
* 1 9759
+ 9764 1521
= 17 9765
imp 9766 89
all 9767
imp 9768 89
imp 9769 89
imp 9763 9770
imp 9771 89
imp 9772 89
imp 9755 9773
imp 9774 89
imp 9775 89
imp 232 9776
imp 9777 89
imp 9778 89
all 9779
imp 9780 89
imp 9781 89
all 9782
imp 9783 89
imp 9604 9784
all 9785
all 9786
imp 9747 9787
imp 1517 9049
all 9789
all 9790
imp 9791 1541
imp 9792 89
imp 9793 89
imp 232 9794
imp 9795 89
imp 9796 89
all 9797
imp 9798 89
imp 9799 89
all 9800
imp 9801 89
imp 9624 9802
all 9803
all 9804
imp 9567 9805
all 9806
spec 1558 400 3377
spec 9807 395 9808
spec 9788 252 9809
mp 9733 9810 3377
spec 9719 112 9811
spec 9678 1 9812
mp 2182 9813 3377
mp 9438 9637 9814
imp 1383 9398
imp 9398 1383
imp 9817 89
imp 9816 9818
* 395 252
+ 9820 1
= 9821 400
imp 9822 89
imp 2288 9823
imp 9824 89
imp 9825 89
all 9826
imp 9827 89
imp 2284 9828
imp 9829 89
imp 8836 9830
imp 9831 89
imp 2205 2279
* 309 395
+ 9834 1
= 9835 511
imp 9836 89
imp 8070 9837
imp 9838 89
imp 9839 89
all 9840
imp 9841 89
imp 2210 9842
imp 9843 89
imp 9833 9844
imp 9845 89
* 309 5
+ 9847 1
= 9848 511
imp 9849 89
all 9850
imp 9851 89
imp 2382 9852
imp 9852 2382
imp 9854 89
imp 9853 9855
imp 9856 89
imp 9846 9857
imp 2210 9858
+ 5567 1
= 9860 1626
imp 9861 89
imp 8185 9862
imp 9863 89
imp 9864 89
all 9865
imp 9866 89
imp 2895 9867
imp 9868 89
imp 8320 9869
imp 9870 89
* 400 5
+ 9872 1
= 9873 1626
imp 9874 89
all 9875
imp 9876 89
imp 204 9877
imp 9877 204
imp 9879 89
imp 9878 9880
imp 9881 89
imp 9871 9882
imp 2895 9883
all 9884
= 1950 2311
imp 9886 89
imp 1949 9887
imp 9888 89
imp 9889 89
all 9890
imp 9891 89
imp 499 9892
imp 9893 89
imp 506 9894
imp 9895 89
= 2007 2311
imp 9897 89
all 9898
imp 9899 89
imp 204 9900
imp 9900 204
imp 9902 89
imp 9901 9903
imp 9904 89
imp 9896 9905
imp 499 9906
all 9907
all 9908
spec 2021 309 3377
spec 9909 252 9910
spec 9885 127 9911
spec 9859 1 9912
imp 9747 308
imp 9567 308
all 9915
spec 835 400 3377
imp 1253 308
imp 5405 9918
spec 7969 216 7970
spec 9919 400 9920
spec 102 51 3377
mp 5405 9921 9922
mp 8267 9923 3377
mp 3027 9917 9924
spec 9916 395 9925
spec 9914 252 9926
mp 9733 9927 3377
mp 2284 9913 9928
mp 9832 9929 3377
mp 9816 3377 3377
intro 9931
intro 9932
mp 9819 9930 9933
intro 9934
dne 9935
= 128 127
imp 9937 89
all 9938
imp 9939 89
imp 8261 1344
= 2383 1627
imp 9942 89
all 9943
imp 9944 89
imp 9945 89
imp 2382 9946
imp 9947 89
imp 9948 89
imp 9651 9949
imp 9950 89
imp 9951 89
all 9952
imp 9953 89
imp 1605 9954
imp 8267 9955
imp 9956 89
imp 2124 9957
imp 9958 89
imp 9959 89
imp 9941 9960
imp 9961 89
imp 4657 2123
imp 2072 8399
all 9964
all 9965
imp 9966 4060
imp 9967 89
imp 9968 89
imp 232 9969
imp 9970 89
imp 9971 89
all 9972
imp 9973 89
imp 9974 89
all 9975
imp 9976 89
= 2094 2312
imp 9978 89
all 9979
imp 9980 89
imp 9981 89
imp 2993 9982
imp 9983 89
imp 9984 89
imp 9977 9985
imp 9986 89
imp 9987 89
all 9988
imp 9989 89
imp 2284 9990
imp 8383 9991
imp 9992 89
imp 8836 9993
imp 9994 89
imp 9995 89
imp 9963 9996
imp 9997 89
= 1619 252
imp 9999 89
all 10000
imp 10001 89
imp 9651 2382
imp 10002 10003
imp 9998 10004
imp 2284 10005
imp 4661 2279
imp 2939 8516
all 10008
all 10009
= 330 2944
imp 10011 89
all 10012
imp 10013 89
+ 2949 112
= 17 10015
imp 10016 89
all 10017
imp 10018 89
imp 10019 89
imp 10014 10020
imp 10021 89
imp 10022 89
imp 10010 10023
imp 10024 89
imp 10025 89
imp 232 10026
imp 10027 89
imp 10028 89
all 10029
imp 10030 89
imp 10031 89
all 10032
imp 10033 89
= 2229 2074
imp 10035 89
all 10036
imp 10037 89
imp 10038 89
imp 2228 10039
imp 10040 89
imp 10041 89
imp 10034 10042
imp 10043 89
imp 10044 89
all 10045
imp 10046 89
imp 2210 10047
imp 8500 10048
imp 10049 89
imp 9833 10050
imp 10051 89
imp 10052 89
imp 10007 10053
imp 10054 89
imp 9567 2993
imp 2261 10056
imp 10055 10057
imp 2210 10058
all 10059
= 2901 2153
imp 10061 89
all 10062
imp 10063 89
imp 10064 89
imp 2899 10065
imp 10066 89
imp 10067 89
imp 9063 10068
imp 10069 89
imp 10070 89
all 10071
imp 10072 89
imp 2895 10073
imp 9032 10074
imp 10075 89
imp 9439 10076
imp 10077 89
imp 10078 89
imp 9028 10079
imp 10080 89
imp 9604 2228
imp 956 10082
imp 10081 10083
imp 2895 10084
all 10085
all 10086
imp 9624 562
imp 956 10088
imp 9205 10089
imp 945 10090
all 10091
all 10092
all 10093
spec 2038 400 3377
spec 10094 127 10095
spec 10087 112 10096
spec 10060 112 10097
spec 10006 1 10098
= 0 127
imp 10100 89
= 2 252
imp 10102 89
all 10103
imp 10104 89
spec 6182 127 6183
spec 97 127 3377
mp 10105 10106 10107
imp 297 1344
= 304 1627
imp 10110 89
all 10111
imp 10112 89
imp 10113 89
imp 1306 10114
imp 10115 89
imp 10116 89
imp 9651 10117
imp 10118 89
imp 10119 89
all 10120
imp 10121 89
imp 1302 10122
imp 8267 10123
imp 10124 89
imp 10109 10125
imp 10126 89
imp 10127 89
imp 9941 10128
imp 10129 89
imp 4657 191
= 304 2312
imp 10132 89
all 10133
imp 10134 89
imp 10135 89
imp 1306 10136
imp 10137 89
imp 10138 89
imp 9567 10139
imp 10140 89
imp 10141 89
all 10142
imp 10143 89
imp 1302 10144
imp 8383 10145
imp 10146 89
imp 1710 10147
imp 10148 89
imp 10149 89
imp 10131 10150
imp 10151 89
imp 10152 191
spec 1733 400 3377
spec 10153 112 10154
imp 191 2123
= 169 2312
imp 10157 89
all 10158
imp 10159 89
imp 10160 89
imp 204 10161
imp 10162 89
imp 10163 89
imp 9977 10164
imp 10165 89
imp 10166 89
all 10167
imp 10168 89
imp 308 10169
imp 8383 10170
imp 10171 89
imp 10156 10172
imp 10173 89
imp 10174 89
imp 9963 10175
imp 10176 89
subst 10177 127 0 3377 3377
mp 10130 10155 10178
mp 1344 3377 10179
intro 10180
subst 191 0 127 3377 6188
mp 2123 10181 10182
intro 10183
mp 10101 10108 10184
mp 1605 10099 10185
mp 9962 10186 3377
spec 92 112 3377
mp 9940 10187 10188
mp 2182 10189 3377
mp 1383 9936 10190
mp 9398 9815 10191
mp 9309 9392 10192
mp 8019 3377 10193
intro 10194
gen 10195
mp 9284 9303 10196
intro 10197
dne 10198
mp 121 3377 10199
intro 10200
subst 204 0 17 7413 7976
mp 121 3377 10202
intro 10203
mp 1338 10201 10204
intro 10205
dne 10206
mp 121 9282 10207
imp 8670 89
all 10209
spec 9301 1 9302
= 113 252
imp 10212 89
all 10213
imp 10214 89
imp 2382 10215
imp 8334 10216
imp 9998 10217
imp 8383 10218
imp 2993 2261
imp 9567 10220
imp 10055 10221
imp 8500 10222
all 10223
imp 2228 956
imp 9604 10225
imp 10081 10226
imp 9032 10227
all 10228
all 10229
spec 9630 127 9631
spec 10230 112 10231
spec 10224 5 10232
spec 10219 1 10233
mp 8267 10234 3377
mp 9962 10235 3377
mp 8670 10236 3377
mp 9817 3377 3377
intro 10238
intro 10239
mp 9819 9930 10240
intro 10241
dne 10242
= 9409 533
imp 10244 89
all 10245
imp 10246 89
+ 538 9407
= 17 10248
imp 10249 89
all 10250
imp 10251 89
imp 10252 89
imp 10247 10253
imp 10254 89
imp 10255 89
imp 2213 10256
imp 10257 89
imp 10258 89
imp 232 10259
imp 10260 89
imp 10261 89
all 10262
imp 10263 89
imp 10264 89
all 10265
imp 10266 89
imp 8297 2899
imp 9940 10268
imp 9480 10269
imp 3027 10270
imp 9567 3031
imp 9571 10272
imp 9553 10273
imp 3128 10274
all 10275
imp 9604 3132
imp 956 10277
imp 9590 10278
imp 3231 10279
all 10280
all 10281
spec 10094 309 10095
spec 10282 17 10283
spec 10276 17 10284
spec 10271 4019 10285
mp 2895 10286 6192
mp 9452 10287 3377
mp 6283 10288 6503
imp 1069 8283
all 10290
all 10291
* 511 127
s 10293
+ 10294 1
* 329 5
s 10296
= 10295 10297
imp 10298 89
all 10299
imp 10300 89
* 1 10297
+ 10302 10293
= 17 10303
imp 10304 89
all 10305
imp 10306 89
imp 10307 89
imp 10301 10308
imp 10309 89
imp 10310 89
imp 10292 10311
imp 10312 89
imp 10313 89
imp 232 10314
imp 10315 89
imp 10316 89
all 10317
imp 10318 89
imp 10319 89
all 10320
imp 10321 89
mp 9315 3377 3377
intro 10323
intro 10324
mp 9322 3377 10325
intro 10326
dne 10327
imp 9319 89
imp 1117 89
imp 10330 562
spec 206 17 3377
spec 10331 395 10332
mp 9320 3377 3377
intro 10334
intro 10335
mp 9322 3377 10336
intro 10337
dne 10338
mp 9319 10339 3377
mp 393 3377 10340
intro 10341
mp 10329 10333 10342
mp 9313 10328 10343
+ 2073 309
= 169 10345
imp 10346 89
all 10347
imp 10348 89
imp 10349 8283
all 10350
all 10351
+ 1626 252
s 10353
* 10354 5
s 10355
= 9653 10356
imp 10357 89
all 10358
imp 10359 89
* 1 10356
+ 10361 5570
= 17 10362
imp 10363 89
all 10364
imp 10365 89
imp 10366 89
imp 10360 10367
imp 10368 89
imp 10369 89
imp 10352 10370
imp 10371 89
imp 10372 89
imp 232 10373
imp 10374 89
imp 10375 89
all 10376
imp 10377 89
imp 10378 89
all 10379
imp 10380 89
imp 8334 10381
spec 9719 5 9811
spec 10382 1 10383
mp 8670 10384 3377
subst 10322 3947 17 10344 10385
mp 10267 10289 10386
mp 9398 10243 10387
mp 1383 10237 10388
mp 8014 3377 10389
intro 10390
gen 10391
mp 10210 10211 10392
intro 10393
dne 10394
mp 451 3377 10395
intro 10396
subst 3711 1 0 3377 3720
subst 562 0 1 10398 7716
mp 451 3377 10399
intro 10400
mp 192 10397 10401
intro 10402
dne 10403
mp 451 10208 10404
intro 10405
= 2970 5
imp 10407 89
all 10408
imp 10409 89
imp 10410 89
imp 10411 8185
spec 486 309 3377
spec 10412 51 10413
mp 9278 10414 3377
mp 2151 10406 10415
mp 1934 3377 10416
intro 10417
mp 2262 3377 3377
intro 10419
intro 10420
mp 2264 3377 10421
intro 10422
dne 10423
imp 297 393
= 304 512
imp 10426 89
all 10427
imp 10428 89
imp 10429 89
imp 1306 10430
imp 10431 89
imp 10432 89
imp 2224 10433
imp 10434 89
imp 10435 89
all 10436
imp 10437 89
imp 1302 10438
imp 2151 10439
imp 10440 89
imp 10425 10441
imp 10442 89
imp 10443 89
imp 2204 10444
imp 10445 89
imp 8261 191
imp 9298 10117
imp 10448 89
imp 10449 89
all 10450
imp 10451 89
imp 1302 10452
imp 8267 10453
imp 10454 89
imp 1710 10455
imp 10456 89
imp 10457 89
imp 10447 10458
imp 10459 89
imp 10460 191
spec 1733 309 3377
spec 10461 5 10462
= 169 1627
imp 10464 89
all 10465
imp 10466 89
imp 10467 89
imp 204 10468
imp 10469 89
imp 10470 89
imp 8297 10471
imp 10472 89
imp 10473 89
all 10474
imp 10475 89
imp 308 10476
imp 8267 10477
imp 10478 89
imp 3883 10479
imp 10480 89
imp 10481 89
imp 8262 10482
imp 10483 89
subst 10484 395 0 3377 3377
mp 10446 10463 10485
subst 1441 5 0 10486 6390
spec 97 252 3377
subst 2993 0 5 10487 10488
mp 2261 10424 10489
subst 3711 1 0 10490 3720
imp 297 505
imp 2182 10433
imp 10493 89
imp 10494 89
all 10495
imp 10496 89
imp 1302 10497
imp 2151 10498
imp 10499 89
imp 10492 10500
imp 10501 89
imp 10502 89
imp 2147 10503
imp 10504 89
spec 10461 17 10462
imp 191 1344
imp 9651 10471
imp 10508 89
imp 10509 89
all 10510
imp 10511 89
imp 308 10512
imp 8267 10513
imp 10514 89
imp 10507 10515
imp 10516 89
imp 10517 89
imp 9941 10518
imp 10519 89
= 2130 0
imp 10521 89
imp 2128 10522
imp 10523 89
imp 10524 89
all 10525
imp 10526 89
imp 1605 10527
imp 10528 89
imp 2124 10529
imp 10530 89
= 9394 0
imp 10532 89
imp 2288 10533
imp 10534 89
imp 10535 89
all 10536
imp 10537 89
imp 2284 10538
imp 10539 89
imp 2771 10540
imp 10541 89
imp 10542 191
spec 2067 127 3377
spec 10543 112 10544
= 9821 5
imp 10546 89
imp 2288 10547
imp 10548 89
imp 10549 89
all 10550
imp 10551 89
imp 2284 10552
imp 10553 89
imp 8836 10554
imp 10555 89
subst 10556 395 0 3377 3377
mp 10531 10545 10557
subst 10520 112 0 10558 3377
mp 10505 10506 10559
subst 6247 0 1 10491 10560
mp 1934 3377 10561
intro 10562
mp 2889 10418 10563
intro 10564
dne 10565
mp 1934 3377 10566
intro 10567
imp 9298 8342
imp 10569 89
imp 10570 89
all 10571
imp 10572 89
imp 2895 10573
imp 8267 10574
imp 10575 89
imp 2891 10576
imp 10577 89
imp 10578 89
imp 10447 10579
imp 10580 89
imp 10581 191
imp 8261 10582
= 330 2312
imp 10584 89
all 10585
imp 10586 89
imp 10587 89
imp 451 10588
imp 10589 89
imp 10590 89
imp 9567 10591
imp 10592 89
imp 10593 89
all 10594
imp 10595 89
imp 387 10596
imp 8383 10597
imp 10598 89
imp 394 10599
imp 10600 89
imp 10601 89
imp 10131 10602
imp 10603 89
imp 10604 191
imp 4657 10605
all 10606
spec 1738 309 3377
spec 10607 395 10608
spec 10583 5 10609
mp 2146 10610 3377
mp 2250 10611 3377
subst 1441 5 0 10612 6390
subst 2993 0 5 10613 10488
mp 2261 10424 10614
subst 3711 1 0 10615 3720
imp 9298 9949
imp 10617 89
imp 10618 89
all 10619
imp 10620 89
imp 1605 10621
imp 8267 10622
imp 10623 89
imp 2860 10624
imp 10625 89
imp 10626 89
imp 10447 10627
imp 10628 89
imp 10629 191
imp 8261 10630
spec 10607 112 10608
spec 10631 17 10632
mp 2146 10633 3377
mp 2203 10634 3377
subst 6247 0 1 10616 10635
mp 1934 3377 10636
intro 10637
mp 9278 10568 10638
intro 10639
dne 10640
intro 10641
intro 10642
intro 10643
intro 10644
intro 10645
gen 10646
gen 10647
gen 10648
gen 10649
gen 10650
gen 10651
gen 10652
gen 10653
mp 2278 9277 10654
intro 10655
imp 393 297
* 17 0
+ 10658 1
= 10659 0
imp 10660 89
imp 1000 10661
imp 10662 89
imp 10663 89
all 10664
imp 10665 89
imp 387 10666
imp 10667 89
imp 10657 10668
imp 10669 89
= 1950 0
imp 10671 89
imp 1949 10672
imp 10673 89
imp 10674 89
all 10675
imp 10676 89
imp 499 10677
imp 10678 89
imp 506 10679
imp 10680 89
= 2007 0
imp 10682 89
imp 1949 10683
imp 10684 89
imp 10685 89
all 10686
imp 10687 89
imp 499 10688
imp 10689 89
imp 1413 10690
imp 10691 89
imp 10692 104
imp 10681 10693
= 147 0
imp 10695 89
imp 1926 10696
imp 10697 89
imp 10698 89
all 10699
imp 10700 89
imp 945 10701
imp 10702 89
imp 2437 10703
imp 10704 89
= 1928 0
imp 10706 89
imp 1926 10707
imp 10708 89
imp 10709 89
all 10710
imp 10711 89
imp 945 10712
imp 10713 89
imp 1345 10714
imp 10715 89
imp 10716 104
imp 10705 10717
all 10718
all 10694
all 10720
spec 2053 0 3377
spec 10721 5 10722
spec 10719 1 10723
spec 10694 0 10724
mp 2065 10725 3377
intro 6188
mp 10657 3377 10727
* 5 0
+ 10729 0
= 10730 0
imp 10731 89
imp 387 10732
imp 10733 89
spec 10664 0 3377
mp 387 3377 3377
+ 10658 0
= 10737 1
= 10737 3843
mul0 5
law 10740
refl 10730
law 10742
subst 10739 10729 0 10741 10743
subst 10738 6400 0 6402 10744
mp 10731 10736 10745
intro 10746
mp 10734 10735 10747
intro 10748
intro 10749
mp 10667 10728 10750
intro 10751
mp 10670 10726 10752
intro 10753
gen 10754
gen 10755
mp 2068 10656 10756
intro 10757
mp 1958 3377 3377
intro 10759
intro 10760
mp 1960 3377 10761
intro 10762
dne 10763
mp 499 10764 7721
= 147 252
imp 10766 89
imp 1926 10767
imp 10768 89
imp 10769 89
all 10770
imp 10771 89
imp 945 10772
imp 10773 89
imp 2437 10774
mp 10773 3377 3377
intro 10776
intro 10777
mp 10775 3377 10778
intro 10779
dne 10780
mp 1344 3377 7419
intro 10782
mp 7403 7410 10783
mp 945 10781 10784
= 112 17
imp 10786 187
+ 1917 5
= 10788 252
imp 10789 89
imp 1069 10790
imp 10791 89
= 330 395
imp 10793 89
all 10794
imp 10795 89
+ 2129 17
= 10797 395
imp 10798 89
imp 10796 10799
imp 10800 89
= 2424 395
imp 10802 89
imp 2128 10803
imp 10804 89
= 127 112
imp 10806 1935
imp 10807 89
imp 10805 10808
imp 10801 10809
= 563 309
imp 10811 89
all 10812
imp 10813 89
+ 9820 112
= 10815 309
imp 10816 89
imp 10814 10817
imp 10818 89
= 9394 309
imp 10820 89
imp 2288 10821
imp 10822 89
= 252 5
imp 6247 89
imp 10824 10825
imp 10826 89
imp 10823 10827
imp 10819 10828
all 10829
= 330 400
imp 10831 89
all 10832
imp 10833 89
+ 9834 17
= 10835 400
imp 10836 89
imp 10834 10837
imp 10838 89
= 9848 400
imp 10840 89
imp 8070 10841
imp 10842 89
= 395 5
imp 10844 1935
imp 10845 89
imp 10843 10846
imp 10839 10847
all 10848
all 10849
= 330 511
imp 10851 89
all 10852
imp 10853 89
+ 9407 17
= 10855 511
imp 10856 89
imp 10854 10857
imp 10858 89
= 9873 511
imp 10860 89
imp 8185 10861
imp 10862 89
imp 10863 1937
imp 10859 10864
all 10865
all 10866
all 10867
= 1918 1626
imp 10869 89
imp 1916 10870
imp 10871 89
= 1928 1626
imp 10873 89
imp 1926 10874
imp 10875 89
imp 10876 1937
imp 10872 10877
all 10878
all 10879
all 10880
all 10881
spec 1944 252 3377
spec 10882 127 10883
spec 10868 112 10884
spec 10850 5 10885
spec 10830 17 10886
spec 10810 1 10887
mp 10792 10888 3377
mp 10769 10889 3377
mp 10786 3377 3377
intro 10891
intro 10892
mp 10787 10890 10893
intro 10894
dne 10895
intro 10896
mp 10766 3377 3377
intro 10898
intro 10899
mp 10768 3377 10900
intro 10901
dne 10902
mp 10766 10897 10903
intro 10904
mp 1926 3377 3377
intro 10906
intro 10907
mp 10768 3377 10908
intro 10909
dne 10910
mp 1926 10905 10911
intro 10912
mp 10769 10913 3377
mp 10786 3377 10914
intro 10915
gen 10916
mp 10771 10785 10917
intro 10918
dne 10919
intro 10920
mp 1951 3377 3377
intro 10922
intro 10923
mp 1953 3377 10924
intro 10925
dne 10926
mp 1951 10921 10927
intro 10928
mp 1949 3377 3377
intro 10930
intro 10931
mp 1953 3377 10932
intro 10933
dne 10934
mp 1949 10929 10935
intro 10936
mp 1954 10937 3377
mp 37 3377 10938
intro 10939
gen 10940
mp 1956 10765 10941
intro 10942
dne 10943
mp 104 3377 10944
intro 10945
mp 1413 3377 3377
intro 10947
intro 10948
mp 2047 3377 10949
intro 10950
dne 10951
mp 505 10952 3377
subst 3711 1 0 10953 3720
mp 506 3377 3377
intro 10955
intro 10956
mp 1960 3377 10957
intro 10958
dne 10959
mp 505 10960 3377
subst 1934 0 1 10954 10961
mp 104 3377 10962
intro 10963
mp 1338 10946 10964
intro 10965
dne 10966
intro 10967
intro 10968
gen 10969
gen 10970
gen 10971
gen 10972
mp 2054 10758 10973
intro 10974
imp 1623 89
imp 2305 1344
imp 2719 2327
all 10978
all 10979
imp 10980 8140
imp 10981 89
imp 10982 89
imp 232 10983
imp 10984 89
imp 10985 89
all 10986
imp 10987 89
imp 10988 89
all 10989
imp 10990 89
imp 10991 2391
imp 10992 89
imp 10993 89
all 10994
imp 10995 89
imp 1605 10996
imp 2310 10997
imp 10998 89
imp 2124 10999
imp 11000 89
imp 11001 89
imp 10977 11002
imp 11003 89
imp 2451 1383
imp 1836 11005
imp 11004 11006
imp 1605 11007
imp 2310 11008
imp 3347 2123
imp 2092 4060
imp 11011 89
imp 11012 89
imp 232 11013
imp 11014 89
imp 11015 89
all 11016
imp 11017 89
imp 11018 89
all 11019
imp 11020 89
imp 11021 8159
imp 11022 89
imp 11023 89
all 11024
imp 11025 89
imp 2284 11026
imp 8088 11027
imp 11028 89
imp 8836 11029
imp 11030 89
imp 11031 89
imp 11010 11032
imp 11033 89
imp 399 2327
all 11035
all 11036
imp 11037 436
imp 11038 89
imp 11039 89
imp 232 11040
imp 11041 89
imp 11042 89
all 11043
imp 11044 89
imp 11045 89
all 11046
imp 11047 89
imp 11048 2382
imp 9571 11049
imp 11034 11050
imp 2284 11051
imp 8088 11052
all 11053
imp 2182 2237
imp 11055 89
imp 11056 89
all 11057
imp 11058 89
imp 2210 11059
imp 2151 11060
imp 11061 89
imp 8263 11062
imp 11063 89
imp 11064 89
imp 2147 11065
imp 11066 89
imp 8639 2993
imp 956 11068
imp 11067 11069
imp 2210 11070
imp 2151 11071
all 11072
all 11073
= 1384 1627
imp 11075 89
all 11076
imp 11077 89
imp 11078 89
imp 1383 11079
imp 11080 89
imp 11081 89
imp 8297 11082
imp 11083 89
imp 11084 89
all 11085
imp 11086 89
imp 945 11087
imp 8267 11088
imp 11089 89
imp 1625 11090
imp 11091 89
imp 11092 89
imp 8262 11093
imp 11094 89
imp 8670 562
imp 956 11096
imp 11095 11097
imp 945 11098
imp 8267 11099
all 11100
all 11101
all 11102
spec 2031 127 3377
spec 11103 112 11104
spec 11074 17 11105
spec 11054 5 11106
spec 11009 1 11107
= 2251 5
imp 11109 89
all 11110
imp 11111 89
imp 11112 89
imp 11113 2128
spec 486 127 3377
spec 11114 51 11115
mp 10976 11116 3377
mp 1618 11108 11117
mp 945 11118 3377
mp 1690 11119 3377
mp 956 11120 3377
mp 1512 11121 3377
mp 562 3377 11122
intro 11123
imp 236 527
all 11125
all 11126
imp 11127 343
imp 11128 89
imp 11129 89
imp 232 11130
imp 11131 89
imp 11132 89
all 11133
imp 11134 89
imp 11135 89
all 11136
imp 11137 89
imp 236 1642
all 11139
all 11140
imp 11141 343
imp 11142 89
imp 11143 89
imp 232 11144
imp 11145 89
imp 11146 89
all 11147
imp 11148 89
imp 11149 89
all 11150
imp 11151 89
imp 11152 721
spec 723 127 3377
spec 11153 1 11154
imp 1069 1642
all 11156
all 11157
= 563 10297
imp 11159 89
all 11160
imp 11161 89
+ 10302 127
= 17 11163
imp 11164 89
all 11165
imp 11166 89
imp 11167 89
imp 11162 11168
imp 11169 89
imp 11170 89
imp 11158 11171
imp 11172 89
imp 11173 89
imp 232 11174
imp 11175 89
imp 11176 89
all 11177
imp 11178 89
imp 11179 89
all 11180
imp 11181 89
= 25 0
imp 11183 89
all 11184
imp 11185 89
spec 2033 5 3377
imp 2305 191
imp 11048 2391
imp 11189 89
imp 11190 89
all 11191
imp 11192 89
imp 1605 11193
imp 2310 11194
imp 11195 89
imp 2860 11196
imp 11197 89
imp 11198 89
imp 11188 11199
imp 11200 89
imp 11201 191
imp 2305 11202
= 330 401
imp 11204 89
all 11205
imp 11206 89
imp 11207 89
imp 451 11208
imp 11209 89
imp 11210 89
imp 8639 11211
imp 11212 89
imp 11213 89
all 11214
imp 11215 89
imp 387 11216
imp 8088 11217
imp 11218 89
imp 394 11219
imp 11220 89
imp 11221 89
imp 8625 11222
imp 11223 89
imp 11224 191
imp 3347 11225
all 11226
spec 1738 127 3377
spec 11227 112 11228
spec 11203 17 11229
mp 1623 11230 3377
mp 1690 11231 3377
subst 121 17 0 11232 3377
mp 11186 11187 11233
subst 11182 5 0 11234 3377
mp 11138 11155 11235
subst 3711 1 51 11236 3720
subst 1383 51 1 11237 3377
mp 562 3377 11238
intro 11239
mp 10976 11124 11240
intro 11241
dne 11242
intro 11243
intro 11244
intro 11245
intro 11246
gen 11247
gen 11248
gen 11249
gen 11250
gen 11251
mp 2039 10975 11252
intro 11253
spec 214 1 3377
spec 213 0 11255
mp 1306 11256 3377
mp 97 11257 7976
intro 11258
gen 11259
mp 2034 11254 11260
intro 11261
imp 11201 11193
imp 1605 11263
imp 2310 11264
imp 11224 11216
imp 387 11266
imp 8088 11267
all 11268
spec 478 127 3377
spec 11269 112 11270
spec 11265 17 11271
mp 1618 11272 3377
mp 945 11273 3377
mp 1690 11274 3377
imp 108 1117
imp 8019 11276
all 11277
spec 125 5 3377
spec 11278 1 11279
spec 123 127 11280
imp 2440 1481
imp 11282 89
imp 11283 89
imp 232 11284
imp 11285 89
imp 11286 89
all 11287
imp 11288 89
imp 11289 89
all 11290
imp 11291 89
= 128 252
imp 11293 89
all 11294
imp 11295 89
= 1384 1568
imp 11297 89
all 11298
imp 11299 89
+ 1573 252
= 17 11301
imp 11302 89
all 11303
imp 11304 89
imp 11305 89
imp 11300 11306
imp 11307 89
imp 11308 89
imp 2330 11309
imp 11310 89
imp 11311 89
imp 232 11312
imp 11313 89
imp 11314 89
all 11315
imp 11316 89
imp 11317 89
all 11318
imp 11319 89
imp 10991 121
imp 11320 11321
imp 11296 11322
imp 2210 11323
= 1619 395
imp 11325 89
all 11326
imp 11327 89
= 563 2724
imp 11329 89
all 11330
imp 11331 89
+ 2729 127
= 17 11333
imp 11334 89
all 11335
imp 11336 89
imp 11337 89
imp 11332 11338
imp 11339 89
imp 11340 89
imp 8127 11341
imp 11342 89
imp 11343 89
imp 232 11344
imp 11345 89
imp 11346 89
all 11347
imp 11348 89
imp 11349 89
all 11350
imp 11351 89
imp 11021 108
imp 11352 11353
imp 11328 11354
imp 2895 11355
all 11356
= 563 2097
imp 11358 89
all 11359
imp 11360 89
+ 2102 127
= 17 11362
imp 11363 89
all 11364
imp 11365 89
imp 11366 89
imp 11361 11367
imp 11368 89
imp 11369 89
imp 8839 11370
imp 11371 89
imp 11372 89
imp 232 11373
imp 11374 89
imp 11375 89
all 11376
imp 11377 89
imp 11378 89
all 11379
imp 11380 89
imp 2224 108
imp 11381 11382
imp 9375 11383
imp 3027 11384
all 11385
all 11386
imp 8286 1582
imp 11388 89
imp 11389 89
imp 232 11390
imp 11391 89
imp 11392 89
all 11393
imp 11394 89
imp 11395 89
all 11396
imp 11397 89
imp 8334 108
imp 11398 11399
imp 132 11400
imp 3128 11401
all 11402
all 11403
all 11404
spec 1613 252 3377
spec 11405 17 11406
spec 11387 112 11407
spec 11357 5 11408
spec 11324 1 11409
spec 9919 252 9920
mp 5405 11411 9922
mp 2310 11412 3377
mp 2284 11410 11413
mp 1836 11414 3377
mp 11292 11415 3377
mp 1669 11416 3377
mp 108 11281 11417
mp 1383 11418 3377
intro 11419
mp 1673 3377 3377
intro 11421
intro 11422
mp 1675 3377 11423
intro 11424
dne 11425
mp 1673 11420 11426
intro 11427
mp 1383 3377 3377
intro 11429
intro 11430
mp 1675 3377 11431
intro 11432
dne 11433
mp 1383 11428 11434
intro 11435
mp 1676 3377 3377
intro 11437
intro 11438
mp 1678 3377 11439
intro 11440
dne 11441
mp 1676 11436 11442
intro 11443
mp 1669 3377 3377
intro 11445
intro 11446
mp 1678 3377 11447
intro 11448
dne 11449
mp 1669 11444 11450
intro 11451
mp 1679 11452 3377
mp 9571 3377 11453
intro 11454
gen 11455
mp 1681 11275 11456
intro 11457
dne 11458
intro 11459
intro 11460
intro 11461
intro 11462
intro 11463
gen 11464
gen 11465
gen 11466
gen 11467
gen 11468
mp 2032 11262 11469
intro 11470
all 1952
imp 11472 89
= 2007 934
imp 11474 89
all 11475
imp 11476 89
= 147 1917
imp 11478 89
all 11479
imp 11480 89
+ 1917 1
= 11482 5
imp 11483 89
all 11484
imp 11485 89
= 147 5
imp 11487 89
all 11488
imp 11489 89
imp 11486 11490
imp 11481 11491
= 2424 17
imp 11493 89
all 11494
imp 11495 89
= 2424 5
imp 11497 89
all 11498
imp 11499 89
imp 108 11500
imp 11496 11501
all 11502
spec 125 70 3377
spec 11503 69 11504
spec 11492 112 11505
= 147 1927
imp 11507 89
all 11508
imp 11509 89
imp 108 11510
imp 9940 11511
* 252 17
+ 11513 1
* 252 5
= 11514 11515
imp 11516 89
all 11517
imp 11518 89
imp 108 11519
imp 10002 11520
all 11521
* 395 17
+ 11523 1
= 11524 148
imp 11525 89
all 11526
imp 11527 89
imp 108 11528
imp 9375 11529
all 11530
all 11531
spec 157 17 3377
spec 11532 17 11533
spec 11522 1 11534
spec 11512 5 11535
mp 6283 11536 6503
mp 204 11537 3377
mp 11477 11506 11538
imp 1932 89
all 11540
imp 11541 89
imp 945 11542
imp 11543 89
imp 1345 11544
imp 11545 89
all 1930
imp 11547 89
imp 11546 11548
= 1862 395
imp 11550 89
imp 1000 11551
imp 11552 89
imp 11553 89
all 11554
imp 11555 89
imp 387 11556
imp 11557 89
imp 394 11558
imp 11559 89
all 11551
imp 11561 89
imp 11560 11562
all 11563
spec 1983 112 3377
spec 11564 17 11565
spec 11549 5 11566
mp 1961 11567 3377
mp 11473 11539 11568
intro 11569
mp 2012 3377 11570
= 563 127
imp 11572 89
all 11573
imp 11574 89
spec 181 112 3377
= 563 148
imp 11577 89
all 11578
imp 11579 89
= 1384 146
imp 11581 89
all 11582
imp 11583 89
= 1384 5
imp 11585 89
all 11586
imp 11587 89
imp 11490 11588
imp 11584 11589
= 2383 17
imp 11591 89
all 11592
imp 11593 89
= 2383 5
imp 11595 89
all 11596
imp 11597 89
imp 108 11598
imp 11594 11599
all 11600
spec 125 329 3377
spec 11601 70 11602
spec 11590 112 11603
* 112 168
+ 11605 1
= 11606 148
imp 11607 89
all 11608
imp 11609 89
= 563 11605
imp 11611 89
all 11612
imp 11613 89
* 127 329
= 1384 11615
imp 11616 89
all 11617
imp 11618 89
+ 11615 1
= 11620 5
imp 11621 89
all 11622
imp 11623 89
imp 11624 11588
imp 11619 11625
spec 11601 1997 11602
spec 11626 70 11627
* 127 6
= 1384 11629
imp 11630 89
all 11631
imp 11632 89
imp 11546 11633
imp 945 11634
= 2383 1997
imp 11636 89
all 11637
imp 11638 89
imp 11560 11639
imp 387 11640
all 11641
spec 2005 112 3377
spec 11642 17 11643
spec 11635 5 11644
mp 499 11645 3377
mp 1961 11646 3377
mp 11614 11628 11647
= 330 5
imp 11649 89
all 11650
imp 11651 89
= 11620 1927
imp 11653 89
all 11654
imp 11655 89
imp 11652 11656
imp 9940 11657
spec 11522 6 11534
spec 11658 1 11659
mp 6283 11660 6503
imp 204 89
spec 486 1 3377
spec 485 5 11663
mp 11662 11664 3377
mp 186 11661 11665
mp 11610 11648 11666
mp 11580 11604 11667
mp 2011 11668 3377
mp 11575 11576 11669
intro 11670
dne 11671
intro 11672
mp 2013 11571 11673
intro 11674
intro 11675
intro 11676
gen 11677
gen 11678
gen 11679
gen 11680
mp 2022 11471 11681
intro 11682
mp 1975 3377 3377
intro 11684
intro 11685
mp 1977 3377 11686
intro 11687
dne 11688
mp 387 11689 3377
+ 5 934
s 11691
+ 11692 1
= 11693 11605
imp 11694 89
all 11695
imp 11696 89
= 563 11692
imp 11698 89
all 11699
imp 11700 89
+ 17 1917
s 11702
= 1384 11703
imp 11704 89
all 11705
imp 11706 89
+ 11703 1
= 11708 5
imp 11709 89
all 11710
imp 11711 89
imp 11712 11588
imp 11707 11713
+ 1 69
s 11715
spec 11601 11716 11602
spec 11714 1997 11717
= 329 11716
= 420 1
imp 11720 11588
spec 110 329 3377
spec 11721 11716 11722
= 420 193
= 1020 1
+ 1 1307
= 1 11691
= 11691 8
= 882 798
spec 66 17 3377
spec 11729 5 11730
refl 11715
law 11732
subst 11728 69 1307 11731 11733
subst 11727 11715 11726 11734 11733
+ 1307 1
* 17 112
+ 11737 1
+ 1 11737
= 11738 11739
spec 15 1307 3377
spec 11740 1 11741
= 1020 13
refl 1862
law 11744
subst 11743 69 1307 11731 11745
subst 11725 11736 11726 11742 11746
subst 11725 11726 11715 11735 11747
= 1 1020
subst 11749 1862 112 3377 11745
subst 6986 1862 11715 11748 11750
refl 329
law 11752
subst 11724 112 11715 11751 11753
mp 11719 11723 11754
mp 11701 11718 11755
+ 112 934
+ 11757 1
= 11758 11605
imp 11759 89
all 11760
imp 11761 89
= 11693 11757
imp 11763 89
all 11764
imp 11765 89
+ 127 1917
= 11708 11767
imp 11768 89
all 11769
imp 11770 89
+ 11767 1
= 11772 5
imp 11773 89
all 11774
imp 11775 89
imp 11776 11712
imp 11771 11777
+ 112 2129
s 11779
+ 11780 1
= 11781 17
imp 11782 89
all 11783
imp 11784 89
= 11781 5
imp 11786 89
all 11787
imp 11788 89
imp 108 11789
imp 11785 11790
all 11791
+ 17 69
spec 125 11716 3377
spec 11792 11793 11794
spec 11778 1997 11795
= 1950 934
imp 11797 89
all 11798
imp 11799 89
= 169 127
imp 11801 89
all 11802
imp 11803 89
+ 127 5
= 11708 11805
imp 11806 89
all 11807
imp 11808 89
imp 11486 11809
imp 11804 11810
s 1425
+ 11812 1
= 11813 1037
imp 11814 89
all 11815
imp 11816 89
imp 108 11817
imp 1916 11818
all 11819
spec 1995 1 3377
spec 1994 17 11821
spec 11820 69 11822
spec 11811 69 11823
mp 1000 11824 3377
spec 92 69 3377
mp 11800 11825 11826
mp 11766 11796 11827
= 11793 1997
= 11757 1
imp 11830 11776
spec 110 11793 3377
spec 11831 1997 11832
+ 1307 17
= 1 11605
= 11605 1
* 17 4857
+ 51 17
* 112 11838
= 11839 1
+ 17 1307
= 113 3673
spec 15 17 3377
spec 11842 1307 11843
+ 4995 69
+ 5679 934
= 11846 1
= 11757 113
refl 11793
law 11849
subst 11848 69 1307 11731 11850
+ 1 934
= 11846 11852
refl 11845
law 11854
subst 11853 4995 17 5684 11855
subst 11847 11793 11841 11851 11856
spec 5696 5 5703
subst 11840 11845 11841 11857 11858
subst 11840 11841 11834 11844 11859
= 11605 882
= 8031 1
+ 17 0
s 11863
= 11864 193
add0 5
law 11866
refl 7056
law 11868
subst 11865 3855 5 11867 11869
addS 5 0
law 11871
subst 11862 7056 6 11870 11872
subst 8032 6989 6 11873 8037
subst 6987 6989 4857 8035 11874
refl 1997
law 11876
subst 11861 6 4857 11875 11877
subst 11836 11837 11834 11860 11878
subst 11835 1997 11834 11879 11877
subst 11830 11841 11834 11844 11851
subst 11830 11834 1997 11880 11881
mp 11829 11833 11882
mp 11762 11828 11883
mp 11697 11756 11884
intro 11885
mp 1863 3377 3377
intro 11887
intro 11888
mp 1865 3377 11889
intro 11890
dne 11891
mp 1863 11886 11892
intro 11893
mp 1000 11894 7984
intro 11895
mp 1866 11896 3377
mp 11614 3377 11897
intro 11898
gen 11899
mp 1868 11690 11900
intro 11901
dne 11902
intro 11903
intro 11904
gen 11905
gen 11906
gen 11907
mp 2006 11683 11908
intro 11909
+ 420 17
+ 11911 1
= 11912 135
imp 11913 89
all 11914
imp 11915 89
= 1986 11911
imp 11917 89
all 11918
imp 11919 89
+ 252 112
s 11921
+ 11922 1
+ 531 112
= 11923 11924
imp 11925 89
all 11926
imp 11927 89
+ 11924 1
= 11929 5
imp 11930 89
all 11931
imp 11932 89
= 11923 5
imp 11934 89
all 11935
imp 11936 89
imp 11933 11937
imp 11928 11938
+ 1525 1
= 11940 17
imp 11941 89
all 11942
imp 11943 89
= 11940 5
imp 11945 89
all 11946
imp 11947 89
imp 108 11948
imp 11944 11949
all 11950
+ 329 5
s 135
spec 125 11953 3377
spec 11951 11952 11954
spec 11939 25 11955
= 11953 11952
= 1985 1
imp 11958 11937
spec 110 11953 3377
spec 11959 11952 11960
= 1 11911
s 128
= 563 11963
spec 11 112 3377
spec 11964 5 11965
refl 11952
law 11967
subst 11962 11952 11953 11966 11968
mp 11957 11961 11969
mp 11920 11956 11970
= 1384 127
imp 11972 89
all 11973
imp 11974 89
= 11929 11805
imp 11976 89
all 11977
imp 11978 89
imp 121 11979
imp 11975 11980
= 2383 252
imp 11982 89
all 11983
imp 11984 89
+ 748 17
+ 11986 1
= 11987 1037
imp 11988 89
all 11989
imp 11990 89
imp 108 11991
imp 11985 11992
all 11993
= 2094 112
imp 11995 89
all 11996
imp 11997 89
+ 2093 17
+ 11999 1
= 12000 135
imp 12001 89
all 12002
imp 12003 89
imp 108 12004
imp 11998 12005
all 12006
all 12007
spec 144 329 3377
spec 12008 17 12009
spec 11994 5 12010
spec 11981 1 12011
mp 840 12012 3377
mp 108 12013 3377
mp 11916 11971 12014
intro 12015
intro 12016
gen 12017
gen 12018
gen 12019
gen 12020
mp 1996 11910 12021
intro 12022
imp 1889 89
all 12024
imp 393 3978
= 1896 252
imp 12027 89
all 12028
imp 12029 89
imp 12030 89
imp 292 12031
imp 12032 89
imp 387 12033
imp 12034 89
imp 12026 12035
imp 12036 89
imp 12037 89
all 12038
imp 12039 89
spec 1911 17 3377
spec 12040 5 12041
spec 1952 1 3377
= 11482 252
imp 12044 89
imp 1926 12045
imp 12046 89
imp 12047 89
all 12048
imp 12049 89
imp 945 12050
imp 12051 89
imp 1625 12052
imp 12053 89
imp 1344 3978
+ 5698 5
= 12056 252
imp 12057 89
all 12058
imp 12059 89
imp 12060 89
imp 1949 12061
imp 12062 89
imp 945 12063
imp 12064 89
imp 12055 12065
imp 12066 89
imp 12067 1951
imp 12054 12068
= 11514 395
imp 12070 89
imp 2128 12071
imp 12072 89
imp 12073 89
all 12074
imp 12075 89
imp 1605 12076
imp 12077 89
imp 2364 12078
imp 12079 89
imp 2123 3940
+ 4019 5
= 12082 395
imp 12083 89
all 12084
imp 12085 89
imp 12086 89
imp 1926 12087
imp 12088 89
imp 1605 12089
imp 12090 89
imp 12081 12091
imp 12092 89
imp 12093 1929
imp 12080 12094
all 12095
= 1950 309
imp 12097 89
imp 1949 12098
imp 12099 89
imp 12100 89
all 12101
imp 12102 89
imp 499 12103
imp 12104 89
imp 506 12105
imp 12106 89
imp 505 3959
= 1878 309
imp 12109 89
all 12110
imp 12111 89
imp 12112 89
imp 1000 12113
imp 12114 89
imp 499 12115
imp 12116 89
imp 12108 12117
imp 12118 89
imp 12119 11550
imp 12107 12120
all 12121
all 12122
spec 1973 112 3377
spec 12123 17 12124
spec 12096 5 12125
spec 12069 1 12126
mp 1961 12127 3377
mp 1889 12128 3377
mp 1863 12043 12129
intro 12130
mp 11473 3377 12131
intro 12132
gen 12133
mp 12025 12042 12134
intro 12135
dne 12136
intro 12137
gen 12138
gen 12139
gen 12140
mp 1984 12023 12141
intro 12142
imp 12067 1954
imp 12054 12144
imp 945 12145
imp 12093 1932
imp 12080 12147
imp 1605 12148
all 12149
imp 12119 11553
imp 12107 12151
imp 499 12152
all 12153
all 12154
spec 1967 112 3377
spec 12155 17 12156
spec 12150 5 12157
spec 12146 1 12158
mp 499 12159 7721
mp 1961 12160 3377
mp 1889 12161 3377
mp 1865 12162 11889
intro 12163
dne 12164
mp 1863 3377 12165
intro 12166
mp 1877 3377 3377
intro 12168
intro 12169
mp 1888 3377 12170
intro 12171
dne 12172
mp 505 12173 3377
spec 3 1 3377
= 934 1
* 0 5
spec 49 5 3377
= 934 4866
refl 69
law 12180
subst 12179 17 0 3377 12181
subst 12176 12177 0 12178 12182
subst 11743 69 0 12183 11745
subst 11725 2 1 12175 12184
subst 11725 1 112 12174 12185
mp 1863 3377 12186
intro 12187
mp 1338 12167 12188
intro 12189
dne 12190
intro 12191
intro 12192
gen 12193
gen 12194
gen 12195
gen 12196
mp 1974 12143 12197
intro 12198
mp 499 10764 3377
= 1020 127
imp 12201 89
imp 11804 12202
imp 12203 89
+ 5698 17
= 12205 252
imp 12206 89
all 12207
imp 12208 89
imp 12209 89
imp 11804 12210
imp 12211 89
imp 1916 12207
imp 12213 89
= 2130 395
imp 12215 89
imp 2128 12216
imp 12217 89
= 5 17
imp 12219 89
imp 6247 12220
+ 11515 1
= 12222 395
imp 12223 89
imp 2128 12224
imp 12225 89
= 127 5
imp 12227 1935
imp 12228 89
imp 12226 12229
imp 10801 12230
spec 10830 1 10886
spec 12231 17 12232
mp 10792 12233 3377
mp 12214 12234 3377
mp 12219 3377 3377
intro 12236
intro 12237
mp 12221 12235 12238
intro 12239
dne 12240
subst 12218 5 17 12241 3377
intro 12242
mp 1916 3377 3377
mp 12206 12244 3377
intro 12245
mp 12214 12243 12246
mp 1922 3377 12247
intro 12248
gen 12249
mp 12208 3377 12250
intro 12251
dne 12252
intro 12253
mp 12209 3377 3377
intro 12255
intro 12256
mp 12211 3377 12257
intro 12258
dne 12259
mp 12209 12254 12260
intro 12261
mp 11804 3377 3377
intro 12263
intro 12264
mp 12211 3377 12265
intro 12266
dne 12267
mp 11804 12262 12268
intro 12269
= 5 127
imp 1344 12271
imp 945 12212
imp 12273 89
imp 12272 12274
mp 12273 3377 3377
intro 12276
intro 12277
mp 12275 3377 12278
intro 12279
dne 12280
mp 945 12281 3377
mp 12212 12270 12282
intro 12283
mp 1951 12284 10927
intro 12285
mp 1949 12286 10935
intro 12287
mp 1954 12288 3377
mp 12204 3377 12289
intro 12290
gen 12291
mp 1956 12200 12292
intro 12293
dne 12294
intro 12295
intro 12296
intro 12297
gen 12298
gen 12299
gen 12300
gen 12301
mp 1968 12199 12302
intro 12303
imp 4550 89
all 12305
spec 923 127 3377
= 304 329
imp 12308 89
all 12309
imp 12310 89
= 304 420
imp 12312 89
all 12313
imp 12314 89
imp 1698 308
imp 12315 12316
spec 7969 168 7970
spec 12317 127 12318
spec 7973 17 7974
mp 5219 12320 7716
mp 12311 12319 12321
intro 12244
intro 12323
mp 1921 3377 12324
intro 12325
dne 12326
mp 1916 12322 12327
mp 1605 12307 12328
= 127 17
imp 1933 89
imp 12330 12331
imp 12332 89
= 563 6
imp 12334 89
all 12335
imp 12336 89
* 193 127
+ 12338 112
= 12339 395
imp 12340 89
imp 12337 12341
imp 12342 89
* 193 17
+ 12344 5
= 12345 395
imp 12346 89
imp 173 12347
imp 12348 89
= 1619 112
imp 12350 89
all 12351
imp 12352 89
imp 2382 4109
imp 11112 12354
spec 214 127 3377
spec 12355 17 12356
= 330 168
imp 12358 89
all 12359
imp 12360 89
* 6 112
+ 12362 17
= 12363 309
+ 58 127
= 12365 309
imp 12366 562
imp 12364 12367
imp 12361 12368
= 563 329
imp 12370 89
all 12371
imp 12372 89
* 168 5
+ 12374 112
= 12375 400
* 168 1
+ 12377 252
= 12378 400
imp 12379 204
imp 12376 12380
imp 12373 12381
all 12382
= 1384 420
imp 12384 89
all 12385
imp 12386 89
+ 10296 127
= 12388 511
= 617 511
imp 12390 204
imp 12389 12391
imp 12387 12392
all 12393
all 12394
= 598 1626
= 601 1626
imp 12397 204
imp 12396 12398
imp 597 12399
all 12400
all 12401
all 12402
= 598 2311
= 601 2311
imp 12405 204
imp 12404 12406
imp 597 12407
all 12408
all 12409
all 12410
all 12411
spec 610 395 3377
spec 12412 1 12413
spec 12403 5 12414
spec 12395 112 12415
spec 12383 17 12416
spec 12369 127 12417
mp 173 12418 3377
mp 12346 12419 3377
mp 12340 12420 3377
mp 12353 12357 12421
= 1384 168
imp 12423 89
all 12424
imp 12425 89
* 6 252
+ 12427 127
= 12428 309
+ 58 17
= 12430 309
imp 12431 2382
imp 12429 12432
imp 12426 12433
= 2383 329
imp 12435 89
all 12436
imp 12437 89
+ 12374 252
= 12439 400
+ 12377 112
= 12441 400
imp 12442 204
imp 12440 12443
imp 12438 12444
all 12445
= 2094 420
imp 12447 89
all 12448
imp 12449 89
+ 10296 395
= 12451 511
imp 12452 12391
imp 12450 12453
all 12454
all 12455
spec 12403 112 12414
spec 12456 5 12457
spec 12446 127 12458
spec 12434 17 12459
mp 12337 12460 3377
mp 12340 12461 3377
mp 12346 12462 3377
mp 10215 12422 12463
mp 12330 3377 12464
+ 12338 5
= 12339 12466
= 2801 42
imp 12468 12330
= 2929 13
imp 12470 10824
all 12471
spec 46 112 3377
spec 12472 5 12473
spec 12469 12338 12474
= 12428 1
= 309 1
= 12363 12430
refl 127
law 12479
subst 3940 127 17 12464 12480
refl 12345
law 12482
subst 12478 17 127 12481 12483
= 1 12363
subst 12485 12345 395 3377 12483
subst 12477 12345 12466 12484 12486
subst 12476 395 12466 12487 3377
mp 12467 12475 12488
mp 1933 12465 12489
intro 12490
intro 12491
mp 12346 3377 3377
intro 12493
intro 12494
mp 12348 3377 12495
intro 12496
dne 12497
mp 12346 12492 12498
intro 12499
mp 173 3377 3377
intro 12501
intro 12502
mp 12348 3377 12503
intro 12504
dne 12505
mp 173 12500 12506
intro 12507
+ 798 17
= 12509 309
imp 12510 89
imp 11652 12511
imp 12512 89
subst 12513 252 193 3377 3377
mp 12349 12508 12514
intro 12515
mp 12340 3377 3377
intro 12517
intro 12518
mp 12342 3377 12519
intro 12520
dne 12521
mp 12340 12516 12522
intro 12523
mp 12337 3377 3377
intro 12525
intro 12526
mp 12342 3377 12527
intro 12528
dne 12529
mp 12337 12524 12530
intro 12531
* 1 252
+ 12533 127
= 12534 309
imp 12535 89
imp 11588 12536
imp 12537 89
subst 12538 252 193 3377 3377
mp 12343 12532 12539
mp 12333 3377 12540
intro 12541
gen 12542
mp 12306 12329 12543
intro 12544
dne 12545
intro 12546
intro 12547
gen 12548
gen 12549
gen 12550
gen 12551
gen 12552
gen 12553
mp 1945 12304 12554
intro 12555
= 1862 127
imp 12557 89
imp 1000 12558
imp 12559 89
imp 12560 89
all 12561
imp 12562 89
imp 12563 89
all 12564
imp 12565 89
imp 308 12566
spec 1874 5 3377
spec 12567 1 12568
spec 6182 1 6183
mp 97 12570 7976
subst 191 0 1 3377 6188
mp 191 3377 12572
intro 12573
mp 6180 12571 12574
mp 308 12569 12575
imp 12025 89
imp 12067 89
all 12578
imp 12579 89
spec 12578 1 3377
imp 1954 12067
imp 1932 12093
all 12583
imp 11553 12119
all 12585
all 12586
spec 1893 112 3377
spec 12587 17 12588
spec 12584 5 12589
spec 12582 1 12590
mp 1866 12591 3377
mp 1889 12581 12592
intro 12593
mp 12580 3377 12594
intro 12595
gen 12596
mp 1868 3377 12597
intro 12598
dne 12599
mp 12577 3377 12600
intro 12601
gen 12602
mp 1871 12576 12603
intro 12604
dne 12605
mp 1910 3377 12606
intro 12607
= 5 5
imp 191 12609
+ 59 17
= 12611 17
imp 12612 89
all 12613
imp 12614 89
imp 12615 89
imp 186 12616
imp 12617 89
imp 308 12618
imp 12619 89
imp 12610 12620
imp 12621 89
spec 1908 5 3377
intro 6390
mp 12610 3377 12624
spec 6696 1 6697
mp 308 12626 3377
mp 6179 12627 10398
intro 12628
dne 12629
intro 12630
mp 12619 12625 12631
intro 12632
mp 12622 12623 12633
intro 12634
mp 1910 3377 12635
intro 12636
mp 192 12608 12637
intro 12638
dne 12639
gen 12640
gen 12641
mp 1912 12556 12642
intro 12643
mp 1877 3377 7990
mp 1000 3377 7984
spec 1880 5 3377
mp 1863 12647 11892
intro 12648
mp 1882 12646 12649
intro 12650
intro 12651
mp 1886 12645 12652
intro 12653
intro 12654
gen 12655
gen 12656
gen 12657
gen 12658
mp 1894 12644 12659
intro 12660
spec 923 1 3377
mp 308 12662 3377
imp 2044 89
all 12664
imp 12665 89
= 1862 252
imp 12667 89
imp 1000 12668
imp 12669 89
imp 12670 89
all 12671
imp 12672 89
imp 12673 89
all 12674
imp 12675 89
subst 1441 5 193 3377 6390
= 7 168
imp 12678 89
all 12679
imp 12680 89
+ 12377 5
= 12682 127
imp 12683 89
all 12684
imp 12685 89
imp 12686 89
imp 12681 12687
imp 12688 89
imp 12689 89
all 12690
spec 735 1 3377
spec 734 17 12692
= 7 420
imp 12694 89
all 12695
imp 12696 89
+ 10296 1
= 12698 252
imp 12699 89
imp 12697 12700
imp 12701 89
imp 12702 89
all 12703
imp 12704 89
imp 12705 89
all 12706
imp 12707 89
= 7 531
imp 12709 89
all 12710
imp 12711 89
+ 421 1
= 12713 395
imp 12714 89
imp 12712 12715
imp 12716 89
imp 12717 89
all 12718
imp 12719 89
imp 12720 89
all 12721
imp 12722 89
spec 12721 1 3377
imp 615 12684
imp 12725 89
spec 12703 5 3377
mp 615 3377 3377
mp 12683 12728 3377
intro 12729
mp 12726 12727 12730
intro 12731
mp 12705 12724 12732
intro 12733
mp 12723 3377 12734
intro 12735
gen 12736
mp 12685 3377 12737
intro 12738
dne 12739
intro 12740
mp 12686 3377 3377
intro 12742
intro 12743
mp 12688 3377 12744
intro 12745
dne 12746
mp 12686 12741 12747
intro 12748
mp 12681 3377 3377
intro 12750
intro 12751
mp 12688 3377 12752
intro 12753
dne 12754
mp 12681 12749 12755
intro 12756
mp 12689 12757 3377
mp 12708 3377 12758
intro 12759
gen 12760
mp 12691 12693 12761
intro 12762
dne 12763
subst 12676 193 5 12677 12764
mp 12666 3377 12765
intro 12766
gen 12767
mp 196 12663 12768
intro 12769
dne 12770
intro 12771
gen 12772
gen 12773
mp 1875 12661 12774
intro 12775
imp 1694 89
imp 1698 89
imp 12778 562
spec 490 17 3377
spec 12779 5 12780
= 1384 17
imp 12782 89
all 12783
imp 12784 89
imp 108 11588
imp 12785 12786
spec 11601 1 11602
spec 12787 112 12788
imp 2451 11588
imp 840 12790
imp 11004 12791
imp 1605 12792
imp 2310 12793
imp 11048 11598
imp 12785 12795
imp 11034 12796
imp 2284 12797
imp 8088 12798
all 12799
= 2094 5
imp 12801 89
all 12802
imp 12803 89
imp 8639 12804
imp 1694 12805
imp 11067 12806
imp 2210 12807
imp 2151 12808
all 12809
all 12810
imp 8670 1698
imp 1694 12812
imp 11095 12813
imp 945 12814
imp 8267 12815
all 12816
all 12817
all 12818
spec 1707 127 3377
spec 12819 112 12820
spec 12811 17 12821
spec 12800 5 12822
spec 12794 1 12823
mp 1618 12824 3377
spec 7969 1 7970
spec 7968 112 12826
imp 2451 308
imp 11048 308
all 12829
spec 835 127 3377
spec 9919 127 9920
mp 5405 12832 9922
mp 1618 12833 3377
mp 1605 12831 12834
spec 12830 5 12835
spec 12828 1 12836
mp 1512 12837 3377
mp 308 12827 12838
mp 562 12839 3377
mp 945 12825 12840
mp 1690 12841 3377
mp 1694 12842 3377
mp 1512 12843 3377
mp 1698 12789 12844
mp 562 12845 3377
mp 11575 11576 12846
intro 12847
mp 12777 12781 12848
intro 12849
intro 12850
intro 12851
intro 12852
gen 12853
gen 12854
gen 12855
gen 12856
gen 12857
mp 1861 12776 12858
intro 12859
+ 5 112
+ 12861 1
+ 17 112
= 12862 12863
imp 12864 89
all 12865
imp 12866 89
= 19 135
imp 12868 89
all 12869
imp 12870 89
imp 12871 956
spec 166 1 3377
spec 165 5 12873
spec 12872 17 12874
= 159 12863
imp 12876 89
all 12877
imp 12878 89
= 12862 135
imp 12880 89
all 12881
imp 12882 89
+ 17 127
+ 12884 1
= 12885 133
imp 12886 89
all 12887
imp 12888 89
= 134 5
imp 12890 89
all 12891
imp 12892 89
= 12885 5
imp 12894 89
all 12895
imp 12896 89
imp 12893 12897
imp 12889 12898
+ 5 17
+ 112 252
+ 12901 1
= 12902 17
imp 12903 89
all 12904
imp 12905 89
= 12902 5
imp 12907 89
all 12908
imp 12909 89
imp 108 12910
imp 12906 12911
all 12912
spec 125 42 3377
spec 12913 25 12914
spec 12899 12900 12915
= 42 25
= 12861 1
imp 12918 12897
spec 110 42 3377
spec 12919 25 12920
spec 11842 1 11843
subst 3681 25 42 12922 3698
mp 12917 12921 12923
mp 12883 12916 12924
= 128 12863
imp 12926 89
all 12927
imp 12928 89
= 134 252
imp 12930 89
all 12931
imp 12932 89
imp 3690 12893
imp 12933 12934
+ 11921 1
= 12936 17
imp 12937 89
all 12938
imp 12939 89
= 12936 5
imp 12941 89
all 12942
imp 12943 89
imp 108 12944
imp 12940 12945
all 12946
spec 125 25 3377
spec 12947 112 12948
spec 12935 12900 12949
mp 1846 12950 3377
= 112 12900
imp 6986 3690
spec 110 112 3377
spec 12953 12900 12954
spec 11842 5 11843
= 1 1425
= 113 135
imp 12958 89
all 12959
imp 12960 89
= 128 133
imp 12962 89
all 12963
imp 12964 89
imp 12893 1117
imp 12965 12966
spec 6218 25 6219
spec 12967 112 12968
= 25 25
spec 12959 1 3377
mp 12970 12971 3698
intro 12972
mp 12961 12969 12973
mp 1846 12974 3377
mp 1836 3705 12975
refl 18
law 12977
subst 12957 18 112 12976 12978
subst 6986 18 12900 12956 12979
mp 12952 12955 12980
mp 12929 12951 12981
mp 12879 12925 12982
mp 12867 12875 12983
intro 12984
intro 12985
gen 12986
gen 12987
gen 12988
gen 12989
mp 1852 12860 12990
intro 12991
imp 1306 89
spec 485 0 11663
= 169 17
imp 12995 89
all 12996
imp 12997 89
spec 181 5 3377
= 330 127
imp 13000 89
all 13001
imp 13002 89
imp 1117 11652
imp 13003 13004
= 563 17
imp 13006 89
all 13007
imp 13008 89
imp 108 1698
imp 13009 13010
all 13011
spec 125 6 3377
spec 13012 17 13013
spec 13005 5 13014
imp 1795 325
all 13016
all 13017
= 1384 1800
imp 13019 89
all 13020
imp 13021 89
+ 1805 252
= 17 13023
imp 13024 89
all 13025
imp 13026 89
imp 13027 89
imp 13022 13028
imp 13029 89
imp 13030 89
imp 13018 13031
imp 13032 89
imp 13033 89
imp 232 13034
imp 13035 89
imp 13036 89
all 13037
imp 13038 89
imp 13039 89
all 13040
imp 13041 89
= 7 51
imp 13043 89
all 13044
imp 13045 89
imp 1795 416
all 13047
all 13048
imp 13049 1814
imp 13050 89
imp 13051 89
imp 232 13052
imp 13053 89
imp 13054 89
all 13055
imp 13056 89
imp 13057 89
all 13058
imp 13059 89
imp 13060 11652
imp 1795 13061
imp 584 13062
imp 499 13063
imp 495 13064
imp 2479 11588
imp 1694 13066
imp 8052 13067
imp 1605 13068
imp 2310 13069
all 13070
all 13071
= 1384 401
imp 13073 89
all 13074
imp 13075 89
imp 13076 89
imp 1383 13077
imp 13078 89
imp 13079 89
imp 8102 13080
imp 13081 89
imp 13082 89
all 13083
imp 13084 89
imp 945 13085
imp 8088 13086
imp 13087 89
imp 1625 13088
imp 13089 89
imp 13090 89
imp 8084 13091
imp 13092 89
imp 11048 1698
imp 1694 13094
imp 13093 13095
imp 945 13096
imp 8088 13097
all 13098
all 13099
all 13100
spec 1707 17 3377
spec 13101 5 13102
spec 13072 1 13103
spec 1704 51 13104
spec 13065 17 13105
mp 383 13106 3377
imp 1117 308
imp 945 13108
spec 7969 17 7970
spec 13109 5 13110
spec 9919 17 9920
mp 5405 13112 9922
mp 383 13113 3377
mp 499 13111 13114
mp 117 13115 3377
mp 387 13107 13116
mp 473 13117 3377
spec 175 1 3377
spec 174 0 13119
mp 1306 13120 3377
mp 13046 13118 13121
spec 1825 17 3377
mp 13042 13122 13123
mp 1201 13015 13124
mp 117 13125 3377
mp 12998 12999 13126
intro 13127
mp 12993 12994 13128
intro 13129
intro 13130
intro 13131
gen 13132
gen 13133
gen 13134
mp 1832 12992 13135
intro 13136
imp 1795 706
all 13138
all 13139
imp 13140 1814
imp 13141 89
imp 13142 89
imp 232 13143
imp 13144 89
imp 13145 89
all 13146
imp 13147 89
imp 13148 89
all 13149
imp 13150 89
spec 56 1 3377
* 112 127
s 13153
+ 13154 1
= 13155 1800
imp 13156 89
all 13157
imp 13158 89
+ 1805 13153
= 17 13160
imp 13161 89
all 13162
imp 13163 89
imp 13164 89
imp 13159 13165
imp 13166 89
imp 13167 89
imp 13140 13168
imp 13169 89
imp 13170 89
imp 232 13171
imp 13172 89
imp 13173 89
all 13174
imp 13175 89
imp 13176 89
all 13177
imp 13178 89
imp 720 13179
spec 1248 1 3377
spec 1247 0 13181
spec 13180 51 13182
spec 287 1 3377
mp 287 13183 13184
subst 13151 55 1 13152 13185
gen 13186
mp 1826 13137 13187
intro 13188
spec 6594 1 6595
imp 1419 89
all 13191
imp 13192 89
= 193 0
imp 393 13194
imp 1781 4202
all 13196
imp 1760 13197
imp 13198 89
imp 13195 13199
imp 13200 89
spec 13191 193 3377
mp 393 3377 3377
intro 13203
dne 13204
intro 13205
mp 13195 3377 13206
imp 7133 1392
imp 13208 89
imp 13209 89
all 13210
imp 13211 89
imp 945 13212
imp 1349 13213
imp 13214 89
imp 1625 13215
imp 13216 89
imp 13217 89
imp 7116 13218
imp 13219 89
imp 1405 1934
imp 13220 13221
imp 2542 2868
imp 13223 89
imp 13224 89
all 13225
imp 13226 89
imp 1605 13227
imp 1349 13228
imp 13229 89
imp 2364 13230
imp 13231 89
imp 13232 89
imp 2518 13233
imp 13234 89
imp 2881 104
imp 13235 13236
all 13237
spec 6646 17 6647
spec 13238 5 13239
spec 13222 1 13240
mp 6642 13241 3377
mp 1781 13242 3377
subst 7081 5 1 13243 7254
intro 13244
gen 13245
intro 13246
mp 13198 13207 13247
intro 13248
mp 13201 13202 13249
intro 13250
mp 13193 3377 13251
intro 13252
gen 13253
mp 6593 13190 13254
intro 13255
dne 13256
mp 1790 3377 13257
intro 13258
= 0 193
imp 3904 13260
all 13261
imp 192 13262
imp 13263 89
imp 299 13264
imp 13265 89
spec 1788 0 3377
mp 299 3377 10727
mp 191 3377 3377
intro 13269
dne 13270
intro 13271
mp 13263 13268 13272
intro 13273
mp 13266 13267 13274
intro 13275
mp 1790 3377 13276
intro 13277
mp 192 13259 13278
intro 13279
dne 13280
gen 13281
mp 1791 13189 13282
intro 13283
imp 503 89
imp 451 1934
imp 121 13286
spec 214 5 3377
spec 13287 1 13288
imp 292 89
spec 490 1 3377
spec 489 5 13291
imp 2479 1677
imp 13293 89
imp 13294 89
all 13295
imp 13296 89
imp 945 13297
imp 1618 13298
imp 13299 89
imp 1345 13300
imp 13301 89
imp 13302 89
imp 2465 13303
imp 13304 89
imp 13305 13297
imp 945 13306
imp 1618 13307
= 330 310
imp 13309 89
all 13310
imp 13311 89
imp 13312 89
imp 451 13313
imp 13314 89
imp 13315 89
imp 11048 13316
imp 13317 89
imp 13318 89
all 13319
imp 13320 89
imp 387 13321
imp 2310 13322
imp 13323 89
imp 394 13324
imp 13325 89
imp 13326 89
imp 11188 13327
imp 13328 89
imp 13329 13321
imp 387 13330
imp 2310 13331
all 13332
spec 478 112 3377
spec 13333 17 13334
spec 13308 5 13335
mp 495 13336 3377
mp 499 13337 3377
mp 584 13338 3377
imp 1669 11588
imp 13003 13340
imp 8052 13341
imp 1605 13342
imp 2310 13343
imp 13009 12795
imp 8172 13345
imp 2284 13346
imp 8088 13347
all 13348
spec 12811 5 12821
spec 13349 17 13350
spec 13344 1 13351
mp 1618 13352 3377
mp 945 13353 3377
mp 2464 13354 3377
mp 1201 13355 3377
mp 558 13356 3377
mp 1698 12789 13357
mp 562 13358 3377
mp 11575 11576 13359
intro 13360
mp 567 3377 3377
intro 13362
intro 13363
mp 569 3377 13364
intro 13365
dne 13366
mp 567 13361 13367
intro 13368
mp 562 3377 3377
intro 13370
intro 13371
mp 569 3377 13372
intro 13373
dne 13374
mp 562 13369 13375
intro 13376
mp 570 3377 3377
intro 13378
intro 13379
mp 572 3377 13380
intro 13381
dne 13382
mp 570 13377 13383
intro 13384
mp 558 3377 3377
intro 13386
intro 13387
mp 572 3377 13388
intro 13389
dne 13390
mp 558 13385 13391
intro 13392
mp 573 13393 3377
mp 89 3377 13394
intro 13395
gen 13396
mp 575 13339 13397
intro 13398
dne 13399
intro 13400
mp 13290 13292 13401
mp 108 13289 13402
imp 11652 89
imp 13404 451
spec 490 5 3377
spec 13405 1 13406
spec 13308 1 13335
mp 495 13408 3377
mp 499 13409 3377
mp 1753 13410 3377
mp 945 12825 3377
mp 1690 13412 3377
mp 1694 13413 3377
mp 1512 13414 3377
mp 1698 12789 13415
mp 562 13416 3377
mp 11575 11576 13417
intro 13418
mp 567 13419 13367
intro 13420
mp 562 13421 13375
intro 13422
mp 1741 3377 13380
intro 13424
dne 13425
mp 570 13423 13426
intro 13427
mp 1512 3377 3377
intro 13429
intro 13430
mp 1741 3377 13431
intro 13432
dne 13433
mp 1512 13428 13434
intro 13435
mp 1742 13436 3377
mp 89 3377 13437
intro 13438
gen 13439
mp 1744 13411 13440
intro 13441
dne 13442
intro 13443
mp 488 13407 13444
mp 204 13403 13445
intro 13446
mp 499 13447 7721
intro 13448
imp 3691 1926
spec 486 112 3377
spec 13450 51 13451
mp 13285 13452 3377
mp 495 13449 13453
mp 104 3377 13454
intro 13455
= 304 253
imp 13457 89
all 13458
imp 13459 89
imp 13460 89
imp 1306 13461
imp 13462 89
imp 13463 89
imp 1512 13464
imp 13465 89
imp 13466 89
all 13467
imp 13468 89
imp 1302 13469
imp 495 13470
imp 13471 89
imp 1710 13472
imp 13473 89
imp 13474 89
imp 1740 13475
imp 13476 89
= 304 691
imp 13478 89
all 13479
imp 13480 89
imp 13481 89
imp 1306 13482
imp 13483 89
imp 13484 89
imp 2479 13485
imp 13486 89
imp 13487 89
all 13488
imp 13489 89
imp 1302 13490
imp 1618 13491
imp 13492 89
imp 1710 13493
imp 13494 89
imp 13495 89
imp 2465 13496
imp 13497 89
imp 13498 191
spec 1733 112 3377
spec 13499 1 13500
= 169 691
imp 13502 89
all 13503
imp 13504 89
imp 13505 89
imp 204 13506
imp 13507 89
imp 13508 89
imp 2451 13509
imp 13510 89
imp 13511 89
all 13512
imp 13513 89
imp 308 13514
imp 1618 13515
imp 13516 89
imp 855 13517
imp 13518 89
imp 13519 89
imp 2436 13520
imp 13521 89
subst 13522 17 0 3377 3377
mp 13477 13501 13523
subst 3711 1 0 13524 3720
imp 558 13464
imp 13526 89
imp 13527 89
all 13528
imp 13529 89
imp 1302 13530
imp 495 13531
imp 13532 89
imp 10425 13533
imp 13534 89
imp 13535 89
imp 504 13536
imp 13537 89
spec 13499 5 13500
imp 1669 13509
imp 13540 89
imp 13541 89
all 13542
imp 13543 89
imp 308 13544
imp 1618 13545
imp 13546 89
imp 3883 13547
imp 13548 89
imp 13549 89
imp 1624 13550
imp 13551 89
subst 13552 17 0 3377 3377
mp 13538 13539 13553
subst 1934 0 1 13525 13554
mp 104 3377 13555
intro 13556
mp 1338 13456 13557
intro 13558
dne 13559
mp 104 3377 13560
intro 13561
imp 13305 191
imp 1623 13563
imp 13329 191
imp 2305 13565
all 13566
spec 1738 112 3377
spec 13567 17 13568
spec 13564 1 13569
mp 503 13570 3377
mp 1753 13571 3377
subst 3711 1 0 13572 3720
spec 13564 5 13569
mp 503 13574 3377
mp 584 13575 3377
subst 1934 0 1 13573 13576
mp 104 3377 13577
intro 13578
mp 13285 13562 13579
intro 13580
dne 13581
intro 13582
intro 13583
gen 13584
gen 13585
gen 13586
gen 13587
mp 1759 13284 13588
intro 13589
mp 392 3377 3377
intro 13591
intro 13592
mp 472 3377 13593
intro 13594
dne 13595
mp 391 13596 3377
intro 13597
intro 13598
gen 13599
gen 13600
gen 13601
mp 1739 13590 13602
intro 13603
mp 1728 3377 3377
intro 13605
intro 13606
mp 1730 3377 13607
intro 13608
dne 13609
mp 1710 3377 3377
intro 13611
intro 13612
mp 1727 13610 13613
intro 13614
dne 13615
mp 297 13616 6188
intro 13617
gen 13618
gen 13619
mp 1734 13604 13620
intro 13621
+ 691 1
= 13623 17
imp 13624 89
all 13625
imp 13626 89
* 17 309
= 2383 13628
imp 13629 89
all 13630
imp 13631 89
+ 13628 1
= 13633 5
imp 13634 89
all 13635
imp 13636 89
imp 13637 11598
imp 13632 13638
= 2094 17
imp 13640 89
all 13641
imp 13642 89
imp 108 12804
imp 13643 13644
all 13645
spec 125 420 3377
spec 13646 12533 13647
spec 13639 5 13648
mp 1673 13649 3377
imp 6748 1642
all 13651
all 13652
= 6924 6754
imp 13654 89
all 13655
imp 13656 89
+ 6759 6922
= 17 13658
imp 13659 89
all 13660
imp 13661 89
imp 13662 89
imp 13657 13663
imp 13664 89
imp 13665 89
imp 13653 13666
imp 13667 89
imp 13668 89
imp 232 13669
imp 13670 89
imp 13671 89
all 13672
imp 13673 89
imp 13674 89
all 13675
imp 13676 89
imp 3746 2327
all 13678
all 13679
* 127 511
s 13681
+ 13682 1
= 13683 3752
imp 13684 89
all 13685
imp 13686 89
+ 3757 13681
= 17 13688
imp 13689 89
all 13690
imp 13691 89
imp 13692 89
imp 13687 13693
imp 13694 89
imp 13695 89
imp 13680 13696
imp 13697 89
imp 13698 89
imp 232 13699
imp 13700 89
imp 13701 89
all 13702
imp 13703 89
imp 13704 89
all 13705
imp 13706 89
imp 2341 13637
imp 13707 13708
imp 11975 13709
imp 2210 13710
= 169 3032
imp 13712 89
all 13713
imp 13714 89
imp 13715 2089
all 13716
all 13717
s 2095
* 13719 5
s 13720
= 563 13721
imp 13722 89
all 13723
imp 13724 89
* 1 13721
+ 13726 127
= 17 13727
imp 13728 89
all 13729
imp 13730 89
imp 13731 89
imp 13725 13732
imp 13733 89
imp 13734 89
imp 13718 13735
imp 13736 89
imp 13737 89
imp 232 13738
imp 13739 89
imp 13740 89
all 13741
imp 13742 89
imp 13743 89
all 13744
imp 13745 89
imp 8151 108
imp 13746 13747
imp 11985 13748
imp 2895 13749
all 13750
= 169 3133
imp 13752 89
all 13753
imp 13754 89
imp 13755 2168
all 13756
all 13757
s 2900
* 13759 5
s 13760
= 563 13761
imp 13762 89
all 13763
imp 13764 89
* 1 13761
+ 13766 127
= 17 13767
imp 13768 89
all 13769
imp 13770 89
imp 13771 89
imp 13765 13772
imp 13773 89
imp 13774 89
imp 13758 13775
imp 13776 89
imp 13777 89
imp 232 13778
imp 13779 89
imp 13780 89
all 13781
imp 13782 89
imp 13783 89
all 13784
imp 13785 89
imp 13786 11382
imp 11998 13787
imp 3027 13788
all 13789
all 13790
spec 11405 329 11406
spec 13791 17 13792
spec 13751 12533 13793
spec 13711 5 13794
mp 2284 13795 11413
mp 840 13796 3377
s 5441
+ 13798 1
= 13799 3752
imp 13800 89
all 13801
imp 13802 89
+ 3757 5441
= 17 13804
imp 13805 89
all 13806
imp 13807 89
imp 13808 89
imp 13803 13809
imp 13810 89
imp 13811 89
imp 13680 13812
imp 13813 89
imp 13814 89
imp 232 13815
imp 13816 89
imp 13817 89
all 13818
imp 13819 89
imp 13820 89
all 13821
imp 13822 89
imp 10991 13823
imp 752 2089
all 13825
all 13826
s 5442
+ 13828 1
= 13829 758
imp 13830 89
all 13831
imp 13832 89
+ 763 5442
= 17 13834
imp 13835 89
all 13836
imp 13837 89
imp 13838 89
imp 13833 13839
imp 13840 89
imp 13841 89
imp 13827 13842
imp 13843 89
imp 13844 89
imp 232 13845
imp 13846 89
imp 13847 89
all 13848
imp 13849 89
imp 13850 89
all 13851
imp 13852 89
imp 8639 13853
all 13854
spec 1248 252 3377
spec 13855 112 13856
spec 13824 1 13857
mp 1669 13858 3377
mp 13677 13797 13859
mp 11292 13860 3377
mp 13627 13650 13861
intro 13862
mp 1673 13863 11426
intro 13864
mp 1383 13865 11434
intro 13866
mp 1676 13867 11442
intro 13868
mp 1669 13869 11450
intro 13870
mp 1679 13871 3377
mp 12785 3377 13872
intro 13873
gen 13874
mp 1681 11275 13875
intro 13876
dne 13877
intro 13878
intro 13879
intro 13880
intro 13881
intro 13882
gen 13883
gen 13884
gen 13885
gen 13886
gen 13887
mp 1708 13622 13888
intro 13889
= 882 5
imp 13891 89
all 13892
imp 13893 89
imp 192 121
imp 13894 13895
spec 1467 5 3377
spec 13896 1 13897
imp 2719 1642
all 13899
all 13900
= 1384 2724
imp 13902 89
all 13903
imp 13904 89
+ 2729 252
= 17 13906
imp 13907 89
all 13908
imp 13909 89
imp 13910 89
imp 13905 13911
imp 13912 89
imp 13913 89
imp 13901 13914
imp 13915 89
imp 13916 89
imp 232 13917
imp 13918 89
imp 13919 89
all 13920
imp 13921 89
imp 13922 89
all 13923
imp 13924 89
imp 1669 13894
imp 13925 13926
imp 2422 13927
imp 2072 2327
all 13929
all 13930
imp 13931 11370
imp 13932 89
imp 13933 89
imp 232 13934
imp 13935 89
imp 13936 89
all 13937
imp 13938 89
imp 13939 89
all 13940
imp 13941 89
imp 10991 1464
imp 13942 13943
imp 8620 13944
all 13945
imp 2939 2089
all 13947
all 13948
imp 13949 3400
imp 13950 89
imp 13951 89
imp 232 13952
imp 13953 89
imp 13954 89
all 13955
imp 13956 89
imp 13957 89
all 13958
imp 13959 89
imp 510 2089
all 13961
all 13962
imp 13963 547
imp 13964 89
imp 13965 89
imp 232 13966
imp 13967 89
imp 13968 89
all 13969
imp 13970 89
imp 13971 89
all 13972
imp 13973 89
imp 13974 1464
imp 13960 13975
imp 9313 13976
all 13977
all 13978
imp 2171 1582
imp 13980 89
imp 13981 89
imp 232 13982
imp 13983 89
imp 13984 89
all 13985
imp 13986 89
imp 13987 89
all 13988
imp 13989 89
imp 2224 1464
imp 13990 13991
imp 132 13992
all 13993
all 13994
all 13995
spec 1600 127 3377
spec 13996 112 13997
spec 13979 17 13998
spec 13946 5 13999
spec 13928 1 14000
mp 132 14001 3377
mp 1593 14002 3377
mp 558 14003 3377
mp 1464 13898 14004
imp 1669 308
mp 1605 12831 3377
spec 12830 17 14007
spec 14006 1 14008
mp 558 14009 3377
mp 308 12626 14010
mp 6179 14011 10398
intro 14012
mp 192 14005 14013
intro 14014
intro 14015
intro 14016
intro 14017
gen 14018
gen 14019
gen 14020
gen 14021
gen 14022
mp 1614 13890 14023
intro 14024
imp 11048 89
all 14026
imp 8639 89
all 14028
imp 14029 89
spec 1449 252 3377
spec 14030 1 14031
= 5698 112
imp 14033 89
all 14034
imp 14035 89
= 4019 5
imp 14037 89
all 14038
imp 14039 89
imp 10980 13914
imp 14041 89
imp 14042 89
imp 232 14043
imp 14044 89
imp 14045 89
all 14046
imp 14047 89
imp 14048 89
all 14049
imp 14050 89
* 395 112
s 14052
+ 14053 1
= 14054 2724
imp 14055 89
all 14056
imp 14057 89
+ 2729 14052
= 17 14059
imp 14060 89
all 14061
imp 14062 89
imp 14063 89
imp 14058 14064
imp 14065 89
imp 14066 89
imp 10980 14067
imp 14068 89
imp 14069 89
imp 232 14070
imp 14071 89
imp 14072 89
all 14073
imp 14074 89
imp 14075 89
all 14076
imp 14077 89
* 309 127
s 14079
+ 14080 1
= 14081 2097
imp 14082 89
all 14083
imp 14084 89
+ 2102 14079
= 17 14086
imp 14087 89
all 14088
imp 14089 89
imp 14090 89
imp 14085 14091
imp 14092 89
imp 14093 89
imp 2092 14094
imp 14095 89
imp 14096 89
imp 232 14097
imp 14098 89
imp 14099 89
all 14100
imp 14101 89
imp 14102 89
all 14103
imp 14104 89
= 1927 1
imp 11021 14106
imp 14105 14107
imp 9722 3400
imp 14109 89
imp 14110 89
imp 232 14111
imp 14112 89
imp 14113 89
all 14114
imp 14115 89
imp 14116 89
all 14117
imp 14118 89
imp 9722 10023
imp 14120 89
imp 14121 89
imp 232 14122
imp 14123 89
imp 14124 89
all 14125
imp 14126 89
imp 14127 89
all 14128
imp 14129 89
imp 14130 104
imp 14119 14131
all 14132
imp 8323 1481
imp 14134 89
imp 14135 89
imp 232 14136
imp 14137 89
imp 14138 89
all 14139
imp 14140 89
imp 14141 89
all 14142
imp 14143 89
imp 8334 104
imp 14144 14145
all 14146
all 14147
spec 1497 395 3377
spec 14148 127 14149
spec 14133 882 14150
spec 14108 17 14151
imp 1069 2089
all 14153
all 14154
= 14081 10297
imp 14156 89
all 14157
imp 14158 89
+ 10302 14079
= 17 14160
imp 14161 89
all 14162
imp 14163 89
imp 14164 89
imp 14159 14165
imp 14166 89
imp 14167 89
imp 14155 14168
imp 14169 89
imp 14170 89
imp 232 14171
imp 14172 89
imp 14173 89
all 14174
imp 14175 89
imp 14176 89
all 14177
imp 14178 89
+ 2311 309
= 169 14180
imp 14181 89
all 14182
imp 14183 89
imp 14184 2089
all 14185
all 14186
* 309 112
s 14188
+ 14189 1
s 4780
* 14191 5
s 14192
= 14190 14193
imp 14194 89
all 14195
imp 14196 89
* 1 14193
+ 14198 14188
= 17 14199
imp 14200 89
all 14201
imp 14202 89
imp 14203 89
imp 14197 14204
imp 14205 89
imp 14206 89
imp 14187 14207
imp 14208 89
imp 14209 89
imp 232 14210
imp 14211 89
imp 14212 89
all 14213
imp 14214 89
imp 14215 89
all 14216
imp 14217 89
imp 13974 14218
+ 2073 395
= 169 14220
imp 14221 89
all 14222
imp 14223 89
imp 14224 2168
all 14225
all 14226
+ 1626 127
s 14228
* 14229 5
s 14230
= 9409 14231
imp 14232 89
all 14233
imp 14234 89
* 1 14231
+ 14236 9407
= 17 14237
imp 14238 89
all 14239
imp 14240 89
imp 14241 89
imp 14235 14242
imp 14243 89
imp 14244 89
imp 14227 14245
imp 14246 89
imp 14247 89
imp 232 14248
imp 14249 89
imp 14250 89
all 14251
imp 14252 89
imp 14253 89
all 14254
imp 14255 89
imp 8670 14256
all 14257
= 2383 2097
imp 14259 89
all 14260
imp 14261 89
+ 2102 395
= 17 14263
imp 14264 89
all 14265
imp 14266 89
imp 14267 89
imp 14262 14268
imp 14269 89
imp 14270 89
imp 13931 14271
imp 14272 89
imp 14273 89
imp 232 14274
imp 14275 89
imp 14276 89
all 14277
imp 14278 89
imp 14279 89
all 14280
imp 14281 89
imp 13949 10023
imp 14283 89
imp 14284 89
imp 232 14285
imp 14286 89
imp 14287 89
all 14288
imp 14289 89
imp 14290 89
all 14291
imp 14292 89
imp 9683 8283
all 14294
all 14295
= 1523 9692
imp 14297 89
all 14298
imp 14299 89
+ 9697 1521
= 17 14301
imp 14302 89
all 14303
imp 14304 89
imp 14305 89
imp 14300 14306
imp 14307 89
imp 14308 89
imp 14296 14309
imp 14310 89
imp 14311 89
imp 232 14312
imp 14313 89
imp 14314 89
all 14315
imp 14316 89
imp 14317 89
all 14318
imp 14319 89
imp 9298 14320
all 14321
all 14322
imp 14293 14323
imp 1517 8399
all 14325
all 14326
imp 14327 1541
imp 14328 89
imp 14329 89
imp 232 14330
imp 14331 89
imp 14332 89
all 14333
imp 14334 89
imp 14335 89
all 14336
imp 14337 89
imp 9567 14338
all 14339
all 14340
imp 8670 14341
all 14342
spec 1558 395 3377
spec 14343 252 14344
spec 14324 112 14345
mp 14282 14346 3377
spec 14258 5 14347
spec 14219 1 14348
mp 11048 14349 3377
subst 14179 1037 127 3377 14350
mp 14078 14152 14351
mp 14051 14352 3377
= 882 882
= 5698 1927
imp 14355 89
spec 14356 1 3377
refl 882
law 14358
mp 14354 14357 14359
intro 14360
subst 14040 882 17 14353 14361
mp 14036 3377 14362
intro 14363
gen 14364
mp 14027 14032 14365
intro 14366
dne 14367
mp 886 3377 14368
intro 14369
gen 14370
mp 131 3377 14371
intro 14372
dne 14373
intro 14374
intro 14375
intro 14376
gen 14377
gen 14378
gen 14379
gen 14380
gen 14381
mp 1601 14025 14382
intro 14383
imp 752 527
all 14385
all 14386
imp 14387 772
imp 14388 89
imp 14389 89
imp 232 14390
imp 14391 89
imp 14392 89
all 14393
imp 14394 89
imp 14395 89
all 14396
imp 14397 89
+ 400 748
= 169 14399
imp 14400 89
all 14401
imp 14402 89
imp 14403 527
all 14404
all 14405
+ 395 420
s 14407
* 14408 5
s 14409
= 1523 14410
imp 14411 89
all 14412
imp 14413 89
* 1 14410
+ 14415 1521
= 17 14416
imp 14417 89
all 14418
imp 14419 89
imp 14420 89
imp 14414 14421
imp 14422 89
imp 14423 89
imp 14406 14424
imp 14425 89
imp 14426 89
imp 232 14427
imp 14428 89
imp 14429 89
all 14430
imp 14431 89
imp 14432 89
all 14433
imp 14434 89
imp 14398 14435
all 14436
imp 1554 14437
all 14438
imp 236 416
all 14440
all 14441
imp 14442 343
imp 14443 89
imp 14444 89
imp 232 14445
imp 14446 89
imp 14447 89
all 14448
imp 14449 89
imp 14450 89
all 14451
imp 14452 89
= 169 4141
imp 14454 89
all 14455
imp 14456 89
imp 14457 416
all 14458
all 14459
s 1917
+ 14461 1
+ 252 0
s 14463
* 14464 5
s 14465
= 14462 14466
imp 14467 89
all 14468
imp 14469 89
* 1 14466
+ 14471 1917
= 17 14472
imp 14473 89
all 14474
imp 14475 89
imp 14476 89
imp 14470 14477
imp 14478 89
imp 14479 89
imp 14460 14480
imp 14481 89
imp 14482 89
imp 232 14483
imp 14484 89
imp 14485 89
all 14486
imp 14487 89
imp 14488 89
all 14489
imp 14490 89
imp 14453 14491
all 14492
ind 1554
= 169 4143
imp 14495 89
all 14496
imp 14497 89
imp 14498 527
all 14499
all 14500
+ 395 0
s 14502
* 14503 5
s 14504
= 330 14505
imp 14506 89
all 14507
imp 14508 89
* 1 14505
+ 14510 112
= 17 14511
imp 14512 89
all 14513
imp 14514 89
imp 14515 89
imp 14509 14516
imp 14517 89
imp 14518 89
imp 14501 14519
imp 14520 89
imp 14521 89
imp 232 14522
imp 14523 89
imp 14524 89
all 14525
imp 14526 89
imp 14527 89
all 14528
imp 14529 89
= 1 69
= 70 17
imp 11138 721
spec 723 112 3377
spec 14533 1 14534
mp 14453 14535 3377
subst 3711 1 51 14536 3720
subst 14532 51 1 14537 5001
refl 59
law 14539
subst 14531 59 5 14538 14540
imp 1069 527
all 14542
all 14543
= 1384 10297
imp 14545 89
all 14546
imp 14547 89
+ 10302 252
= 17 14549
imp 14550 89
all 14551
imp 14552 89
imp 14553 89
imp 14548 14554
imp 14555 89
imp 14556 89
imp 14544 14557
imp 14558 89
imp 14559 89
imp 232 14560
imp 14561 89
imp 14562 89
all 14563
imp 14564 89
imp 14565 89
all 14566
imp 14567 89
+ 112 0
= 1 14569
add0 17
law 14571
refl 11863
law 14573
subst 14570 11863 17 14572 14574
subst 14568 17 11863 14575 3377
subst 14530 5 59 14541 14576
intro 14577
gen 14578
mp 14493 14494 14579
= 5 12533
imp 14581 89
imp 2451 14582
imp 14583 89
imp 14584 89
all 14585
imp 2641 1642
all 14587
all 14588
imp 14589 2661
imp 14590 89
imp 14591 89
imp 232 14592
imp 14593 89
imp 14594 89
all 14595
imp 14596 89
imp 14597 89
all 14598
imp 14599 89
* 1 395
= 5 14601
imp 14602 89
imp 2341 14603
imp 14604 89
imp 14605 89
all 14606
imp 14607 89
imp 14600 14608
imp 752 2327
all 14610
all 14611
imp 14612 772
imp 14613 89
imp 14614 89
imp 232 14615
imp 14616 89
imp 14617 89
all 14618
imp 14619 89
imp 14620 89
all 14621
imp 14622 89
* 1 309
= 5 14624
imp 14625 89
imp 13974 14626
imp 14627 89
imp 14628 89
all 14629
imp 14630 89
imp 14623 14631
all 14632
spec 808 127 3377
spec 14633 5 14634
spec 14609 1 14635
mp 14398 14636 3377
+ 511 2093
= 169 14638
imp 14639 89
all 14640
imp 14641 89
imp 14642 1642
all 14643
all 14644
s 2289
+ 14646 1
+ 309 531
s 14648
* 14649 5
s 14650
= 14647 14651
imp 14652 89
all 14653
imp 14654 89
* 1 14651
+ 14656 2289
= 17 14657
imp 14658 89
all 14659
imp 14660 89
imp 14661 89
imp 14655 14662
imp 14663 89
imp 14664 89
imp 14645 14665
imp 14666 89
imp 14667 89
imp 232 14668
imp 14669 89
imp 14670 89
all 14671
imp 14672 89
imp 14673 89
all 14674
imp 14675 89
+ 1626 2095
= 169 14677
imp 14678 89
all 14679
imp 14680 89
imp 14681 2327
all 14682
all 14683
s 14399
* 14685 5
s 14686
= 330 14687
imp 14688 89
all 14689
imp 14690 89
* 1 14687
+ 14692 112
= 17 14693
imp 14694 89
all 14695
imp 14696 89
imp 14697 89
imp 14691 14698
imp 14699 89
imp 14700 89
imp 14684 14701
imp 14702 89
imp 14703 89
imp 232 14704
imp 14705 89
imp 14706 89
all 14707
imp 14708 89
imp 14709 89
all 14710
imp 14711 89
* 882 252
* 1927 395
= 14714 1
* 112 12533
* 127 691
= 14717 5698
subst 1441 5 12533 3377 6390
refl 14716
law 14720
subst 14718 12533 5 14719 14721
* 1 1219
= 1 14717
= 14717 1
* 798 252
* 452 1
* 5 5698
= 14727 14728
spec 86 1 3377
spec 85 112 14730
spec 14729 252 14731
= 14714 14601
* 1 127
= 5698 14734
spec 66 112 3377
spec 14735 1 14736
refl 14713
law 14738
subst 14733 882 798 14737 14739
= 1 14714
* 1927 1
* 127 59
= 14742 14743
* 11515 1
* 252 59
= 14745 14746
all 14747
spec 86 112 3377
spec 14748 1 14749
spec 14744 252 14750
subst 14741 14713 14716 14751 14739
subst 14725 14713 14726 14740 14752
subst 14725 14726 14723 14732 14753
subst 14724 14716 14723 14754 14721
subst 14715 14726 14723 14732 14740
subst 14715 14723 14716 14755 14756
subst 14715 14716 148 14722 14757
imp 1069 2327
all 14759
all 14760
* 14079 511
s 14762
+ 14763 1
= 14764 10297
imp 14765 89
all 14766
imp 14767 89
+ 10302 14762
= 17 14769
imp 14770 89
all 14771
imp 14772 89
imp 14773 89
imp 14768 14774
imp 14775 89
imp 14776 89
imp 14761 14777
imp 14778 89
imp 14779 89
imp 232 14780
imp 14781 89
imp 14782 89
all 14783
imp 14784 89
imp 14785 89
all 14786
imp 14787 89
+ 127 168
= 11922 1
+ 51 12884
+ 252 329
= 1 14792
= 14792 1
+ 127 11838
+ 51 112
+ 252 14796
= 14797 1
+ 51 133
+ 51 11921
= 14800 304
= 1619 2929
spec 15 127 3377
spec 14802 17 14803
refl 14799
law 14805
subst 14801 133 12884 14804 14806
+ 252 304
+ 51 1619
= 14808 14809
+ 395 8
+ 5 2251
= 14811 14812
all 14813
spec 34 127 3377
spec 14814 51 14815
spec 14810 17 14816
subst 14798 14799 14791 14807 14817
= 14792 1619
= 329 1
spec 11842 51 11843
+ 112 51
= 1 14822
= 14822 1
s 14569
= 14825 193
refl 11864
law 14827
subst 14826 11863 17 14572 14828
addS 17 0
law 14830
subst 14824 11864 168 14829 14831
refl 8031
law 14833
subst 14823 8031 168 14832 14834
subst 14820 8031 11838 14821 14835
refl 14789
law 14837
subst 14819 168 11838 14836 14838
subst 14794 14795 14791 14818 14839
subst 14793 14789 14791 14840 14838
+ 12884 51
+ 12901 51
= 14843 1
+ 51 127
+ 17 14845
+ 112 304
+ 51 113
= 14847 14848
+ 127 8
+ 5 128
= 14850 14851
all 14852
spec 34 17 3377
spec 14853 51 14854
spec 14849 127 14855
+ 127 51
+ 17 14857
+ 252 51
+ 112 14859
= 14860 113
spec 14802 51 14803
refl 14858
law 14863
subst 14861 14857 14845 14862 14864
+ 112 1619
= 12902 14866
+ 11805 1
= 14868 14850
all 14869
spec 23 17 3377
spec 14870 127 14871
spec 14867 51 14872
subst 14844 14858 14846 14865 14873
subst 14844 14846 14791 14856 14874
s 12884
= 1 14843
+ 12884 0
s 14878
+ 12901 0
s 14880
= 14881 193
add0 12884
law 14883
refl 14879
law 14885
subst 14882 14878 12884 14884 14886
addS 12884 0
law 14888
subst 14844 14879 14876 14887 14889
refl 14842
law 14891
subst 14877 14842 14876 14890 14892
= 11922 193
refl 1985
law 14895
subst 14894 133 12884 14804 14896
subst 14790 14876 14842 14893 14897
subst 14790 14842 14791 14875 14898
subst 14790 14791 14789 14841 14899
+ 511 309
= 169 14901
imp 14902 89
all 14903
imp 14904 89
imp 14905 1642
all 14906
all 14907
+ 309 252
s 14909
* 14910 5
s 14911
= 14054 14912
imp 14913 89
all 14914
imp 14915 89
* 1 14912
+ 14917 14052
= 17 14918
imp 14919 89
all 14920
imp 14921 89
imp 14922 89
imp 14916 14923
imp 14924 89
imp 14925 89
imp 14908 14926
imp 14927 89
imp 14928 89
imp 232 14929
imp 14930 89
imp 14931 89
all 14932
imp 14933 89
imp 14934 89
all 14935
imp 14936 89
+ 1626 400
= 169 14938
imp 14939 89
all 14940
imp 14941 89
imp 14942 2327
all 14943
all 14944
s 1513
* 14946 5
s 14947
= 330 14948
imp 14949 89
all 14950
imp 14951 89
* 1 14948
+ 14953 112
= 17 14954
imp 14955 89
all 14956
imp 14957 89
imp 14958 89
imp 14952 14959
imp 14960 89
imp 14961 89
imp 14945 14962
imp 14963 89
imp 14964 89
imp 232 14965
imp 14966 89
imp 14967 89
all 14968
imp 14969 89
imp 14970 89
all 14971
imp 14972 89
s 14938
= 169 14974
imp 14975 89
all 14976
imp 14977 89
imp 14978 2327
all 14979
all 14980
s 14946
* 14982 5
s 14983
= 13799 14984
imp 14985 89
all 14986
imp 14987 89
* 1 14984
+ 14989 5441
= 17 14990
imp 14991 89
all 14992
imp 14993 89
imp 14994 89
imp 14988 14995
imp 14996 89
imp 14997 89
imp 14981 14998
imp 14999 89
imp 15000 89
imp 232 15001
imp 15002 89
imp 15003 89
all 15004
imp 15005 89
imp 15006 89
all 15007
imp 15008 89
imp 14973 15009
spec 13855 133 13856
spec 15010 882 15011
= 14190 14948
imp 15013 89
all 15014
imp 15015 89
+ 14953 14188
= 17 15017
imp 15018 89
all 15019
imp 15020 89
imp 15021 89
imp 15016 15022
imp 15023 89
imp 15024 89
imp 14945 15025
imp 15026 89
imp 15027 89
imp 232 15028
imp 15029 89
imp 15030 89
all 15031
imp 15032 89
imp 15033 89
all 15034
imp 15035 89
imp 2341 15036
spec 15037 1 3377
mp 2451 15038 3377
mp 14937 15012 15039
subst 14788 1985 14789 14900 15040
subst 14712 14713 148 14758 15041
intro 15042
mp 14581 3377 3377
intro 15044
intro 15045
mp 14583 3377 15046
intro 15047
dne 15048
mp 14581 15043 15049
intro 15050
mp 2451 3377 3377
intro 15052
intro 15053
mp 14583 3377 15054
intro 15055
dne 15056
mp 2451 15051 15057
intro 15058
mp 14584 15059 3377
mp 14676 3377 15060
intro 15061
gen 15062
mp 14586 14637 15063
intro 15064
dne 15065
intro 15066
gen 15067
intro 15068
gen 15069
mp 14439 14580 15070
intro 15071
gen 15072
gen 15073
gen 15074
mp 1559 14384 15075
intro 15076
= 563 2647
imp 15078 89
all 15079
imp 15080 89
+ 2652 127
= 17 15082
imp 15083 89
all 15084
imp 15085 89
imp 15086 89
imp 15081 15087
imp 15088 89
imp 15089 89
imp 2644 15090
imp 15091 89
imp 15092 89
imp 232 15093
imp 15094 89
imp 15095 89
all 15096
imp 15097 89
imp 15098 89
all 15099
imp 15100 89
imp 2672 104
imp 15101 15102
all 15103
all 15104
imp 1496 15105
all 15106
= 563 219
imp 15108 89
all 15109
imp 15110 89
+ 224 127
= 17 15112
imp 15113 89
all 15114
imp 15115 89
imp 15116 89
imp 15111 15117
imp 15118 89
imp 15119 89
imp 328 15120
imp 15121 89
imp 15122 89
imp 232 15123
imp 15124 89
imp 15125 89
all 15126
imp 15127 89
imp 15128 89
all 15129
imp 15130 89
imp 354 104
imp 15131 15132
all 15133
all 15134
ind 1496
imp 14453 721
spec 723 17 3377
spec 15137 1 15138
mp 354 15139 3377
subst 3711 1 51 15140 3720
spec 15137 5 15138
mp 15131 15142 3377
subst 1934 51 1 15141 15143
intro 15144
intro 15145
gen 15146
gen 15147
mp 15135 15136 15148
= 17 14734
imp 15150 89
imp 6890 15151
imp 15152 89
imp 15153 89
all 15154
imp 13901 8140
imp 15156 89
imp 15157 89
imp 232 15158
imp 15159 89
imp 15160 89
all 15161
imp 15162 89
imp 15163 89
all 15164
imp 15165 89
imp 15166 14582
imp 15167 89
imp 15168 89
all 15169
imp 15170 89
imp 6803 15171
imp 6921 772
imp 15173 89
imp 15174 89
imp 232 15175
imp 15176 89
imp 15177 89
all 15178
imp 15179 89
imp 15180 89
all 15181
imp 15182 89
imp 2378 14603
imp 15184 89
imp 15185 89
all 15186
imp 15187 89
imp 15183 15188
all 15189
spec 808 112 3377
spec 15190 17 15191
spec 15172 5 15192
mp 15101 15193 3377
= 17 12533
imp 15195 89
imp 15166 15196
imp 15197 89
imp 15198 89
all 15199
imp 13931 4060
imp 15201 89
imp 15202 89
imp 232 15203
imp 15204 89
imp 15205 89
all 15206
imp 15207 89
imp 15208 89
all 15209
imp 15210 89
imp 15211 14603
imp 15212 89
imp 15213 89
all 15214
imp 15215 89
imp 6856 15216
spec 14633 112 14634
spec 15217 5 15218
mp 6779 15219 3377
* 17 395
= 15221 1
mp 15195 3377 3377
intro 15223
intro 15224
mp 15197 3377 15225
intro 15226
dne 15227
subst 1876 17 12533 15228 7007
= 15221 14601
imp 13901 11341
imp 15231 89
imp 15232 89
imp 232 15233
imp 15234 89
imp 15235 89
all 15236
imp 15237 89
imp 15238 89
all 15239
imp 15240 89
= 1384 2097
imp 15242 89
all 15243
imp 15244 89
+ 2102 252
= 17 15246
imp 15247 89
all 15248
imp 15249 89
imp 15250 89
imp 15245 15251
imp 15252 89
imp 15253 89
imp 13931 15254
imp 15255 89
imp 15256 89
imp 232 15257
imp 15258 89
imp 15259 89
all 15260
imp 15261 89
imp 15262 89
all 15263
imp 15264 89
imp 15211 1934
imp 15265 15266
imp 14293 104
imp 13960 15268
all 15269
spec 15270 5 3377
spec 15267 1 15271
= 112 253
imp 15273 89
imp 15241 15274
mp 15241 3377 3377
intro 15276
intro 15277
mp 15275 3377 15278
intro 15279
dne 15280
mp 15241 15272 15281
mp 15166 3377 3377
intro 15283
intro 15284
mp 15197 3377 15285
intro 15286
dne 15287
mp 15166 15282 15288
refl 253
law 15290
subst 15230 5 1 15289 15291
subst 15222 12533 17 15229 15292
mp 15273 3377 3377
intro 15294
intro 15295
mp 15275 3377 15296
intro 15297
dne 15298
subst 6986 253 17 15293 15299
mp 10786 3377 15300
intro 15301
gen 15302
mp 15200 15220 15303
intro 15304
dne 15305
mp 37 3377 15306
intro 15307
gen 15308
mp 15155 15194 15309
intro 15310
dne 15311
intro 15312
intro 15313
gen 15314
gen 15315
intro 15316
gen 15317
mp 15107 15149 15318
gen 15319
mp 1498 15077 15320
intro 15321
= 2007 17
imp 15323 89
all 15324
imp 15325 89
= 113 148
imp 15327 89
all 15328
imp 15329 89
= 128 146
imp 15331 89
all 15332
imp 15333 89
imp 11490 1117
imp 15334 15335
spec 6218 70 6219
spec 15336 5 15337
= 128 1927
imp 15339 89
all 15340
imp 15341 89
imp 308 15342
spec 903 17 3377
spec 15343 1 15344
mp 308 15345 12575
mp 15330 15338 15346
= 148 1
imp 15348 11490
spec 110 70 3377
spec 15349 5 15350
mp 1461 15351 3377
mp 15326 15347 15352
intro 15353
mul0 17
law 15355
= 148 882
refl 70
law 15358
subst 15357 1 0 3377 15359
subst 15348 10658 0 15356 15360
= 1 148
subst 15362 70 5 3377 15359
subst 1934 70 0 15361 15363
mp 393 3377 15364
intro 15365
mp 192 15354 15366
mp 117 3377 15367
intro 15368
gen 15369
mp 1463 3377 15370
intro 15371
dne 15372
intro 15373
intro 15374
gen 15375
gen 15376
mp 1468 15322 15377
intro 15378
imp 912 451
spec 206 5 3377
spec 15380 1 15381
mp 200 15382 3377
imp 2820 89
all 15384
imp 15385 89
spec 15384 1 3377
intro 3377
mp 1451 3377 15388
mp 117 3377 3377
intro 15390
dne 15391
intro 15392
mp 1452 15389 15393
intro 15394
mp 1455 15387 15395
intro 15396
mp 15386 3377 15397
intro 15398
gen 15399
mp 203 15383 15400
intro 15401
dne 15402
mp 1458 3377 15403
intro 15404
= 3843 5
imp 204 15406
imp 108 297
imp 15408 89
imp 15407 15409
imp 15410 89
spec 1456 0 3377
= 3855 1
spec 213 5 11255
mp 204 15414 3377
mp 108 15415 3377
subst 15413 1 5 15416 3858
intro 15417
mp 15407 3377 15418
mp 15408 15419 10727
intro 15420
mp 15411 15412 15421
intro 15422
mp 1458 3377 15423
intro 15424
mp 200 15405 15425
intro 15426
dne 15427
gen 15428
gen 15429
mp 1460 15379 15430
intro 15431
imp 783 89
all 15433
imp 15434 89
imp 1448 15435
all 15436
imp 720 89
all 15438
imp 15439 89
ind 1448
spec 15438 51 3377
mp 287 15442 13184
intro 15443
mp 15440 15441 15444
imp 2672 89
all 15446
imp 15447 89
spec 15446 4866 3377
* 112 395
s 15450
+ 15451 1
= 15452 2647
imp 15453 89
all 15454
imp 15455 89
+ 2652 15450
= 17 15457
imp 15458 89
all 15459
imp 15460 89
imp 15461 89
imp 15456 15462
imp 15463 89
imp 15464 89
imp 2644 15465
imp 15466 89
imp 15467 89
imp 232 15468
imp 15469 89
imp 15470 89
all 15471
imp 15472 89
imp 15473 89
all 15474
imp 15475 89
imp 797 15476
= 6893 758
imp 15478 89
all 15479
imp 15480 89
+ 763 6891
= 17 15482
imp 15483 89
all 15484
imp 15485 89
imp 15486 89
imp 15481 15487
imp 15488 89
imp 15489 89
imp 14387 15490
imp 15491 89
imp 15492 89
imp 232 15493
imp 15494 89
imp 15495 89
all 15496
imp 15497 89
imp 15498 89
all 15499
imp 15500 89
imp 1512 15501
all 15502
spec 1248 17 3377
spec 15503 5 15504
spec 15477 1 15505
mp 831 15506 3377
mp 1245 15449 15507
intro 15508
mp 15448 3377 15509
intro 15510
gen 15511
mp 1447 3377 15512
intro 15513
dne 15514
intro 15515
gen 15516
mp 15437 15445 15517
gen 15518
mp 1450 15432 15519
intro 15520
= 8 12900
= 13 3673
= 5 112
imp 15523 15524
spec 46 1 3377
spec 45 17 15526
spec 15525 5 15527
= 18 1
mp 1431 3377 3377
intro 15530
intro 15531
mp 1439 3377 15532
intro 15533
dne 15534
= 12900 18
spec 1427 17 3377
subst 12957 18 12900 12956 12978
mp 15536 15537 15538
intro 15539
mp 1429 15535 15540
subst 15529 18 12900 12956 15541
mp 15522 15528 15542
intro 15543
gen 15544
gen 15545
gen 15546
mp 1445 15521 15547
intro 15548
imp 1405 89
all 15550
spec 6594 17 6595
mp 4279 3377 3377
intro 15553
intro 15554
mp 4281 3377 15555
intro 15556
dne 15557
mp 2859 15558 3377
spec 4277 1 15559
mp 1405 15560 3377
subst 1441 5 193 15561 6390
mp 2885 3377 3377
intro 15563
intro 15564
mp 2887 3377 15565
intro 15566
dne 15567
mp 2859 15568 3377
spec 2883 1 15569
mp 1405 15570 3377
subst 6247 193 5 15562 15571
mp 37 3377 15572
intro 15573
gen 15574
mp 15551 15552 15575
intro 15576
dne 15577
mp 104 3377 15578
intro 15579
mp 1418 3377 10949
intro 15581
dne 15582
mp 505 15583 3377
subst 3711 1 0 15584 3720
mp 1411 3377 10957
intro 15586
dne 15587
mp 505 15588 3377
subst 1934 0 1 15585 15589
mp 104 3377 15590
intro 15591
mp 1338 15580 15592
intro 15593
dne 15594
intro 15595
intro 15596
gen 15597
gen 15598
gen 15599
mp 1424 15549 15600
intro 15601
imp 296 89
spec 198 1 3377
mp 192 15604 3377
imp 1753 89
all 15606
imp 15607 89
= 330 691
imp 15609 89
all 15610
imp 15611 89
imp 15612 89
imp 451 15613
imp 15614 89
imp 15615 89
imp 2479 15616
imp 15617 89
imp 15618 89
all 15619
imp 15620 89
imp 387 15621
imp 1618 15622
imp 15623 89
imp 394 15624
imp 15625 89
imp 15626 89
imp 2465 15627
imp 15628 89
imp 15629 89
all 15630
imp 15631 89
= 1265 691
imp 15633 89
all 15634
imp 15635 89
imp 15636 89
imp 1263 15637
imp 15638 89
imp 15639 89
imp 2479 15640
imp 15641 89
imp 15642 89
all 15643
imp 15644 89
imp 1259 15645
imp 1618 15646
imp 15647 89
imp 1255 15648
imp 15649 89
imp 15650 89
imp 2465 15651
imp 15652 89
imp 15653 89
all 15654
imp 15655 89
spec 1291 17 3377
imp 391 89
imp 10330 1949
spec 486 17 3377
spec 15659 51 15660
mp 15658 15661 3377
mp 383 15657 15662
spec 15656 1 15663
subst 15632 193 5 12677 15664
mp 15608 3377 15665
intro 15666
gen 15667
mp 196 15605 15668
intro 15669
dne 15670
mp 1335 3377 15671
intro 15672
spec 1333 0 3377
imp 391 297
imp 14453 863
imp 15676 89
imp 15677 89
all 15678
imp 15679 89
imp 308 15680
imp 383 15681
imp 15682 89
imp 299 15683
imp 15684 89
imp 15685 89
imp 15675 15686
imp 15687 89
spec 1328 5 3377
subst 15688 0 1 10398 15689
mp 376 15674 15690
intro 15691
mp 1335 3377 15692
intro 15693
mp 192 15673 15694
intro 15695
dne 15696
mp 1335 3377 15697
intro 15698
imp 391 15688
spec 1331 5 3377
spec 15700 1 15701
mp 296 15702 3377
mp 376 15674 15703
intro 15704
mp 1335 3377 15705
intro 15706
mp 15603 15699 15707
intro 15708
dne 15709
gen 15710
gen 15711
mp 1337 15602 15712
intro 15713
mp 298 3377 10727
imp 121 1253
imp 383 15716
spec 6051 5 6052
spec 15717 51 15718
mp 303 15719 3377
mp 296 15720 3377
mp 1342 6046 15721
intro 15722
dne 15723
intro 15724
intro 15725
mp 370 13268 15726
intro 15727
mp 373 15715 15728
intro 15729
intro 15730
gen 15731
gen 15732
mp 1332 15714 15733
intro 15734
mp 1297 3377 10727
mp 1298 3377 10727
spec 181 0 3377
= 2 0
imp 15739 89
all 15740
imp 15741 89
imp 97 308
imp 1302 15743
spec 7969 0 7970
spec 15744 0 15745
mp 1302 15746 3377
spec 92 0 3377
mp 15742 15747 15748
mp 1302 15738 15749
intro 15750
dne 15751
intro 15752
intro 15753
mp 1322 15737 15754
intro 15755
mp 1325 15736 15756
intro 15757
gen 15758
mp 1329 15735 15759
intro 15760
= 7012 0
imp 15762 191
= 304 256
imp 15764 89
all 15765
imp 15766 89
= 8 1264
imp 15768 89
all 15769
imp 15770 89
s 1264
+ 15772 1
= 15773 452
imp 15774 89
all 15775
imp 15776 89
imp 15777 89
imp 15771 15778
imp 15779 89
imp 15780 89
imp 447 15781
imp 15782 89
imp 15783 89
all 15784
imp 15785 89
imp 15767 15786
imp 383 15787
imp 15788 89
imp 15763 15789
imp 15790 89
imp 15791 89
imp 392 15792
imp 15793 89
imp 15794 89
all 15795
imp 15796 89
imp 1289 15797
all 15798
= 217 355
imp 15800 89
all 15801
imp 15802 89
imp 15803 89
imp 1296 15804
imp 15805 89
imp 15806 89
imp 831 15807
imp 15808 89
imp 15809 89
all 15810
imp 15811 89
imp 2686 15812
imp 303 15813
imp 15814 89
imp 2681 15815
imp 15816 89
imp 15817 89
imp 1709 15818
imp 15819 89
imp 15820 89
all 15821
imp 15822 89
ind 1289
= 217 1307
imp 15825 89
all 15826
imp 15827 89
imp 15828 89
imp 1296 15829
imp 15830 89
imp 15831 89
imp 720 15832
imp 15833 89
imp 15834 89
all 15835
imp 15836 89
imp 2686 15837
imp 1253 15838
imp 15839 89
imp 6599 15840
imp 15841 89
imp 15842 89
imp 1297 15843
imp 15844 89
spec 15821 0 3377
spec 378 1 3377
spec 377 51 15847
mp 1253 15848 3377
mp 15845 15846 15849
intro 15850
mp 15823 15824 15851
= 256 0
imp 15853 191
= 304 1264
imp 15855 89
all 15856
imp 15857 89
= 8 756
imp 15859 89
all 15860
imp 15861 89
s 756
+ 15863 1
= 15864 253
imp 15865 89
all 15866
imp 15867 89
imp 15868 89
imp 15862 15869
imp 15870 89
imp 15871 89
imp 1512 15872
imp 15873 89
imp 15874 89
all 15875
imp 15876 89
imp 15858 15877
imp 495 15878
imp 15879 89
imp 15854 15880
imp 15881 89
imp 15882 89
imp 1740 15883
imp 15884 89
imp 15885 89
all 15886
imp 15887 89
= 168 0
imp 15889 191
= 8 420
imp 15891 89
all 15892
imp 15893 89
+ 756 1
= 15895 253
imp 15896 89
all 15897
imp 15898 89
imp 15899 89
imp 15894 15900
imp 15901 89
imp 15902 89
imp 1512 15903
imp 15904 89
imp 15905 89
all 15906
imp 15907 89
imp 12311 15908
imp 495 15909
imp 15910 89
imp 15890 15911
imp 15912 89
imp 15913 89
imp 1740 15914
imp 15915 89
imp 15916 15908
imp 12311 15917
imp 495 15918
imp 15629 15621
imp 387 15920
imp 1618 15921
all 15922
spec 478 17 3377
spec 15923 6 15924
spec 15919 1 15925
mp 383 15926 3377
spec 483 5 3377
mp 1259 15927 15928
mp 1286 15929 3377
= 1264 0
imp 15931 191
= 304 756
imp 15933 89
all 15934
imp 15935 89
= 8 2645
imp 15937 89
all 15938
imp 15939 89
s 2645
+ 15941 1
= 15942 691
imp 15943 89
all 15944
imp 15945 89
imp 15946 89
imp 15940 15947
imp 15948 89
imp 15949 89
imp 2479 15950
imp 15951 89
imp 15952 89
all 15953
imp 15954 89
imp 15936 15955
imp 1618 15956
imp 15957 89
imp 15932 15958
imp 15959 89
imp 15960 89
imp 2465 15961
imp 15962 89
imp 15963 89
all 15964
imp 15965 89
imp 503 1254
imp 15853 1254
imp 2641 527
all 15969
all 15970
imp 15971 2661
imp 15972 89
imp 15973 89
imp 232 15974
imp 15975 89
imp 15976 89
all 15977
imp 15978 89
imp 15979 89
all 15980
imp 15981 89
imp 15982 15872
imp 15983 89
imp 15984 89
all 15985
imp 15986 89
imp 15858 15987
imp 495 15988
imp 15989 89
imp 15968 15990
imp 15991 89
imp 15992 89
imp 15967 15993
imp 15994 89
spec 15964 6 3377
imp 1623 15889
imp 191 15889
imp 13653 6792
imp 15999 89
imp 16000 89
imp 232 16001
imp 16002 89
imp 16003 89
all 16004
imp 16005 89
imp 16006 89
all 16007
imp 16008 89
imp 16009 13509
imp 16010 89
imp 16011 89
all 16012
imp 16013 89
imp 308 16014
imp 1618 16015
imp 16016 89
imp 15998 16017
imp 16018 89
imp 16019 89
imp 15997 16020
imp 16021 89
+ 452 1
= 16023 1264
imp 16024 89
all 16025
imp 16026 89
* 17 252
+ 16028 1
= 16029 5
imp 16030 89
all 16031
imp 16032 89
= 8 16028
imp 16034 89
all 16035
imp 16036 89
= 452 1
imp 16037 16038
imp 16033 16039
spec 214 798 3377
spec 16040 256 16041
= 15864 5
imp 16043 89
all 16044
imp 16045 89
imp 16046 89
imp 16047 15862
spec 490 256 3377
spec 16048 798 16049
mp 15778 16050 3377
mp 16027 16042 16051
mp 1269 16052 3377
imp 752 416
all 16054
all 16055
= 15452 758
imp 16057 89
all 16058
imp 16059 89
+ 763 15450
= 17 16061
imp 16062 89
all 16063
imp 16064 89
imp 16065 89
imp 16060 16066
imp 16067 89
imp 16068 89
imp 16056 16069
imp 16070 89
imp 16071 89
imp 232 16072
imp 16073 89
imp 16074 89
all 16075
imp 16076 89
imp 16077 89
all 16078
imp 16079 89
imp 15982 16022
imp 1618 16081
= 169 310
imp 16083 89
all 16084
imp 16085 89
imp 16086 89
imp 204 16087
imp 16088 89
imp 16089 89
imp 2378 16090
imp 16091 89
imp 16092 89
all 16093
imp 16094 89
imp 308 16095
imp 2310 16096
imp 16097 89
imp 855 16098
imp 16099 89
imp 16100 89
imp 2363 16101
imp 16102 89
imp 2479 16103
imp 2310 16104
all 16105
spec 880 112 3377
spec 16106 6 16107
spec 16082 798 16108
mp 495 16109 3377
= 6893 2647
imp 16111 89
all 16112
imp 16113 89
+ 2652 6891
= 17 16115
imp 16116 89
all 16117
imp 16118 89
imp 16119 89
imp 16114 16120
imp 16121 89
imp 16122 89
imp 15971 16123
imp 16124 89
imp 16125 89
imp 232 16126
imp 16127 89
imp 16128 89
all 16129
imp 16130 89
imp 16131 89
all 16132
imp 16133 89
imp 558 16134
spec 6950 5 6951
spec 16135 1 16136
mp 447 16137 3377
mp 16080 16110 16138
subst 16022 798 256 16053 16139
mp 15995 15996 16140
intro 16141
mp 15966 3377 16142
intro 16143
imp 15853 393
imp 558 15872
imp 16146 89
imp 16147 89
all 16148
imp 16149 89
imp 15858 16150
imp 495 16151
imp 16152 89
imp 16145 16153
imp 16154 89
imp 16155 89
imp 504 16156
imp 16157 89
spec 15964 5 3377
imp 15931 505
imp 1669 15950
imp 16161 89
imp 16162 89
all 16163
imp 16164 89
imp 15936 16165
imp 1618 16166
imp 16167 89
imp 16160 16168
imp 16169 89
imp 16170 89
imp 1624 16171
imp 16172 89
imp 15868 16173
imp 15862 16174
imp 558 16175
imp 15936 16176
imp 1618 16177
= 304 2645
imp 16179 89
all 16180
imp 16181 89
= 756 0
imp 16183 393
= 8 6752
imp 16185 89
all 16186
imp 16187 89
s 6752
+ 16189 1
= 16190 310
imp 16191 89
all 16192
imp 16193 89
imp 16194 89
imp 16188 16195
imp 16196 89
imp 16197 89
imp 2378 16198
imp 16199 89
imp 16200 89
all 16201
imp 16202 89
imp 16182 16203
imp 2310 16204
imp 16205 89
imp 16184 16206
imp 16207 89
imp 16208 89
imp 2363 16209
imp 16210 89
imp 15946 16211
imp 15940 16212
imp 2479 16213
imp 16182 16214
imp 2310 16215
all 16216
imp 3347 393
= 563 401
imp 16219 89
all 16220
imp 16221 89
imp 16222 89
imp 562 16223
imp 16224 89
imp 16225 89
imp 13974 16226
imp 16227 89
imp 16228 89
all 16229
imp 16230 89
imp 499 16231
imp 8088 16232
imp 16233 89
imp 506 16234
imp 16235 89
imp 16236 89
imp 16218 16237
imp 16238 89
imp 13312 16239
imp 451 16240
imp 11048 16241
imp 499 16242
imp 8088 16243
all 16244
all 16245
spec 592 112 3377
spec 16246 256 16247
spec 16217 5 16248
spec 16178 1 16249
mp 495 16250 3377
spec 483 168 3377
mp 15858 16251 16252
mp 447 16253 3377
= 330 1264
imp 16255 89
all 16256
imp 16257 89
= 25 420
imp 16259 89
all 16260
imp 16261 89
imp 1698 108
imp 16262 16263
spec 125 1 3377
spec 124 168 16265
spec 16264 256 16266
mp 1263 16267 3377
spec 102 168 3377
mp 16258 16268 16269
mp 15771 16254 16270
mp 15777 16271 3377
mp 16158 16159 16272
intro 16273
mp 15966 3377 16274
intro 16275
mp 15778 16144 16276
intro 16277
dne 16278
intro 16279
mp 1269 3377 3377
intro 16281
intro 16282
mp 1271 3377 16283
intro 16284
dne 16285
mp 1269 16280 16286
intro 16287
mp 1263 3377 3377
intro 16289
intro 16290
mp 1271 3377 16291
intro 16292
dne 16293
mp 1263 16288 16294
intro 16295
mp 1272 3377 3377
intro 16297
intro 16298
mp 1274 3377 16299
intro 16300
dne 16301
mp 1272 16296 16302
intro 16303
mp 447 3377 3377
intro 16305
intro 16306
mp 1274 3377 16307
intro 16308
dne 16309
mp 447 16304 16310
intro 16311
mp 1275 16312 3377
mp 15966 3377 16313
intro 16314
gen 16315
mp 1277 15930 16316
intro 16317
dne 16318
mp 15888 3377 16319
intro 16320
gen 16321
mp 1288 3377 16322
intro 16323
dne 16324
intro 16325
gen 16326
mp 15799 15852 16327
intro 16328
gen 16329
mp 1292 15761 16330
intro 16331
* 252 309
s 16333
+ 16334 1
= 16335 6754
imp 16336 89
all 16337
imp 16338 89
+ 6759 16333
= 17 16340
imp 16341 89
all 16342
imp 16343 89
imp 16344 89
imp 16339 16345
imp 16346 89
imp 16347 89
imp 6751 16348
imp 16349 89
imp 16350 89
imp 232 16351
imp 16352 89
imp 16353 89
all 16354
imp 16355 89
imp 16356 89
all 16357
imp 16358 89
= 7 958
imp 16360 89
all 16361
imp 16362 89
* 1 958
+ 16364 5
= 395 16365
imp 16366 89
all 16367
imp 16368 89
imp 16369 89
imp 16363 16370
imp 16371 89
imp 16372 251
imp 6748 16373
all 16374
all 16375
imp 16376 89
imp 16347 16377
imp 16378 89
imp 16379 89
all 16380
imp 16381 89
imp 16382 89
all 16383
imp 1084 251
imp 3746 16385
all 16386
all 16387
imp 16388 89
imp 6844 16389
imp 16390 89
imp 16391 89
all 16392
imp 16393 89
imp 16394 89
all 16395
imp 16396 89
* 17 127
= 511 1154
imp 16399 89
all 16400
imp 16401 89
imp 16402 89
imp 1152 16403
imp 16404 89
imp 16405 251
imp 399 16406
all 16407
all 16408
imp 16409 89
imp 435 16410
imp 16411 89
imp 16412 89
all 16413
imp 16414 89
imp 16415 89
all 16416
imp 16417 89
all 16418
all 16419
spec 1177 5 3377
spec 16420 1 16421
spec 1175 329 16422
spec 16397 16398 16423
* 395 400
s 16425
+ 16426 1
= 16427 3752
imp 16428 89
all 16429
imp 16430 89
+ 3757 16425
= 17 16432
imp 16433 89
all 16434
imp 16435 89
imp 16436 89
imp 16431 16437
imp 16438 89
imp 16439 89
imp 6808 16440
imp 16441 89
imp 16442 89
imp 232 16443
imp 16444 89
imp 16445 89
all 16446
imp 16447 89
imp 16448 89
all 16449
imp 16450 89
imp 13715 2327
all 16452
all 16453
* 309 511
s 16455
+ 16456 1
= 16457 13721
imp 16458 89
all 16459
imp 16460 89
+ 13726 16455
= 17 16462
imp 16463 89
all 16464
imp 16465 89
imp 16466 89
imp 16461 16467
imp 16468 89
imp 16469 89
imp 16454 16470
imp 16471 89
imp 16472 89
imp 232 16473
imp 16474 89
imp 16475 89
all 16476
imp 16477 89
imp 16478 89
all 16479
imp 16480 89
= 112 225
imp 16482 89
all 16483
imp 16484 89
imp 16485 89
imp 223 16486
imp 16487 89
= 252 244
imp 16489 89
all 16490
imp 16491 89
imp 16492 89
imp 242 16493
imp 16494 89
= 252 1634
imp 16496 89
all 16497
imp 16498 89
imp 16499 89
imp 1633 16500
imp 16501 89
imp 16495 16502
imp 3746 16503
all 16504
all 16505
= 112 16432
imp 16507 89
all 16508
imp 16509 89
imp 16510 89
imp 16431 16511
imp 16512 89
imp 16513 89
imp 16506 16514
imp 16515 89
imp 16516 89
imp 16488 16517
imp 16518 89
imp 16519 89
all 16520
imp 16521 89
spec 16479 5 3377
spec 16520 1 3377
s 6222
= 217 16525
imp 16526 89
all 16527
imp 16528 89
* 1 16525
+ 16530 51
= 127 16531
imp 16532 89
all 16533
imp 16534 89
imp 16535 89
imp 16529 16536
imp 16537 89
= 304 748
imp 16539 89
all 16540
imp 16541 89
= 304 2093
imp 16543 89
all 16544
imp 16545 89
s 6232
= 7 16547
imp 16548 89
all 16549
imp 16550 89
* 1 16547
+ 16552 5
= 252 16553
imp 16554 89
all 16555
imp 16556 89
imp 16557 89
imp 16551 16558
imp 16559 89
s 4838
= 7 16561
imp 16562 89
all 16563
imp 16564 89
* 1 16561
+ 16566 5
= 112 16567
imp 16568 89
all 16569
imp 16570 89
imp 16571 89
imp 16565 16572
imp 16573 89
imp 16560 16574
imp 16546 16575
spec 16375 0 3377
spec 16576 51 16577
spec 483 252 3377
mp 16542 16578 16579
mp 16538 16580 3377
mp 232 3377 16581
= 5 309
imp 16583 89
* 256 252
s 16585
= 514 16586
imp 16587 89
all 16588
imp 16589 89
* 1 16586
+ 16591 512
= 395 16592
imp 16593 89
all 16594
imp 16595 89
imp 16596 89
imp 16590 16597
imp 16598 89
+ 256 1
= 16600 2095
imp 16601 89
all 16602
imp 16603 89
= 1265 2900
imp 16605 89
all 16606
imp 16607 89
* 1264 395
s 16609
= 7 16610
imp 16611 89
all 16612
imp 16613 89
* 1 16610
+ 16615 5
= 309 16616
imp 16617 89
all 16618
imp 16619 89
imp 16620 89
imp 16614 16621
imp 16622 89
* 1264 127
s 16624
= 7 16625
imp 16626 89
all 16627
imp 16628 89
* 1 16625
+ 16630 5
= 252 16631
imp 16632 89
all 16633
imp 16634 89
imp 16635 89
imp 16629 16636
imp 16637 89
imp 16623 16638
imp 16608 16639
* 1 400
imp 1161 16372
imp 13715 16642
all 16643
spec 16644 6 3377
spec 16640 16641 16645
= 1265 6
imp 16647 89
all 16648
imp 16649 89
imp 11652 16650
spec 175 6 3377
spec 16651 309 16652
mp 1563 16653 3377
mp 16604 16646 16654
* 329 395
s 16656
= 7 16657
imp 16658 89
all 16659
imp 16660 89
* 1 16657
+ 16662 5
= 309 16663
imp 16664 89
all 16665
imp 16666 89
imp 16667 89
imp 16661 16668
imp 16669 89
= 1629 16610
imp 16671 89
all 16672
imp 16673 89
+ 16615 1627
= 309 16675
imp 16676 89
all 16677
imp 16678 89
imp 16679 89
imp 16674 16680
imp 16681 89
imp 16670 16682
imp 10854 16683
* 256 309
s 16685
= 2314 16686
imp 16687 89
all 16688
imp 16689 89
* 1 16686
+ 16691 2312
= 400 16692
imp 16693 89
all 16694
imp 16695 89
imp 16696 89
imp 16690 16697
imp 16698 89
imp 1161 16699
imp 2072 16700
all 16701
spec 16702 5 3377
spec 16684 1 16703
mp 1563 16704 3377
all 16644
imp 13755 1194
all 16707
all 16708
= 330 2900
imp 16710 89
all 16711
imp 16712 89
imp 683 16670
imp 16713 16714
imp 16709 16715
* 168 511
s 16717
= 7 16718
imp 16719 89
all 16720
imp 16721 89
* 1 16718
+ 16723 5
= 1626 16724
imp 16725 89
all 16726
imp 16727 89
imp 16728 89
imp 16722 16729
imp 16730 89
imp 16731 1161
imp 5721 16732
all 16733
all 16734
imp 16372 1161
imp 13715 16736
imp 16735 16737
all 16738
* 168 1626
s 16740
= 7 16741
imp 16742 89
all 16743
imp 16744 89
* 1 16741
+ 16746 5
= 2311 16747
imp 16748 89
all 16749
imp 16750 89
imp 16751 89
imp 16745 16752
imp 16753 89
imp 16754 1193
imp 1069 16755
all 16756
all 16757
imp 1084 1193
imp 1201 16759
imp 16758 16760
all 16761
all 16762
* 168 2311
s 16764
= 7 16765
imp 16766 89
all 16767
imp 16768 89
* 1 16765
+ 16770 5
= 2073 16771
imp 16772 89
all 16773
imp 16774 89
imp 16775 89
imp 16769 16776
imp 16777 89
= 1626 1077
imp 16779 89
all 16780
imp 16781 89
imp 16782 89
imp 1075 16783
imp 16784 89
imp 16778 16785
imp 1069 16786
all 16787
all 16788
= 400 1125
imp 16790 89
all 16791
imp 16792 89
imp 16793 89
imp 1123 16794
imp 16795 89
imp 16796 16731
imp 1201 16797
imp 16789 16798
all 16799
all 16800
all 16801
* 168 2073
s 16803
= 7 16804
imp 16805 89
all 16806
imp 16807 89
* 1 16804
+ 16809 5
= 2152 16810
imp 16811 89
all 16812
imp 16813 89
imp 16814 89
imp 16808 16815
imp 16816 89
imp 16817 1084
imp 1069 16818
all 16819
all 16820
imp 1208 16754
imp 1201 16822
imp 16821 16823
all 16824
all 16825
all 16826
all 16827
= 4225 1186
imp 16829 89
all 16830
imp 16831 89
imp 16832 89
imp 1184 16833
imp 16834 89
imp 16835 1084
imp 1069 16836
all 16837
all 16838
= 2073 1077
imp 16840 89
all 16841
imp 16842 89
imp 16843 89
imp 1075 16844
imp 16845 89
imp 1208 16846
imp 1201 16847
imp 16839 16848
all 16849
all 16850
all 16851
all 16852
all 16853
spec 1217 252 3377
spec 16854 127 16855
spec 16828 112 16856
spec 16802 17 16857
spec 16763 2093 16858
spec 16739 5 16859
spec 16716 1 16860
mp 16706 16861 3377
mp 6748 16862 3377
mp 251 16863 3377
mp 16372 16705 16864
mp 16599 16655 16865
intro 16866
= 25 400
imp 16868 89
all 16869
imp 16870 89
imp 1935 11652
imp 121 16872
spec 210 5 3377
spec 16873 309 16874
= 330 6
imp 16876 89
all 16877
imp 16878 89
imp 16879 121
spec 896 5 3377
spec 16880 309 16881
mp 6748 16882 3377
mp 16871 16875 16883
mp 16584 16884 3377
mp 1563 16867 16885
mp 526 3377 16886
intro 16887
* 17 1626
s 16889
+ 16890 1
* 7012 127
s 16892
= 16891 16893
imp 16894 89
all 16895
imp 16896 89
* 1 16893
+ 16898 16889
= 252 16899
imp 16900 89
all 16901
imp 16902 89
imp 16903 89
imp 16897 16904
imp 16905 89
subst 1441 5 309 3377 6390
* 13759 127
s 16908
= 1629 16909
imp 16910 89
all 16911
imp 16912 89
* 1 16909
+ 16914 1627
= 252 16915
imp 16916 89
all 16917
imp 16918 89
imp 16919 89
imp 16913 16920
imp 16921 89
* 2095 112
s 16923
= 7 16924
imp 16925 89
all 16926
imp 16927 89
* 1 16924
+ 16929 5
= 127 16930
imp 16931 89
all 16932
imp 16933 89
imp 16934 89
imp 16928 16935
imp 16936 89
= 2094 16924
imp 16938 89
all 16939
imp 16940 89
+ 16929 309
= 127 16942
imp 16943 89
all 16944
imp 16945 89
imp 16946 89
imp 16941 16947
imp 16948 89
* 2900 127
s 16950
= 2229 16951
imp 16952 89
all 16953
imp 16954 89
* 1 16951
+ 16956 400
= 252 16957
imp 16958 89
all 16959
imp 16960 89
imp 16961 89
imp 16955 16962
imp 16963 89
= 7 16951
imp 16965 89
all 16966
imp 16967 89
+ 16956 5
= 252 16969
imp 16970 89
all 16971
imp 16972 89
imp 16973 89
imp 16968 16974
imp 16975 89
imp 16976 12477
imp 16964 16977
* 3032 252
s 16979
= 169 16980
imp 16981 89
all 16982
imp 16983 89
* 1 16980
+ 16985 17
= 395 16986
imp 16987 89
all 16988
imp 16989 89
imp 16990 89
imp 16984 16991
imp 16992 89
= 7 16980
imp 16994 89
all 16995
imp 16996 89
+ 16985 5
= 395 16998
imp 16999 89
all 17000
imp 17001 89
imp 17002 89
imp 16997 17003
imp 17004 89
imp 17005 104
imp 16993 17006
all 17007
= 169 16657
imp 17009 89
all 17010
imp 17011 89
+ 16662 17
= 309 17013
imp 17014 89
all 17015
imp 17016 89
imp 17017 89
imp 17012 17018
imp 17019 89
imp 16670 104
imp 17020 17021
all 17022
all 17023
= 400 664
imp 17025 89
all 17026
imp 17027 89
imp 17028 89
imp 662 17029
imp 17030 89
= 400 676
imp 17032 89
all 17033
imp 17034 89
imp 17035 89
imp 675 17036
imp 17037 89
imp 17038 104
imp 17031 17039
all 17040
all 17041
all 17042
spec 689 112 3377
spec 17043 17 17044
spec 17024 309 17045
spec 17008 395 17046
spec 16978 1 17047
* 2095 252
s 17049
= 2094 17050
imp 17051 89
all 17052
imp 17053 89
* 1 17050
+ 17055 309
= 395 17056
imp 17057 89
all 17058
imp 17059 89
imp 17060 89
imp 17054 17061
imp 17062 89
= 2229 2095
imp 17064 89
all 17065
imp 17066 89
= 2901 2900
imp 17068 89
all 17069
imp 17070 89
* 2900 395
s 17072
= 7 17073
imp 17074 89
all 17075
imp 17076 89
* 1 17073
+ 17078 5
= 309 17079
imp 17080 89
all 17081
imp 17082 89
imp 17083 89
imp 17077 17084
imp 17085 89
imp 17086 16976
imp 17071 17087
spec 16644 309 3377
spec 17088 395 17089
spec 92 2093 3377
mp 17067 17090 17091
mp 17063 17092 3377
mp 16949 17048 17093
= 169 1002
imp 17095 89
all 17096
imp 17097 89
* 1 1002
+ 17099 17
= 252 17100
imp 17101 89
all 17102
imp 17103 89
imp 17104 89
imp 17098 17105
imp 17106 89
subst 17107 5 309 3377 3377
mp 16937 17094 17108
subst 16922 395 1 17109 3377
subst 16906 309 5 16907 17110
mp 526 3377 17111
intro 17112
mp 16584 16888 17113
intro 17114
dne 17115
intro 17116
intro 17117
gen 17118
gen 17119
mp 6751 3377 17120
mp 16347 17121 3377
intro 17122
mp 16350 16582 17123
intro 17124
mp 16353 16524 17125
intro 17126
mp 16522 16523 17127
intro 17128
intro 17129
mp 16376 3377 3377
intro 17131
intro 17132
mp 16378 3377 17133
intro 17134
dne 17135
mp 16376 17130 17136
intro 17137
mp 16347 3377 3377
intro 17139
intro 17140
mp 16378 3377 17141
intro 17142
dne 17143
mp 16347 17138 17144
intro 17145
mp 16379 17146 3377
mp 16481 3377 17147
intro 17148
gen 17149
mp 16381 3377 17150
intro 17151
dne 17152
mp 16451 3377 17153
intro 17154
gen 17155
mp 16384 16424 17156
intro 17157
dne 17158
intro 17159
mp 435 3377 3377
intro 17161
intro 17162
mp 821 3377 17163
intro 17164
dne 17165
mp 435 17160 17166
intro 17167
mp 820 3377 3377
intro 17169
intro 17170
mp 821 3377 17171
intro 17172
dne 17173
mp 820 17168 17174
intro 17175
mp 822 3377 3377
intro 17177
intro 17178
mp 824 3377 17179
intro 17180
dne 17181
mp 822 17176 17182
intro 17183
mp 232 3377 3377
intro 17185
intro 17186
mp 824 3377 17187
intro 17188
dne 17189
mp 232 17184 17190
intro 17191
mp 825 17192 3377
mp 16359 3377 17193
intro 17194
gen 17195
mp 827 3377 17196
intro 17197
dne 17198
mp 6744 3377 17199
intro 17200
gen 17201
mp 830 3377 17202
intro 17203
dne 17204
intro 17205
gen 17206
gen 17207
gen 17208
mp 1249 16332 17209
intro 17210
* 329 309
s 17212
= 7 17213
imp 17214 89
all 17215
imp 17216 89
* 1 17213
+ 17218 5
= 400 17219
imp 17220 89
all 17221
imp 17222 89
imp 17223 89
imp 17217 17224
imp 17225 89
imp 17226 89
all 17227
imp 1193 89
all 17229
imp 17230 89
= 1626 244
imp 17232 89
all 17233
imp 17234 89
imp 17235 89
imp 242 17236
imp 17237 89
imp 17238 89
all 17239
imp 17240 89
all 17241
spec 746 395 3377
spec 17242 252 17243
spec 17231 5 17244
= 169 17213
imp 17246 89
all 17247
imp 17248 89
+ 17218 17
= 400 17250
imp 17251 89
all 17252
imp 17253 89
imp 17254 89
imp 17249 17255
imp 17256 89
* 420 400
s 17258
= 7 17259
imp 17260 89
all 17261
imp 17262 89
* 1 17259
+ 17264 5
= 511 17265
imp 17266 89
all 17267
imp 17268 89
imp 17269 89
imp 17263 17270
imp 17271 89
= 169 961
imp 17273 89
all 17274
imp 17275 89
* 1 961
+ 17277 17
= 395 17278
imp 17279 89
all 17280
imp 17281 89
imp 17282 89
imp 17276 17283
imp 17284 89
= 7 961
imp 17286 89
all 17287
imp 17288 89
+ 17277 5
= 395 17290
imp 17291 89
all 17292
imp 17293 89
imp 17294 89
imp 17289 17295
imp 17296 89
* 420 395
s 17298
= 169 17299
imp 17300 89
all 17301
imp 17302 89
* 1 17299
+ 17304 17
= 309 17305
imp 17306 89
all 17307
imp 17308 89
imp 17309 89
imp 17303 17310
imp 17311 89
= 7 17299
imp 17313 89
all 17314
imp 17315 89
+ 17304 5
= 309 17317
imp 17318 89
all 17319
imp 17320 89
imp 17321 89
imp 17316 17322
imp 17323 89
imp 17324 104
imp 17312 17325
* 531 309
s 17327
= 169 17328
imp 17329 89
all 17330
imp 17331 89
* 1 17328
+ 17333 17
= 400 17334
imp 17335 89
all 17336
imp 17337 89
imp 17338 89
imp 17332 17339
imp 17340 89
= 7 17328
imp 17342 89
all 17343
imp 17344 89
+ 17333 5
= 400 17346
imp 17347 89
all 17348
imp 17349 89
imp 17350 89
imp 17345 17351
imp 17352 89
imp 17353 104
imp 17341 17354
all 17355
* 329 400
s 17357
= 169 17358
imp 17359 89
all 17360
imp 17361 89
* 1 17358
+ 17363 17
= 511 17364
imp 17365 89
all 17366
imp 17367 89
imp 17368 89
imp 17362 17369
imp 17370 89
= 7 17358
imp 17372 89
all 17373
imp 17374 89
+ 17363 5
= 511 17376
imp 17377 89
all 17378
imp 17379 89
imp 17380 89
imp 17375 17381
imp 17382 89
imp 17383 104
imp 17371 17384
all 17385
all 17386
= 1626 664
imp 17388 89
all 17389
imp 17390 89
imp 17391 89
imp 662 17392
imp 17393 89
= 1626 676
imp 17395 89
all 17396
imp 17397 89
imp 17398 89
imp 675 17399
imp 17400 89
imp 17401 104
imp 17394 17402
all 17403
all 17404
all 17405
spec 689 252 3377
spec 17406 127 17407
spec 17387 17 17408
spec 17356 1 17409
spec 17326 5 17410
= 563 252
imp 17412 89
all 17413
imp 17414 89
imp 17272 17324
imp 17415 17416
imp 399 16732
all 17418
spec 17419 17 3377
spec 17417 1 17420
mp 13003 17421 3377
mp 17226 17422 3377
mp 17297 17411 17423
mp 17285 17424 3377
subst 17272 1 5 17425 3377
mp 17257 3377 17426
intro 17427
gen 17428
mp 17228 17245 17429
intro 17430
dne 17431
intro 17432
intro 17433
intro 17434
gen 17435
gen 17436
gen 17437
gen 17438
gen 17439
gen 17440
gen 17441
mp 1218 17211 17442
intro 17443
imp 562 908
imp 308 17445
all 17446
+ 3823 1
= 17448 5
imp 17449 89
all 17450
imp 17451 89
imp 17452 89
imp 17447 17453
imp 17454 89
imp 17455 89
imp 308 17456
imp 17457 89
imp 17458 89
all 17459
+ 3969 1
= 17461 5
imp 17462 89
all 17463
imp 17464 89
imp 17465 89
imp 911 17466
imp 17467 89
imp 17468 89
imp 308 17469
imp 17470 89
imp 17471 89
all 17472
imp 17473 89
spec 921 113 3377
spec 17474 5 17475
imp 1193 251
imp 510 17477
all 17478
all 17479
imp 17480 89
imp 1480 17481
imp 17482 89
imp 17483 89
all 17484
imp 17485 89
imp 17486 89
all 17487
imp 17488 89
imp 1161 1132
imp 399 17490
all 17491
all 17492
imp 17493 89
all 17494
imp 1383 908
imp 308 17496
all 17497
imp 1193 1132
imp 510 17499
all 17500
all 17501
imp 17502 89
all 17503
imp 17504 89
imp 11112 17505
imp 17498 17506
imp 308 17507
imp 16731 1132
imp 1069 17509
all 17510
all 17511
imp 17512 89
all 17513
imp 17514 89
imp 3968 17515
imp 911 17516
imp 308 17517
all 17518
= 2142 5
imp 17520 89
all 17521
imp 17522 89
= 2311 1077
imp 17524 89
all 17525
imp 17526 89
imp 17527 89
imp 1075 17528
imp 17529 89
imp 17530 1132
imp 1069 17531
all 17532
all 17533
imp 17534 89
all 17535
imp 17536 89
imp 17523 17537
imp 911 17538
imp 308 17539
all 17540
all 17541
spec 1145 127 3377
spec 17542 112 17543
spec 17519 17 17544
spec 17508 1 17545
mp 308 17546 3377
mp 17447 17547 3377
= 1619 3823
imp 17549 89
all 17550
imp 17551 89
= 2251 3969
imp 17553 89
all 17554
imp 17555 89
imp 17465 11112
imp 17556 17557
= 2750 17
imp 17559 89
all 17560
imp 17561 89
imp 108 3968
imp 17562 17563
all 17564
spec 125 127 3377
spec 17565 11805 17566
spec 17558 1 17567
= 11805 11805
spec 17550 5 3377
refl 11805
law 17571
mp 17569 17570 17572
intro 17573
mp 17552 17568 17574
mp 17452 17575 3377
mp 3690 17548 17576
imp 16731 251
imp 1563 17578
all 17579
all 17580
imp 17581 89
imp 11308 17582
imp 17583 89
imp 17584 89
all 17585
imp 17586 89
imp 17587 89
all 17588
imp 17589 89
* 531 112
s 17591
= 563 17592
imp 17593 89
all 17594
imp 17595 89
* 1 17592
+ 17597 127
= 5 17598
imp 17599 89
all 17600
imp 17601 89
imp 17602 89
imp 17596 17603
imp 17604 89
= 127 16365
imp 17606 89
all 17607
imp 17608 89
imp 17609 89
imp 16363 17610
imp 17611 89
= 112 16365
imp 17613 89
all 17614
imp 17615 89
imp 17616 89
imp 16363 17617
imp 17618 89
imp 17612 17619
imp 510 17620
all 17621
all 17622
imp 17623 89
imp 17605 17624
imp 17625 89
imp 17626 89
all 17627
imp 1383 993
imp 308 17629
all 17630
imp 2382 1055
imp 308 17632
all 17633
* 748 127
s 17635
= 169 17636
imp 17637 89
all 17638
imp 17639 89
* 1 17636
+ 17641 17
= 5 17642
imp 17643 89
all 17644
imp 17645 89
imp 17646 89
imp 17640 17647
imp 17648 89
= 252 1077
imp 17650 89
all 17651
imp 17652 89
imp 17653 89
imp 1075 17654
imp 17655 89
imp 17656 1091
imp 1563 17657
all 17658
all 17659
imp 17660 89
imp 17649 17661
imp 17662 89
imp 17663 89
all 17664
imp 17665 89
imp 451 17666
imp 17634 17667
imp 499 17668
imp 451 949
imp 308 17670
all 17671
= 5 17278
imp 17673 89
all 17674
imp 17675 89
imp 17676 89
imp 17276 17677
imp 17678 89
= 395 1154
imp 17680 89
all 17681
imp 17682 89
imp 17683 89
imp 1152 17684
imp 17685 89
= 112 1154
imp 17687 89
all 17688
imp 17689 89
imp 17690 89
imp 1152 17691
imp 17692 89
imp 17686 17693
imp 1069 17694
all 17695
all 17696
imp 17697 89
imp 17679 17698
imp 17699 89
imp 17700 89
all 17701
imp 17702 89
imp 562 17703
imp 17672 17704
imp 945 17705
all 17706
spec 1107 1 3377
spec 1106 5 17708
spec 17707 112 17709
spec 17669 17 17710
mp 387 17711 3377
mp 17631 17712 3377
= 17461 17
imp 17714 89
all 17715
imp 17716 89
= 113 3969
imp 17718 89
all 17719
imp 17720 89
= 128 9304
imp 17722 89
all 17723
imp 17724 89
= 9305 5
imp 17726 89
all 17727
imp 17728 89
imp 17729 1117
imp 17725 17730
spec 6218 3823 6219
spec 17731 5 17732
+ 17 252
= 17734 3823
spec 17719 252 3377
spec 11842 252 11843
mp 17735 17736 17737
intro 17738
mp 17721 17733 17739
mp 17717 17740 3377
mp 117 17713 17741
imp 16754 251
imp 2719 17743
all 17744
all 17745
imp 17746 89
imp 2737 17747
imp 17748 89
imp 17749 89
all 17750
imp 17751 89
imp 17752 89
all 17753
imp 17754 89
spec 17753 1 3377
imp 1193 17619
imp 510 17757
all 17758
all 17759
imp 17760 89
imp 17605 17761
imp 17762 89
spec 17585 17 3377
mp 17605 3377 3377
= 252 16663
imp 17766 89
all 17767
imp 17768 89
imp 17769 89
imp 16661 17770
imp 17771 89
= 127 16663
imp 17773 89
all 17774
imp 17775 89
imp 17776 89
imp 16661 17777
imp 17778 89
imp 17772 17779
imp 10834 17780
= 252 1154
imp 17782 89
all 17783
imp 17784 89
imp 17785 89
imp 1152 17786
imp 17787 89
imp 17686 17788
imp 2719 17789
all 17790
spec 17791 5 3377
spec 17781 1 17792
mp 510 17793 3377
* 329 511
s 17795
= 7 17796
imp 17797 89
all 17798
imp 17799 89
* 1 17796
+ 17801 5
= 1626 17802
imp 17803 89
all 17804
imp 17805 89
imp 17806 89
imp 17800 17807
imp 17808 89
imp 17809 17772
imp 10834 17810
imp 16754 17686
imp 2719 17812
all 17813
spec 17814 5 3377
spec 17811 1 17815
mp 510 17816 3377
mp 1193 17817 3377
mp 17612 17794 17818
intro 17819
intro 17820
gen 17821
gen 17822
mp 17760 17765 17823
intro 17824
mp 17763 17764 17825
intro 17826
mp 17587 17756 17827
intro 17828
intro 17829
mp 17623 3377 3377
intro 17831
intro 17832
mp 17625 3377 17833
intro 17834
dne 17835
mp 17623 17830 17836
intro 17837
intro 17765
intro 17839
mp 17625 3377 17840
intro 17841
dne 17842
mp 17605 17838 17843
intro 17844
mp 17626 17845 3377
mp 17755 3377 17846
intro 17847
gen 17848
mp 17628 17742 17849
intro 17850
dne 17851
mp 17590 3377 17852
intro 17853
gen 17854
mp 17495 17577 17855
intro 17856
dne 17857
intro 17858
mp 17452 3377 3377
intro 17860
intro 17861
mp 17454 3377 17862
intro 17863
dne 17864
mp 17452 17859 17865
intro 17866
mp 17447 3377 3377
intro 17868
intro 17869
mp 17454 3377 17870
intro 17871
dne 17872
mp 17447 17867 17873
intro 17874
mp 17455 3377 3377
intro 17876
intro 17877
mp 17457 3377 17878
intro 17879
dne 17880
mp 17455 17875 17881
intro 17882
mp 308 3377 3377
intro 17884
intro 17885
mp 17457 3377 17886
intro 17887
dne 17888
mp 308 17883 17889
intro 17890
mp 17458 17891 3377
mp 17489 3377 17892
intro 17893
gen 17894
mp 17460 17476 17895
intro 17896
dne 17897
gen 17898
gen 17899
gen 17900
gen 17901
mp 1178 17444 17902
intro 17903
imp 1161 17619
imp 11804 17905
all 17906
all 17907
imp 17908 89
all 17909
imp 17910 89
imp 451 17911
all 17912
= 25 17
imp 17914 89
all 17915
imp 17916 89
spec 17912 5 3377
spec 92 5 3377
mp 17917 17918 17919
intro 17920
= 169 420
imp 17922 89
all 17923
imp 17924 89
imp 17925 17905
all 17926
all 17927
imp 17928 89
all 17929
imp 17930 89
imp 1000 17931
imp 17912 17932
all 17933
= 2 17
imp 17935 89
all 17936
imp 17937 89
imp 236 1133
all 17939
all 17940
imp 17941 89
all 17942
imp 17943 89
imp 17938 17944
ind 17912
= 0 244
imp 17947 89
all 17948
imp 17949 89
imp 17950 89
imp 242 17951
imp 17952 89
imp 16372 17953
imp 236 17954
all 17955
all 17956
spec 17942 0 3377
= 330 0
imp 17959 89
all 17960
imp 17961 89
imp 97 11652
imp 17962 17963
spec 13012 0 13013
spec 17964 5 17965
mp 236 17966 3377
spec 97 5 3377
mp 17938 17967 17968
mp 12998 12999 17969
intro 17970
dne 17971
intro 17972
intro 17973
gen 17974
gen 17975
mp 17957 17958 17976
intro 17977
intro 17978
mp 17945 17946 17979
mp 451 3377 3377
= 169 531
imp 17982 89
all 17983
imp 17984 89
imp 1193 1091
imp 17985 17986
all 17987
all 17988
imp 17989 89
all 17990
imp 17991 89
imp 16670 89
all 17993
imp 1161 89
all 17995
imp 17996 89
= 511 244
imp 17998 89
all 17999
imp 18000 89
imp 18001 89
imp 242 18002
imp 18003 89
imp 18004 89
all 18005
imp 18006 89
all 18007
spec 746 252 3377
spec 18008 127 18009
spec 17997 5 18010
imp 16731 17693
imp 752 18012
all 18013
all 18014
imp 18015 89
all 18016
imp 18017 89
* 420 252
s 18019
= 169 18020
imp 18021 89
all 18022
imp 18023 89
* 1 18020
+ 18025 17
= 5 18026
imp 18027 89
all 18028
imp 18029 89
imp 18030 89
imp 18024 18031
imp 18032 89
imp 17788 17693
imp 399 18034
all 18035
all 18036
imp 18037 89
imp 18033 18038
imp 18039 89
imp 18040 89
all 18041
= 59 395
imp 18043 89
all 18044
imp 18045 89
imp 1383 18046
imp 308 18047
all 18048
* 531 395
s 18050
= 169 18051
imp 18052 89
all 18053
imp 18054 89
* 1 18051
+ 18056 17
= 5 18057
imp 18058 89
all 18059
imp 18060 89
imp 18061 89
imp 18055 18062
imp 18063 89
= 395 1186
imp 18065 89
all 18066
imp 18067 89
imp 18068 89
imp 1184 18069
imp 18070 89
= 112 1186
imp 18072 89
all 18073
imp 18074 89
imp 18075 89
imp 1184 18076
imp 18077 89
imp 18071 18078
imp 510 18079
all 18080
all 18081
imp 18082 89
imp 18064 18083
imp 18084 89
imp 18085 89
all 18086
imp 18087 89
imp 1383 18088
imp 18049 18089
imp 1605 18090
= 59 309
imp 18092 89
all 18093
imp 18094 89
imp 451 18095
imp 308 18096
all 18097
= 5 17250
imp 18099 89
all 18100
imp 18101 89
imp 18102 89
imp 17249 18103
imp 18104 89
= 309 16724
imp 18106 89
all 18107
imp 18108 89
imp 18109 89
imp 16722 18110
imp 18111 89
= 112 16724
imp 18113 89
all 18114
imp 18115 89
imp 18116 89
imp 16722 18117
imp 18118 89
imp 18112 18119
imp 1069 18120
all 18121
all 18122
imp 18123 89
imp 18105 18124
imp 18125 89
imp 18126 89
all 18127
imp 18128 89
imp 2382 18129
imp 18098 18130
imp 2284 18131
all 18132
= 400 1077
imp 18134 89
all 18135
imp 18136 89
imp 18137 89
imp 1075 18138
imp 18139 89
imp 18140 1091
imp 1069 18141
all 18142
all 18143
imp 18144 89
imp 1065 18145
imp 18146 89
imp 18147 89
all 18148
imp 18149 89
imp 451 18150
imp 1058 18151
imp 499 18152
all 18153
all 18154
spec 1107 5 3377
spec 18155 112 18156
spec 18133 17 18157
spec 18091 1 18158
mp 945 18159 3377
imp 2993 18046
imp 308 18161
spec 18162 1 3377
mp 308 18163 3377
= 128 395
imp 18165 89
all 18166
imp 18167 89
imp 3690 108
imp 9571 18169
spec 124 112 16265
spec 18170 252 18171
mp 562 18172 3377
mp 18168 18173 3377
mp 2382 18164 18174
intro 18175
intro 18176
gen 18177
mp 952 18160 18178
= 2750 127
imp 18180 89
all 18181
imp 18182 89
imp 17523 108
imp 16871 18184
spec 124 395 16265
spec 18185 112 18186
* 420 309
s 18188
= 7 18189
imp 18190 89
all 18191
imp 18192 89
* 1 18189
+ 18194 5
= 400 18195
imp 18196 89
all 18197
imp 18198 89
imp 18199 89
imp 18193 18200
imp 18201 89
imp 18202 2228
imp 1193 2899
all 18204
imp 17238 3031
all 18206
all 18207
spec 1112 395 3377
spec 18208 252 18209
spec 18205 17 18210
spec 18203 1 18211
mp 16670 18212 3377
mp 2993 18187 18213
mp 18183 18214 3377
mp 562 18179 18215
imp 16754 18078
imp 2641 18217
all 18218
all 18219
imp 18220 89
all 18221
imp 18222 89
spec 18221 1 3377
= 5 252
imp 18225 89
= 330 309
imp 18227 89
all 18228
imp 18229 89
= 395 17376
imp 18231 89
all 18232
imp 18233 89
imp 18234 89
imp 17375 18235
imp 18236 89
= 127 17376
imp 18238 89
all 18239
imp 18240 89
imp 18241 89
imp 17375 18242
imp 18243 89
imp 18237 18244
imp 18230 18245
= 252 16724
imp 18247 89
all 18248
imp 18249 89
imp 18250 89
imp 16722 18251
imp 18252 89
imp 18112 18253
imp 1563 18254
all 18255
spec 18256 5 3377
spec 18246 1 18257
mp 399 18258 3377
* 329 1626
s 18260
= 7 18261
imp 18262 89
all 18263
imp 18264 89
* 1 18261
+ 18266 5
= 2311 18267
imp 18268 89
all 18269
imp 18270 89
imp 18271 89
imp 18265 18272
imp 18273 89
imp 18274 18237
imp 18230 18275
imp 16778 18112
imp 1563 18277
all 18278
spec 18279 5 3377
spec 18276 1 18280
mp 399 18281 3377
mp 16731 18282 3377
mp 17788 18259 18283
intro 18284
spec 16873 252 16874
spec 16880 252 16881
mp 752 18287 3377
mp 2261 18286 18288
mp 18226 18289 3377
mp 399 18285 18290
mp 17693 3377 18291
intro 18292
* 6 400
s 18294
= 169 18295
imp 18296 89
all 18297
imp 18298 89
* 1 18295
+ 18300 17
= 127 18301
imp 18302 89
all 18303
imp 18304 89
imp 18305 89
imp 18299 18306
imp 18307 89
subst 1441 5 252 3377 6390
* 748 511
s 18310
= 7 18311
imp 18312 89
all 18313
imp 18314 89
* 1 18311
+ 18316 5
= 1626 18317
imp 18318 89
all 18319
imp 18320 89
imp 18321 89
imp 18315 18322
imp 18323 89
* 2093 400
s 18325
= 7 18326
imp 18327 89
all 18328
imp 18329 89
* 1 18326
+ 18331 5
= 127 18332
imp 18333 89
all 18334
imp 18335 89
imp 18336 89
imp 18330 18337
imp 18338 89
= 563 18311
imp 18340 89
all 18341
imp 18342 89
+ 18316 127
= 1626 18344
imp 18345 89
all 18346
imp 18347 89
imp 18348 89
imp 18343 18349
imp 18350 89
* 2093 1626
s 18352
= 1384 18353
imp 18354 89
all 18355
imp 18356 89
* 1 18353
+ 18358 252
= 2311 18359
imp 18360 89
all 18361
imp 18362 89
imp 18363 89
imp 18357 18364
imp 18365 89
= 7 18353
imp 18367 89
all 18368
imp 18369 89
+ 18358 5
= 2311 18371
imp 18372 89
all 18373
imp 18374 89
imp 18375 89
imp 18370 18376
imp 18377 89
imp 18378 6986
imp 18366 18379
* 2095 2311
s 18381
= 169 18382
imp 18383 89
all 18384
imp 18385 89
* 1 18382
+ 18387 17
= 2073 18388
imp 18389 89
all 18390
imp 18391 89
imp 18392 89
imp 18386 18393
imp 18394 89
= 7 18382
imp 18396 89
all 18397
imp 18398 89
+ 18387 5
= 2073 18400
imp 18401 89
all 18402
imp 18403 89
imp 18404 89
imp 18399 18405
imp 18406 89
imp 18407 104
imp 18395 18408
all 18409
* 329 2073
s 18411
= 169 18412
imp 18413 89
all 18414
imp 18415 89
* 1 18412
+ 18417 17
= 2152 18418
imp 18419 89
all 18420
imp 18421 89
imp 18422 89
imp 18416 18423
imp 18424 89
= 7 18412
imp 18426 89
all 18427
imp 18428 89
+ 18417 5
= 2152 18430
imp 18431 89
all 18432
imp 18433 89
imp 18434 89
imp 18429 18435
imp 18436 89
imp 18437 104
imp 18425 18438
all 18439
all 18440
= 4225 664
imp 18442 89
all 18443
imp 18444 89
imp 18445 89
imp 662 18446
imp 18447 89
= 4225 676
imp 18449 89
all 18450
imp 18451 89
imp 18452 89
imp 675 18453
imp 18454 89
imp 18455 104
imp 18448 18456
all 18457
all 18458
all 18459
spec 689 511 3377
spec 18460 400 18461
spec 18441 252 18462
spec 18410 112 18463
spec 18380 1 18464
mp 18351 18465 3377
mp 18324 18466 3377
subst 18339 112 1 18467 3377
intro 18468
* 6 1626
s 18470
= 169 18471
imp 18472 89
all 18473
imp 18474 89
* 1 18471
+ 18476 17
= 2311 18477
imp 18478 89
all 18479
imp 18480 89
imp 18481 89
imp 18475 18482
imp 18483 89
refl 252
law 18485
subst 3959 252 5 18309 18486
subst 18484 5 252 18487 3377
mp 18324 18469 18488
subst 18308 252 5 18309 18489
mp 17693 3377 18490
intro 18491
mp 18226 18293 18492
intro 18493
dne 18494
intro 18495
intro 18496
gen 18497
gen 18498
mp 18015 18224 18499
intro 18500
intro 18501
mp 18037 3377 3377
intro 18503
intro 18504
mp 18039 3377 18505
intro 18506
dne 18507
mp 18037 18502 18508
intro 18509
mp 18033 3377 3377
intro 18511
intro 18512
mp 18039 3377 18513
intro 18514
dne 18515
mp 18033 18510 18516
intro 18517
mp 18040 18518 3377
mp 18223 3377 18519
intro 18520
gen 18521
mp 18042 18216 18522
intro 18523
dne 18524
mp 18018 3377 18525
intro 18526
gen 18527
mp 17994 18011 18528
intro 18529
dne 18530
mp 17992 3377 18531
intro 18532
gen 18533
mp 17910 17981 18534
intro 18535
dne 18536
intro 18537
= 25 168
imp 18539 89
all 18540
imp 18541 89
imp 186 108
imp 18542 18543
spec 124 193 16265
spec 18544 17 18545
spec 102 1 3377
mp 102 18546 18547
mp 1000 18548 3377
mp 451 18538 18549
intro 18550
intro 18551
gen 18552
mp 17934 17980 18553
mp 17913 17921 18554
intro 18555
intro 18556
intro 18557
gen 18558
gen 18559
gen 18560
gen 18561
mp 1146 17904 18562
intro 18563
mp 248 3377 3377
intro 18565
intro 18566
mp 250 3377 18567
intro 18568
dne 18569
+ 5 243
= 18571 127
spec 9569 243 3377
* 5 658
+ 17 18574
= 18575 1
subst 3940 127 244 3377 12480
spec 8033 243 8034
subst 18576 244 127 18577 18578
mp 18572 18573 18579
intro 18580
mp 9571 3377 18581
intro 18582
gen 18583
mp 247 18570 18584
intro 18585
dne 18586
intro 18587
gen 18588
gen 18589
gen 18590
gen 18591
mp 1113 18564 18592
intro 18593
s 12427
* 18595 1
* 18020 17
s 18597
= 18596 18598
imp 18599 89
all 18600
imp 18601 89
imp 1949 18602
all 18603
imp 18604 89
all 18605
imp 204 949
imp 308 18607
all 18608
* 6 395
s 18610
* 18611 1
* 16657 17
s 18613
= 18612 18614
imp 18615 89
all 18616
imp 18617 89
imp 1000 18618
all 18619
imp 18620 89
all 18621
imp 18622 89
imp 18609 18623
imp 945 18624
spec 1017 17 3377
spec 18625 5 18626
mp 499 18627 3377
mp 1058 18628 3377
= 330 18020
imp 18630 89
all 18631
imp 18632 89
+ 18025 112
= 5 18634
imp 18635 89
all 18636
imp 18637 89
imp 18638 89
imp 18633 18639
imp 18640 89
imp 1161 17693
imp 399 18642
all 18643
all 18644
imp 18645 89
imp 18641 18646
imp 18647 89
imp 18648 89
all 18649
imp 18650 89
* 658 5
s 18652
* 657 252
+ 18654 17
* 18653 18655
+ 252 18656
= 18657 664
imp 18658 89
all 18659
imp 18660 89
imp 18661 89
imp 662 18662
imp 18663 89
* 18051 112
s 18665
* 18050 309
+ 18667 127
* 18666 18668
+ 309 18669
= 18670 1077
imp 18671 89
all 18672
imp 18673 89
imp 18674 89
imp 1075 18675
imp 18676 89
imp 1084 18677
imp 1069 18678
all 18679
all 18680
imp 18681 89
imp 18664 18682
imp 18683 89
s 643
* 237 127
+ 18686 5
* 18685 18687
+ 127 18688
spec 18649 18689 3377
= 25 657
imp 18691 89
all 18692
imp 18693 89
imp 121 16879
spec 175 5 3377
spec 18695 237 18696
= 128 657
imp 18698 89
all 18699
imp 18700 89
imp 3690 121
imp 10215 18702
spec 11278 112 11279
spec 18703 237 18704
mp 8014 18705 3377
= 6237 657
imp 18707 89
all 18708
imp 18709 89
= 1619 6264
imp 18711 89
all 18712
imp 18713 89
imp 6273 3690
imp 18714 18715
imp 108 11112
imp 2255 18717
all 18718
spec 125 112 3377
spec 18719 6222 18720
spec 18716 237 18721
= 112 6222
spec 12953 6222 12954
= 1 6232
spec 56 112 3377
refl 6222
law 18727
subst 18725 6222 112 18726 18728
mp 18723 18724 18729
mp 6236 18722 18730
= 6265 421
imp 18732 89
all 18733
imp 18734 89
imp 3690 18735
imp 12315 18736
= 304 531
imp 18738 89
all 18739
imp 18740 89
= 6302 532
imp 18742 89
all 18743
imp 18744 89
imp 108 18745
imp 18741 18746
all 18747
spec 6317 168 6318
spec 18748 112 18749
spec 18737 112 18750
spec 483 17 3377
mp 12311 18751 18752
mp 9940 18753 10188
mp 18710 18731 18754
mp 18701 18706 18755
mp 18694 18697 18756
mp 662 3377 18757
* 1 18687
+ 18759 127
* 18760 238
+ 18761 5
= 18689 18762
spec 18659 18760 3377
s 1032
* 18765 18655
+ 252 18766
* 1 18655
+ 18768 252
* 18769 658
+ 18770 17
= 18767 18771
* 18020 1
s 18773
* 18019 395
+ 18775 5
* 18774 18776
+ 395 18777
* 1 18776
+ 18779 395
* 18780 18020
+ 18781 5
= 18778 18782
all 18783
* 18051 1
s 18785
* 18050 17
+ 18787 5
* 18786 18788
+ 17 18789
* 1 18788
+ 18791 17
* 18792 18051
+ 18793 5
= 18790 18794
all 18795
all 18796
spec 1030 237 3377
spec 18797 127 18798
spec 18784 5 18799
spec 18772 1 18800
mp 18763 18764 18801
intro 18802
mp 18661 18758 18803
intro 18804
mp 18664 3377 18805
* 1071 1
= 18807 18669
imp 18808 89
all 18809
imp 18810 89
* 17213 1
= 18812 5
imp 18813 89
all 18814
imp 18815 89
= 4752 17250
imp 18817 89
all 18818
imp 18819 89
imp 18820 89
imp 17249 18821
imp 18822 89
imp 18816 18823
imp 17257 18824
+ 18775 112
* 18598 18826
= 169 17259
imp 18828 89
all 18829
imp 18830 89
+ 17264 17
= 511 18832
imp 18833 89
all 18834
imp 18835 89
imp 18836 89
imp 18831 18837
imp 18838 89
* 17259 1
= 18840 5
imp 18841 89
all 18842
imp 18843 89
= 3438 18832
imp 18845 89
all 18846
imp 18847 89
imp 18848 89
imp 18831 18849
imp 18850 89
imp 18844 18851
imp 18839 18852
all 18853
= 169 17796
imp 18855 89
all 18856
imp 18857 89
+ 17801 17
= 1626 18859
imp 18860 89
all 18861
imp 18862 89
imp 18863 89
imp 18858 18864
imp 18865 89
* 17796 1
= 18867 5
imp 18868 89
all 18869
imp 18870 89
= 3457 18859
imp 18872 89
all 18873
imp 18874 89
imp 18875 89
imp 18858 18876
imp 18877 89
imp 18871 18878
imp 18866 18879
all 18880
all 18881
= 2311 664
imp 18883 89
all 18884
imp 18885 89
imp 18886 89
imp 662 18887
imp 18888 89
= 5208 664
imp 18890 89
all 18891
imp 18892 89
imp 18893 89
imp 662 18894
imp 18895 89
imp 1036 18896
imp 18889 18897
all 18898
all 18899
all 18900
spec 1050 395 3377
spec 18901 252 18902
spec 18882 5 18903
spec 18854 1 18904
spec 18825 18827 18905
mp 1084 18906 3377
= 18807 18666
imp 18908 89
all 18909
imp 18910 89
* 748 309
s 18912
* 18913 127
s 18914
= 18812 18915
imp 18916 89
all 18917
imp 18918 89
* 18915 5
= 18812 18920
imp 18921 89
all 18922
imp 18923 89
imp 18919 18924
= 18840 17
imp 18926 89
all 18927
imp 18928 89
= 18840 69
imp 18930 89
all 18931
imp 18932 89
imp 18929 18933
all 18934
spec 893 18595 3377
spec 18935 18598 18936
spec 18925 18826 18937
* 6 309
s 18939
* 18940 1
= 18941 18915
imp 18942 89
all 18943
imp 18944 89
imp 2128 18945
spec 18946 5 3377
mp 1069 18947 3377
mp 18911 18938 18948
mp 18811 18907 18949
intro 18950
intro 18951
gen 18952
gen 18953
mp 18681 18806 18954
intro 18955
mp 18684 18690 18956
intro 18957
mp 18651 3377 18958
intro 18959
gen 18960
mp 18606 18629 18961
intro 18962
dne 18963
intro 18964
intro 18965
intro 18966
gen 18967
gen 18968
gen 18969
gen 18970
mp 1108 18594 18971
intro 18972
mp 662 3377 3377
intro 18974
intro 18975
mp 670 3377 18976
intro 18977
dne 18978
mp 662 3377 18979
mp 668 3377 3377
intro 18981
intro 18982
mp 670 3377 18983
intro 18984
dne 18985
= 2757 18634
imp 18987 89
all 18988
imp 18989 89
= 18773 17
imp 18991 89
all 18992
+ 18056 127
= 2847 18994
imp 18995 89
all 18996
imp 18997 89
* 8 18020
+ 18999 112
= 2757 19000
spec 18996 8 3377
* 18 18051
+ 19003 127
= 3673 19004
* 5 18020
+ 19006 112
= 1 309
refl 395
law 19009
subst 19008 395 19007 3377 19010
* 17 18051
+ 19012 127
+ 19013 1
= 19014 19004
* 18051 5
= 1 19016
refl 18773
law 19018
subst 19017 18773 17 3377 19019
subst 1876 17 18773 19020 7007
+ 19013 19016
= 19022 1
* 127 252
* 1 19024
* 5 19024
+ 253 112
+ 19026 19027
+ 5 19028
+ 12533 19029
+ 19025 19030
+ 1 19031
= 1 19004
= 19004 1
+ 19026 253
+ 5 19035
+ 12533 19036
+ 19025 19037
+ 1 19038
+ 19039 112
* 252 395
* 5 19041
* 17 19041
+ 19043 15221
+ 17 19044
+ 691 19045
+ 19042 19046
+ 5 19047
+ 19048 127
= 19049 1
+ 19038 112
+ 1 19051
+ 19047 127
+ 5 19053
= 19054 8
= 19053 1
+ 19037 112
+ 19025 19057
+ 19046 127
+ 19042 19059
+ 19042 1
= 19060 19061
= 19059 1
+ 19036 112
+ 12533 19064
+ 19045 127
+ 691 19066
= 19067 13623
= 19066 1
+ 19035 112
+ 5 19070
+ 19044 127
+ 17 19072
= 19073 25
+ 19044 1
+ 15221 1
+ 19043 19076
= 19075 19077
* 395 309
* 112 19079
+ 19080 5
+ 19081 1
+ 19080 8
= 19082 19083
all 19084
spec 23 19026 3377
spec 19085 253 19086
spec 19078 112 19087
refl 19071
law 19089
subst 19074 19070 19028 19088 19090
+ 19045 1
+ 17 19075
= 19092 19093
spec 4808 19035 4809
spec 19094 112 19095
subst 19069 19071 19029 19091 19096
refl 19065
law 19098
subst 19068 19064 19029 19097 19099
+ 19046 1
+ 691 19092
= 19101 19102
+ 13628 5
+ 19104 1
+ 13628 8
= 19105 19106
all 19107
spec 23 12533 3377
spec 19108 19036 19109
spec 19103 112 19110
subst 19063 19065 19030 19100 19111
refl 19058
law 19113
subst 19062 19057 19030 19112 19114
+ 19047 1
+ 19042 19101
= 19116 19117
* 17 19079
+ 19119 5
+ 19120 1
+ 19119 8
= 19121 19122
all 19123
spec 23 19025 3377
spec 19124 19037 19125
spec 19118 112 19126
subst 19056 19058 19031 19115 19127
refl 19052
law 19129
subst 19055 19051 19031 19128 19130
+ 19048 1
+ 5 19116
= 19132 19133
spec 23 1 3377
spec 22 19038 19135
spec 19134 112 19136
subst 19050 19052 19032 19131 19137
= 19004 2801
= 19003 1
+ 19024 252
+ 51 19141
* 13 19142
+ 19041 395
+ 51 19144
* 12900 19145
= 19146 1
+ 19025 12533
+ 1 19148
+ 19149 19036
+ 19042 691
+ 5 19151
+ 19152 19045
= 19153 1
+ 19148 19036
+ 1 19155
+ 19151 19045
+ 5 19157
= 19158 8
+ 19151 1
+ 19042 13623
= 19160 19161
spec 19124 12533 19125
spec 19162 19036 19163
refl 19156
law 19165
subst 19159 19155 19038 19164 19166
+ 19152 1
+ 5 19160
= 19168 19169
spec 22 19148 19135
spec 19170 19036 19171
subst 19154 19156 19039 19167 19172
* 1 19142
* 5 19142
+ 19174 19175
* 5 19145
* 17 19145
+ 19177 19178
= 19179 1
+ 19149 19175
+ 19152 19178
= 19182 19168
= 19178 1
* 5 19141
+ 4993 19185
* 17 19144
+ 4995 19187
= 19188 1
+ 5 19185
+ 17 19187
= 19191 25
+ 19041 1
* 17 19193
+ 19043 70
= 19194 19195
spec 5017 19024 5018
spec 19196 252 19197
refl 19190
law 19199
subst 19192 19185 19035 19198 19200
+ 1 19187
= 19188 19202
refl 19186
law 19204
subst 19203 4993 5 5001 19205
subst 19189 19190 19036 19201 19206
spec 5013 19141 5019
subst 19184 19186 19036 19207 19208
refl 19181
law 19210
subst 19183 19175 19036 19209 19211
+ 1 19178
= 19179 19213
= 19177 1
* 1 19141
+ 52 19216
* 5 19144
+ 4993 19218
= 19219 1
+ 1 19216
+ 5 19218
= 19222 8
* 5 19193
+ 19042 59
= 19224 19225
spec 74 1 3377
spec 73 19024 19227
spec 19226 252 19228
refl 19221
law 19230
subst 19223 19216 19148 19229 19231
+ 1 19218
= 19219 19233
spec 53 1 3377
refl 19217
law 19236
subst 19234 52 1 19235 19237
subst 19220 19221 19149 19232 19238
* 5 304
+ 4993 59
= 19240 19241
spec 73 51 19227
spec 19242 19141 19243
subst 19215 19217 19149 19239 19244
refl 19176
law 19246
subst 19214 19174 19149 19245 19247
subst 19180 19181 19150 19212 19248
* 12900 1
+ 59 70
= 19250 19251
spec 80 1 3377
spec 79 5 19253
spec 19252 19142 19254
subst 19147 19176 19150 19249 19255
subst 19147 19150 19039 19173 19256
* 13 18020
* 12900 18051
= 19259 19250
= 18051 1
+ 19141 51
+ 19144 51
= 19263 1
+ 51 252
+ 19024 19265
+ 19041 304
+ 51 19193
= 19267 19268
+ 19079 8
+ 19079 1
+ 5 19271
= 19270 19272
all 19273
spec 34 19024 3377
spec 19274 51 19275
spec 19269 252 19276
+ 19024 14859
+ 395 51
+ 19041 19279
= 19280 19193
= 2251 3061
spec 15 252 3377
spec 19282 51 19283
refl 19278
law 19285
subst 19281 14859 19265 19284 19286
+ 19144 1
+ 19041 2251
= 19288 19289
+ 19079 5
+ 19291 1
= 19292 19270
all 19293
spec 23 19024 3377
spec 19294 252 19295
spec 19290 51 19296
subst 19264 19278 19266 19287 19297
subst 19264 19266 19142 19277 19298
s 19141
= 1 19263
+ 19141 0
s 19302
+ 19144 0
s 19304
= 19305 193
add0 19141
law 19307
refl 19303
law 19309
subst 19306 19302 19141 19308 19310
addS 19141 0
law 19312
subst 19264 19303 19300 19311 19313
refl 19262
law 19315
subst 19301 19262 19300 19314 19316
= 18051 193
= 18050 1
* 14845 252
* 19265 395
= 19321 1
+ 252 19024
spec 19282 19024 19283
+ 6264 19024
* 51 395
+ 19326 19041
+ 1 19041
= 19327 19328
spec 56 252 3377
refl 19325
law 19331
subst 19329 6264 252 19330 19332
* 19265 1
+ 55 4019
= 19334 19335
spec 4861 127 4862
spec 19336 252 19337
subst 19322 19325 19323 19333 19338
subst 19322 19323 19141 19324 19339
= 18050 14601
= 531 1
= 1 14859
= 14859 1
+ 127 0
s 19345
= 14464 193
add0 127
law 19348
refl 19346
law 19350
subst 19347 19345 127 19349 19351
addS 127 0
law 19353
subst 19344 19346 420 19352 19354
refl 14857
law 19356
subst 19343 14857 420 19355 19357
subst 19342 14857 14845 14862 19358
refl 18019
law 19360
subst 19341 420 14845 19359 19361
subst 19319 19320 19141 19340 19362
refl 18020
law 19364
subst 19318 18019 19141 19363 19365
subst 19261 19300 19262 19317 19366
subst 19261 19262 19142 19299 19367
refl 19258
law 19369
subst 19260 18020 19142 19368 19370
= 19003 18056
spec 8033 1 8034
refl 18999
law 19374
subst 19372 8 13 19373 19375
subst 19140 19258 19143 19371 19376
subst 19140 19143 19039 19257 19377
refl 19000
law 19379
subst 19139 18999 19039 19378 19380
subst 19034 19040 19032 19138 19381
subst 19033 19000 19032 19382 19380
+ 19029 19149
+ 15221 127
+ 19043 19385
+ 17 19386
+ 19387 19152
= 19388 1
+ 12533 19028
+ 19025 19390
+ 1 19391
+ 5 19392
+ 691 19386
+ 19042 19394
+ 5 19395
+ 17 19396
= 19397 1
+ 5 19391
+ 1 19399
+ 17 19395
+ 5 19401
= 19402 8
= 19401 1
+ 5 19390
+ 19025 19405
+ 17 19394
+ 19042 19407
= 19408 19061
+ 17 13623
+ 691 25
= 19410 19411
+ 5 113
= 4806 19413
all 19414
spec 34 5 3377
spec 19415 12533 19416
spec 19412 19028 19417
refl 19406
law 19419
subst 19409 19405 19030 19418 19420
+ 17 19061
+ 19042 25
= 19422 19423
spec 19415 19025 19416
spec 19424 19390 19425
subst 19404 19406 19031 19421 19426
refl 19400
law 19428
subst 19403 19399 19031 19427 19429
spec 19415 1 19416
spec 32 19391 19431
subst 19398 19400 19032 19430 19432
+ 19028 19149
+ 5 19434
+ 19386 19152
+ 17 19436
= 19437 25
= 19436 1
+ 12533 19027
+ 19025 19440
+ 1 19441
+ 19026 19442
+ 691 19385
+ 19042 19444
+ 5 19445
+ 19043 19446
= 19447 1
+ 19026 19441
+ 1 19449
+ 19043 19445
+ 5 19451
= 19452 8
= 19451 1
+ 19026 19440
+ 19025 19455
+ 19043 19444
+ 19042 19457
= 19458 19061
+ 19043 13623
+ 19043 1
+ 691 19461
= 19460 19462
+ 19080 1
+ 5 19464
= 19083 19465
all 19466
spec 34 19026 3377
spec 19467 12533 19468
spec 19463 19027 19469
refl 19456
law 19471
subst 19459 19455 19390 19470 19472
+ 19043 19061
+ 19042 19461
= 19474 19475
spec 19467 19025 19468
spec 19476 19440 19477
subst 19454 19456 19391 19473 19478
refl 19450
law 19480
subst 19453 19449 19391 19479 19481
+ 19043 8
+ 5 19461
= 19483 19484
spec 19467 1 19468
spec 19485 19441 19486
subst 19448 19450 19392 19482 19487
+ 19027 19149
+ 19026 19489
+ 19385 19152
+ 19043 19491
= 19492 19461
= 19491 1
+ 12533 112
+ 19025 19495
+ 1 19496
+ 253 19497
+ 691 127
+ 19042 19499
+ 5 19500
+ 15221 19501
= 19502 1
+ 253 19496
+ 1 19504
+ 15221 19500
+ 5 19506
= 19507 8
= 19506 1
+ 253 19495
+ 19025 19510
+ 15221 19499
+ 19042 19512
= 19513 19061
+ 15221 13623
+ 691 19076
= 19515 19516
+ 6891 8
+ 6891 1
+ 5 19519
= 19518 19520
all 19521
spec 34 253 3377
spec 19522 12533 19523
spec 19517 112 19524
refl 19511
law 19526
subst 19514 19510 19440 19525 19527
+ 15221 19061
+ 19042 19076
= 19529 19530
spec 19522 19025 19523
spec 19531 19495 19532
subst 19509 19511 19441 19528 19533
refl 19505
law 19535
subst 19508 19504 19441 19534 19536
+ 15221 8
+ 5 19076
= 19538 19539
spec 19522 1 19523
spec 19540 19496 19541
subst 19503 19505 19442 19537 19542
+ 112 19149
+ 253 19544
+ 127 19152
+ 15221 19546
= 19547 19076
= 19546 1
+ 112 19148
+ 1 19550
+ 127 19151
+ 5 19552
= 19553 8
= 19552 1
+ 112 12533
+ 19025 19556
+ 127 691
+ 19042 19558
= 19559 19061
= 128 2801
spec 15 112 3377
spec 19561 12533 19562
refl 19557
law 19564
subst 19560 19556 19495 19563 19565
+ 127 19061
+ 19042 128
= 19567 19568
spec 4128 19025 4129
spec 19569 12533 19570
subst 19555 19557 19496 19566 19571
refl 19551
law 19573
subst 19554 19550 19496 19572 19574
spec 4128 1 4129
spec 14852 19148 19576
subst 19549 19551 19497 19575 19577
refl 19545
law 19579
subst 19548 19544 19497 19578 19580
+ 19385 1
+ 15221 128
= 19582 19583
+ 6891 5
+ 19585 1
= 19586 19518
all 19587
spec 23 253 3377
spec 19588 112 19589
spec 19584 19149 19590
subst 19494 19545 19498 19581 19591
subst 19494 19498 19442 19543 19592
refl 19490
law 19594
subst 19493 19489 19442 19593 19595
+ 19386 1
+ 19043 19582
= 19597 19598
spec 19085 19027 19086
spec 19599 19149 19600
subst 19439 19490 19443 19596 19601
subst 19439 19443 19392 19488 19602
refl 19435
law 19604
subst 19438 19434 19392 19603 19605
+ 19387 1
+ 17 19597
= 19607 19608
spec 4808 19028 4809
spec 19609 19149 19610
subst 19389 19435 19393 19606 19611
subst 19389 19393 19032 19433 19612
+ 19029 18773
+ 19387 19016
= 19615 19607
= 19016 1
* 19142 1
* 19145 5
= 19619 1
* 19141 1
+ 55 19621
* 19144 5
+ 218 19623
= 19624 1
+ 1 19621
+ 5 19623
= 19627 8
= 19623 1
* 19024 1
+ 19630 4019
* 19041 5
+ 19632 9393
= 19633 1
+ 19025 4019
+ 19042 9393
= 19636 19061
= 4020 14601
spec 66 252 3377
spec 19638 1 19639
refl 19635
law 19641
subst 19637 4019 12533 19640 19642
+ 1 9393
= 19633 19644
= 19632 1
* 127 12533
* 252 691
= 19648 1
* 14734 252
* 253 1
* 5 4019
= 19651 19652
spec 85 127 14730
spec 19653 252 19654
* 5698 252
* 11515 395
= 19657 14601
= 4019 12533
spec 66 127 3377
spec 19659 1 19660
refl 19656
law 19662
subst 19658 5698 14734 19661 19663
= 1 19657
* 9393 1
* 395 59
= 19666 19667
all 19668
spec 86 127 3377
spec 19669 1 19670
spec 14747 252 19671
subst 19665 19656 19647 19672 19663
subst 19649 19656 19650 19664 19673
subst 19649 19650 19025 19655 19674
* 127 4019
* 252 9393
= 19677 4019
refl 19676
law 19679
subst 19678 4019 12533 19640 19680
* 19041 1
* 252 4020
= 19682 19683
spec 19669 252 19670
spec 19684 1 19685
subst 19646 19676 19647 19681 19686
subst 19646 19647 19025 19675 19687
refl 19631
law 19689
subst 19645 19630 19025 19688 19690
subst 19634 19635 19148 19643 19691
* 19144 1
+ 19682 4020
= 19693 19694
* 19291 1
* 19079 1
+ 19697 59
= 19696 19698
all 19699
spec 80 19024 3377
spec 19700 252 19701
spec 19695 1 19702
subst 19629 19631 19148 19692 19703
refl 19626
law 19705
subst 19628 19621 19148 19704 19706
+ 1 19623
= 19624 19708
refl 19622
law 19710
subst 19709 55 1 13152 19711
subst 19625 19626 19149 19707 19712
* 19145 1
+ 55 19693
= 19714 19715
spec 4861 19141 4862
spec 19716 1 19717
subst 19620 19622 19149 19713 19718
= 19016 64
subst 19720 18020 19142 19368 19019
subst 19617 19618 19149 19719 19721
refl 19614
law 19723
subst 19616 18773 19149 19722 19724
+ 1 19016
= 19022 19726
= 19013 1
= 19013 2801
= 19012 1
= 19012 70
refl 19006
law 19732
subst 19731 18020 19142 19368 19733
subst 19730 19175 19036 19209 19734
refl 19007
law 19736
subst 19729 19006 19036 19735 19737
subst 19728 19064 19029 19097 19738
+ 19007 18773
refl 19740
law 19741
subst 19727 19007 19029 19739 19742
subst 19023 19614 19384 19725 19743
subst 19023 19384 19032 19613 19744
subst 19023 19032 19000 19383 19745
subst 19015 18773 17 19021 19746
subst 19005 19007 395 19011 19747
mp 19001 19002 19748
intro 19749
mp 18998 3377 19750
intro 19751
gen 19752
mp 18993 3377 19753
intro 19754
dne 19755
mp 18990 3377 19756
intro 19757
gen 19758
mp 667 18986 19759
intro 19760
dne 19761
mp 1041 18980 19762
intro 19763
intro 19764
intro 19765
gen 19766
gen 19767
gen 19768
gen 19769
gen 19770
mp 1051 18973 19771
intro 19772
* 422 1918
+ 112 19774
= 19775 1
* 1 355
* 1 11737
* 112 112
* 17 19779
* 1 19780
+ 17 11737
+ 5 19782
+ 19781 19783
+ 19778 19784
+ 19777 19785
+ 64 19786
* 5 1918
+ 19788 112
* 19789 420
+ 19790 17
= 1 19791
= 19791 1
+ 19781 19782
+ 19778 19794
+ 19777 19795
+ 64 19796
+ 19797 5
* 5 16398
* 5 13153
* 127 127
* 112 19801
* 5 19802
+ 112 13153
+ 19803 19804
+ 19800 19805
+ 19799 19806
+ 1307 19807
+ 19808 17
= 19809 1
+ 19796 5
+ 64 19811
+ 19807 17
+ 1307 19813
= 19814 11736
= 19813 1
+ 19795 5
+ 19777 19817
+ 19806 17
+ 19799 19819
+ 19799 1
= 19820 19821
= 19819 1
+ 19794 5
+ 19778 19824
+ 19805 17
+ 19800 19826
+ 19800 1
= 19827 19828
= 19826 1
+ 19782 5
+ 19781 19831
+ 19804 17
+ 19803 19833
+ 19803 1
= 19834 19835
= 19833 1
+ 5 11737
+ 17 19838
+ 112 25
+ 17 113
= 19840 19841
spec 14853 5 14854
spec 19842 11737 19843
+ 11737 5
+ 17 19845
+ 13153 17
+ 112 19847
= 19848 113
+ 13153 1
+ 1 13153
= 19850 19851
spec 15 11737 3377
spec 19852 5 19853
refl 19846
law 19855
subst 19849 19845 19838 19854 19856
+ 19804 1
+ 112 19850
= 19858 19859
spec 14870 11737 14871
spec 19860 5 19861
subst 19837 19846 19839 19857 19862
subst 19837 19839 19783 19844 19863
refl 19832
law 19865
subst 19836 19831 19783 19864 19866
+ 19805 1
+ 19803 19858
= 19868 19869
* 252 252
* 127 19871
* 17 19872
+ 19873 5
+ 19874 1
+ 19873 8
= 19875 19876
all 19877
spec 23 19781 3377
spec 19878 19782 19879
spec 19870 5 19880
subst 19830 19832 19784 19867 19881
refl 19825
law 19883
subst 19829 19824 19784 19882 19884
+ 19806 1
+ 19800 19868
= 19886 19887
* 17 19024
+ 19889 5
+ 19890 1
+ 19889 8
= 19891 19892
all 19893
spec 23 19778 3377
spec 19894 19794 19895
spec 19888 5 19896
subst 19823 19825 19785 19885 19897
refl 19818
law 19899
subst 19822 19817 19785 19898 19900
+ 19807 1
+ 19799 19886
= 19902 19903
* 17 1219
+ 19905 5
+ 19906 1
+ 19905 8
= 19907 19908
all 19909
spec 23 19777 3377
spec 19910 19795 19911
spec 19904 5 19912
subst 19816 19818 19786 19901 19913
refl 19812
law 19915
subst 19815 19811 19786 19914 19916
+ 19808 1
+ 1307 19902
= 19918 19919
+ 19845 1
+ 11737 8
= 19921 19922
all 19923
spec 23 64 3377
spec 19924 19796 19925
spec 19920 5 19926
subst 19810 19812 19787 19917 19927
= 19791 42
= 19790 1
+ 19778 17
+ 64 19931
* 19932 14796
+ 19800 112
+ 1307 19934
* 19935 14845
= 19936 1
+ 64 19777
+ 19938 19795
+ 1307 19799
+ 19940 1
+ 1307 19821
= 19941 19942
spec 19924 19777 19925
spec 19943 19795 19944
* 64 14796
* 19931 14796
+ 19946 19947
* 1307 14845
* 19934 14845
+ 19949 19950
= 19951 1
+ 19938 19947
+ 19940 19950
= 19954 19941
= 19950 1
+ 19778 19781
+ 19957 19782
+ 19800 19803
+ 19959 1
+ 19800 19835
= 19960 19961
spec 19894 19781 19895
spec 19962 19782 19963
* 19778 14796
* 17 14796
+ 19965 19966
* 19800 14845
* 112 14845
+ 19968 19969
= 19970 1
+ 19957 19966
+ 19959 19969
= 19973 19960
= 19969 1
+ 4995 11737
+ 5679 13153
= 19977 19851
refl 19976
law 19979
subst 19978 4995 17 5684 19980
spec 5696 112 5703
subst 19975 19976 19782 19981 19982
refl 19972
law 19984
subst 19974 19966 19782 19983 19985
+ 1 19969
= 19970 19987
= 19968 1
* 19778 51
* 19778 112
+ 19990 19991
* 19800 51
* 19800 127
+ 19993 19994
= 19995 1
+ 19778 19991
+ 19800 19994
= 19998 19828
= 19994 1
* 11737 112
* 1 20001
* 13153 127
* 5 20003
= 20004 59
* 13153 1
* 112 5698
= 20006 20007
all 14744
spec 86 17 3377
spec 20009 112 20010
spec 20008 112 20011
refl 20002
law 20013
subst 20005 20001 19780 20012 20014
* 19800 1
* 5 20006
= 20016 20017
spec 85 11737 14730
spec 20018 112 20019
subst 20000 20002 19781 20015 20020
refl 19997
law 20022
subst 19999 19991 19781 20021 20023
+ 1 19994
= 19995 20025
spec 53 19778 3377
refl 19992
law 20028
subst 20026 19990 19778 20027 20029
subst 19996 19997 19957 20024 20030
* 19800 304
+ 19993 20016
= 20032 20033
* 19889 8
* 19889 5
* 19889 1
+ 20036 20037
= 20035 20038
all 20039
spec 74 19778 3377
spec 20040 51 20041
spec 20034 112 20042
subst 19989 19992 19957 20031 20043
refl 19967
law 20045
subst 19988 19965 19957 20044 20046
subst 19971 19972 19958 19986 20047
* 19934 1
+ 20016 882
= 20049 20050
* 19890 1
+ 20037 59
= 20052 20053
all 20054
spec 80 19778 3377
spec 20055 17 20056
spec 20051 14796 20057
subst 19956 19967 19958 20048 20058
subst 19956 19958 19795 19964 20059
refl 19953
law 20061
subst 19955 19947 19795 20060 20062
+ 1 19950
= 19951 20064
= 19949 1
* 64 51
* 64 112
+ 20067 20068
* 1307 51
* 1307 127
+ 20070 20071
= 20072 1
+ 64 20068
+ 1307 20071
= 20075 11736
* 1307 1
* 5 70
= 20077 20078
spec 85 5 14730
spec 20079 112 20080
refl 20074
law 20082
subst 20076 20068 19777 20081 20083
+ 1 20071
= 20072 20085
spec 53 64 3377
refl 20069
law 20088
subst 20086 20067 64 20087 20089
subst 20073 20074 19938 20084 20090
* 1307 304
+ 20070 20077
= 20092 20093
* 11737 8
* 11737 5
* 11737 1
+ 20096 20097
= 20095 20098
all 20099
spec 74 64 3377
spec 20100 51 20101
spec 20094 112 20102
subst 20066 20069 19938 20091 20103
refl 19948
law 20105
subst 20065 19946 19938 20104 20106
subst 19952 19953 19939 20063 20107
* 19935 1
+ 20077 20049
= 20109 20110
* 19845 1
+ 20097 59
= 20112 20113
all 20114
spec 80 64 3377
spec 20115 19931 20116
spec 20111 14796 20117
subst 19937 19948 19939 20108 20118
subst 19937 19939 19797 19945 20119
* 19932 329
* 19935 420
= 20122 20109
spec 19561 51 19562
= 1 14857
= 14857 1
= 19346 193
add0 112
law 20128
refl 14825
law 20130
subst 20127 14569 112 20129 20131
addS 112 0
law 20133
subst 20126 14825 329 20132 20134
refl 14822
law 20136
subst 20125 14822 329 20135 20137
subst 11720 14822 14796 20124 20138
refl 20121
law 20140
subst 20123 329 14796 20139 20141
* 1 420
= 19790 20143
= 19789 1
+ 64 19778
+ 20146 17
+ 1307 19800
+ 20148 1
+ 1307 19828
= 20149 20150
spec 19924 19778 19925
spec 20151 17 20152
= 19789 3673
= 19788 1
* 1 19838
* 5 25
+ 1307 59
= 20157 20158
spec 73 5 19227
spec 20159 11737 20160
= 19788 59
= 1918 1
= 1918 42
spec 14735 17 14736
refl 1020
law 20166
subst 20164 934 11737 20165 20167
subst 20163 19845 19838 19854 20168
refl 1023
law 20170
subst 20162 1020 19838 20169 20171
subst 20155 20156 20146 20161 20172
refl 1024
law 20174
subst 20154 1023 20146 20173 20175
subst 20145 20147 19932 20153 20176
refl 1025
law 20178
subst 20144 1024 19932 20177 20179
subst 19930 20121 19933 20142 20180
subst 19930 19933 19797 20120 20181
refl 1026
law 20183
subst 19929 1025 19797 20182 20184
subst 19793 19798 19787 19928 20185
subst 19792 1026 19787 20186 20184
+ 19781 19838
+ 19778 20188
+ 19777 20189
+ 64 20190
+ 17 20191
+ 17 13153
+ 19803 20193
+ 19800 20194
+ 19799 20195
+ 1307 20196
+ 112 20197
= 20198 1
+ 17 20190
+ 64 20200
+ 112 20196
+ 1307 20202
= 20203 11736
= 20202 1
+ 17 20189
+ 19777 20206
+ 112 20195
+ 19799 20208
= 20209 19821
= 20208 1
+ 17 20188
+ 19778 20212
+ 112 20194
+ 19800 20214
= 20215 19828
= 20214 1
+ 19781 19839
+ 112 20193
+ 19803 20219
= 20220 19835
refl 20218
law 20222
subst 20221 19839 19783 19844 20223
+ 112 19835
+ 19803 113
= 20225 20226
spec 14853 19781 14854
spec 20227 19838 20228
subst 20217 20218 19784 20224 20229
refl 20213
law 20231
subst 20216 20212 19784 20230 20232
+ 112 19828
+ 19800 113
= 20234 20235
spec 14853 19778 14854
spec 20236 20188 20237
subst 20211 20213 19785 20233 20238
refl 20207
law 20240
subst 20210 20206 19785 20239 20241
+ 112 19821
+ 19799 113
= 20243 20244
spec 14853 19777 14854
spec 20245 20189 20246
subst 20205 20207 19786 20242 20247
refl 20201
law 20249
subst 20204 20200 19786 20248 20250
+ 112 11736
+ 1307 113
= 20252 20253
spec 14853 64 14854
spec 20254 20190 20255
subst 20199 20201 19787 20251 20256
= 19775 113
= 19774 1
+ 1 798
+ 51 20260
* 20261 19838
+ 5 452
+ 51 20263
* 20264 20193
= 20265 1
+ 19777 19957
+ 64 20267
+ 19838 20268
+ 19799 19959
+ 1307 20270
+ 20193 20271
= 20272 1
+ 19781 11737
+ 19778 20274
+ 19777 20275
+ 64 20276
+ 5 20277
+ 19803 13153
+ 19800 20279
+ 19799 20280
+ 1307 20281
+ 17 20282
= 20283 1
+ 5 20276
+ 64 20285
+ 17 20281
+ 1307 20287
= 20288 11736
= 20287 1
+ 5 20275
+ 19777 20291
+ 17 20280
+ 19799 20293
= 20294 19821
= 20293 1
+ 5 20274
+ 19778 20297
+ 17 20279
+ 19800 20299
= 20300 19828
+ 17 19835
+ 19803 25
= 20302 20303
spec 19415 19781 19416
spec 20304 11737 20305
refl 20298
law 20307
subst 20301 20297 20188 20306 20308
+ 17 19828
+ 19800 25
= 20310 20311
spec 19415 19778 19416
spec 20312 20274 20313
subst 20296 20298 20189 20309 20314
refl 20292
law 20316
subst 20295 20291 20189 20315 20317
+ 17 19821
+ 19799 25
= 20319 20320
spec 19415 19777 19416
spec 20321 20275 20322
subst 20290 20292 20190 20318 20323
refl 20286
law 20325
subst 20289 20285 20190 20324 20326
+ 17 11736
+ 1307 25
= 20328 20329
spec 19415 64 19416
spec 20330 20276 20331
subst 20284 20286 20191 20327 20332
+ 11737 20268
+ 5 20334
+ 13153 20271
+ 17 20336
= 20337 25
= 20336 1
+ 11737 20267
+ 64 20340
+ 13153 20270
+ 1307 20342
= 20343 11736
= 20342 1
+ 11737 19957
+ 19777 20346
+ 13153 19959
+ 19799 20348
= 20349 19821
= 20348 1
+ 11737 19781
+ 19778 20352
+ 13153 19803
+ 19800 20354
= 20355 19828
spec 19852 19781 19853
refl 20353
law 20358
subst 20356 20352 20274 20357 20359
+ 13153 19828
+ 19800 19850
= 20361 20362
+ 19024 8
+ 19024 1
+ 5 20365
= 20364 20366
all 20367
spec 34 11737 3377
spec 20368 19778 20369
spec 20363 19781 20370
subst 20351 20353 20275 20360 20371
refl 20347
law 20373
subst 20350 20346 20275 20372 20374
+ 13153 19821
+ 19799 19850
= 20376 20377
spec 20368 19777 20369
spec 20378 19957 20379
subst 20345 20347 20276 20375 20380
refl 20341
law 20382
subst 20344 20340 20276 20381 20383
+ 13153 11736
+ 1307 19850
= 20385 20386
spec 20368 64 20369
spec 20387 20267 20388
subst 20339 20341 20277 20384 20389
refl 20335
law 20391
subst 20338 20334 20277 20390 20392
+ 20193 1
+ 17 19850
= 20394 20395
spec 4808 11737 4809
spec 20396 20268 20397
subst 20273 20335 20278 20393 20398
subst 20273 20278 20191 20333 20399
* 51 19838
* 20260 19838
+ 20401 20402
* 51 20193
* 20263 20193
+ 20404 20405
= 20406 1
+ 19838 20402
+ 20193 20405
= 20409 20394
= 20405 1
+ 19777 19781
+ 20146 20412
+ 19799 19803
+ 20148 20414
= 20415 1
+ 19778 20412
+ 64 20417
+ 19800 20414
+ 1307 20419
= 20420 11736
+ 19800 19821
+ 19799 19828
= 20422 20423
+ 19889 1
+ 5 20425
= 19892 20426
all 20427
spec 34 19778 3377
spec 20428 19777 20429
spec 20424 19781 20430
refl 20418
law 20432
subst 20421 20417 20267 20431 20433
spec 20151 20412 20152
subst 20416 20418 20268 20434 20435
* 798 19838
+ 20156 20437
* 5 20193
* 452 20193
+ 20439 20440
= 20441 1
+ 20146 20437
+ 20148 20440
= 20444 20149
= 20440 1
* 798 5
* 798 11737
+ 20447 20448
* 452 17
* 452 13153
+ 20450 20451
= 20452 1
+ 19777 20448
+ 19799 20451
= 20455 19821
= 20451 1
* 112 11737
* 1 20458
* 127 13153
* 5 20460
= 20461 59
= 20460 1
* 934 112
* 1917 127
= 20465 14734
refl 20464
law 20467
subst 20466 934 11737 20165 20468
= 1 20465
* 1917 1
* 127 882
= 20471 20472
spec 14748 17 14749
spec 20473 112 20474
subst 20470 20464 20458 20475 20468
subst 20463 20464 20001 20469 20476
subst 20463 20001 19780 20012 20477
refl 20459
law 20479
subst 20462 20458 19780 20478 20480
spec 14729 11737 14731
subst 20457 20459 19781 20481 20482
refl 20454
law 20484
subst 20456 20448 19781 20483 20485
+ 1 20451
= 20452 20487
= 20450 1
* 1 148
* 5 146
= 20491 59
spec 14735 5 14736
refl 20490
law 20494
subst 20492 148 355 20493 20495
spec 14729 5 14731
subst 20489 20490 19777 20496 20497
refl 20449
law 20499
subst 20488 20447 19777 20498 20500
subst 20453 20454 20412 20486 20501
* 452 25
+ 20450 14727
= 20503 20504
* 16028 8
* 16028 5
* 16028 1
+ 20507 20508
= 20506 20509
all 20510
spec 74 798 3377
spec 20511 5 20512
spec 20505 11737 20513
subst 20446 20449 20412 20502 20514
refl 20443
law 20516
subst 20445 20437 20412 20515 20517
+ 1 20440
= 20441 20519
refl 20438
law 20521
subst 20520 20156 20146 20161 20522
subst 20442 20443 20413 20518 20523
* 20263 1
+ 59 14727
= 20525 20526
spec 79 798 19253
spec 20527 19838 20528
subst 20411 20438 20413 20524 20529
subst 20411 20413 20268 20436 20530
refl 20408
law 20532
subst 20410 20402 20268 20531 20533
+ 1 20405
= 20406 20535
= 20404 1
* 51 11737
+ 218 20538
* 51 13153
+ 4838 20540
= 20541 1
+ 5 20538
+ 17 20540
= 20544 25
spec 56 11737 3377
refl 20543
law 20547
subst 20545 20538 11737 20546 20548
+ 1 20540
= 20541 20550
refl 20539
law 20552
subst 20551 218 5 4844 20553
subst 20542 20543 19838 20549 20554
* 51 25
+ 4838 55
= 20556 20557
* 51 8
+ 218 55
= 20559 20560
all 20561
spec 74 51 3377
spec 20562 5 20563
spec 20558 11737 20564
subst 20537 20539 19838 20555 20565
refl 20403
law 20567
subst 20536 20401 19838 20566 20568
subst 20407 20408 20269 20534 20569
* 20264 1
+ 55 20525
= 20571 20572
spec 4861 20260 4862
spec 20573 19838 20574
subst 20266 20403 20269 20570 20575
subst 20266 20269 20191 20400 20576
* 20261 1020
* 20264 1918
= 20579 20571
refl 20578
law 20581
subst 20580 1020 19838 20169 20582
* 1 1918
= 19774 20584
= 422 1
+ 20260 51
+ 20263 51
= 20588 1
+ 51 798
+ 1 20590
+ 5 304
= 20592 7027
spec 34 1 3377
spec 33 51 20594
spec 20593 798 20595
+ 798 51
+ 1 20597
+ 452 51
+ 5 20599
= 20600 8
+ 1 452
= 16023 20602
spec 15 798 3377
spec 20603 51 20604
refl 20598
law 20606
subst 20601 20597 20590 20605 20607
+ 20263 1
+ 5 16023
= 20609 20610
spec 22 798 19135
spec 20611 51 20612
subst 20589 20598 20591 20608 20613
subst 20589 20591 20261 20596 20614
s 20260
= 1 20588
+ 20260 0
s 20618
+ 20263 0
s 20620
= 20621 193
add0 20260
law 20623
refl 20619
law 20625
subst 20622 20618 20260 20624 20626
addS 20260 0
law 20628
subst 20589 20619 20616 20627 20629
refl 20587
law 20631
subst 20617 20587 20616 20630 20632
= 422 193
= 421 1
* 14796 1
* 14845 5
= 20637 1
+ 55 882
+ 218 1927
= 20640 1
+ 1 882
+ 5 1927
= 20643 8
refl 20642
law 20645
subst 20644 882 798 14737 20646
+ 1 1927
= 20640 20648
refl 20639
law 20650
subst 20649 55 1 13152 20651
subst 20641 20642 20260 20647 20652
* 14845 1
+ 55 5698
= 20654 20655
spec 4861 112 4862
spec 20656 1 20657
subst 20638 20639 20260 20653 20658
= 421 64
refl 616
law 20661
subst 20660 329 14796 20139 20662
subst 20635 20636 20260 20659 20663
refl 1019
law 20665
subst 20634 616 20260 20664 20666
subst 20586 20616 20587 20633 20667
subst 20586 20587 20261 20615 20668
refl 1021
law 20670
subst 20585 1019 20261 20669 20671
subst 20259 20578 20262 20583 20672
subst 20259 20262 20191 20577 20673
refl 1022
law 20675
subst 20258 1021 20191 20674 20676
subst 19776 20192 19787 20257 20677
subst 19776 19787 1026 20187 20678
gen 20679
gen 20680
gen 20681
gen 20682
mp 1031 19773 20683
intro 20684
imp 1000 18602
all 20686
imp 20687 89
all 20688
imp 20689 89
imp 204 20690
all 20691
spec 20691 1 3377
spec 92 1 3377
mp 92 20693 20694
intro 20695
imp 628 18602
all 20697
imp 20698 89
all 20699
imp 20700 89
imp 292 20701
imp 20691 20702
all 20703
= 7 0
imp 20705 89
all 20706
imp 20707 89
imp 20708 1009
all 20709
imp 20710 89
all 20711
imp 20712 89
imp 97 20713
ind 20691
s 12362
* 20716 1
* 238 0
s 20718
= 20717 20719
imp 20720 89
all 20721
imp 20722 89
imp 20708 20723
all 20724
spec 20711 0 3377
spec 181 1 3377
imp 97 186
imp 236 20728
imp 108 11652
imp 1694 20730
all 20731
spec 125 193 3377
spec 20732 0 20733
spec 20729 1 20734
mp 20708 20735 3377
mp 97 20736 7976
mp 180 20727 20737
intro 20738
dne 20739
intro 20740
gen 20741
mp 20725 20726 20742
intro 20743
intro 20744
mp 20714 20715 20745
spec 18544 5 18545
mp 102 20747 18547
mp 292 20748 3377
mp 204 3377 20749
* 18051 17
s 20751
= 18612 20752
imp 20753 89
all 20754
imp 20755 89
imp 12697 20756
all 20757
imp 20758 89
all 20759
imp 20760 89
* 961 5
= 20762 18774
imp 20763 89
all 20764
imp 20765 89
imp 20766 89
all 20767
* 1071 5
= 20769 18786
imp 20770 89
all 20771
imp 20772 89
imp 20773 89
all 20774
imp 20775 89
imp 1949 20776
imp 9940 20777
imp 18049 20778
imp 1605 20779
imp 2382 18095
imp 308 20781
all 20782
* 1148 5
s 18812
= 20784 20785
imp 20786 89
all 20787
imp 20788 89
imp 20789 89
all 20790
imp 20791 89
imp 292 20792
imp 9571 20793
imp 20783 20794
imp 2284 20795
all 20796
= 59 400
imp 20798 89
all 20799
imp 20800 89
imp 562 20801
imp 308 20802
all 20803
* 1180 5
* 17358 1
s 20806
= 20805 20807
imp 20808 89
all 20809
imp 20810 89
imp 20811 89
all 20812
imp 20813 89
imp 292 20814
imp 956 20815
imp 20804 20816
imp 2210 20817
all 20818
all 20819
spec 977 112 3377
spec 20820 17 20821
spec 20797 17 20822
spec 20780 5 20823
mp 945 20824 3377
mp 952 20825 3377
mp 6283 20826 6503
mp 1201 20827 3377
* 18913 17
s 20829
= 18941 20830
imp 20831 89
all 20832
imp 20833 89
imp 12712 20834
all 20835
imp 20836 89
all 20837
imp 20838 89
= 7 748
imp 20840 89
all 20841
imp 20842 89
* 18295 1
* 18326 17
s 20845
= 20844 20846
imp 20847 89
all 20848
imp 20849 89
imp 20843 20850
all 20851
imp 20852 89
all 20853
imp 20854 89
* 127 20830
+ 20856 17
* 18913 20857
s 20858
= 18941 20859
imp 20860 89
all 20861
imp 20862 89
imp 12712 20863
all 20864
* 17 18774
+ 20866 1
spec 20853 20867 3377
* 1180 1
= 20869 5
imp 20870 89
all 20871
imp 20872 89
s 19016
* 18666 20874
* 112 20874
+ 20876 5
* 18051 20877
s 20878
= 1 20859
* 18913 1
s 20881
* 127 20882
+ 20883 1
* 18913 20884
s 20885
* 18915 20882
= 20886 20887
* 18326 1
s 20889
* 5 20890
+ 20891 1
* 18326 20892
s 20893
* 18326 5
s 20895
* 20896 20890
= 20894 20897
all 20898
spec 988 18051 3377
spec 20899 112 20900
spec 20888 5 20901
refl 20879
law 20903
subst 20880 20879 20875 20902 20904
imp 3978 89
* 18915 20830
= 18941 20907
imp 20908 89
all 20909
imp 20910 89
* 18326 252
s 20912
= 20869 20913
imp 20914 89
all 20915
imp 20916 89
* 20913 5
= 20869 20918
imp 20919 89
all 20920
imp 20921 89
imp 20917 20922
= 18867 17
imp 20924 89
all 20925
imp 20926 89
= 18867 69
imp 20928 89
all 20929
imp 20930 89
imp 20927 20931
all 20932
* 193 395
s 20934
spec 893 20935 3377
spec 20933 18666 20936
spec 20923 20874 20937
= 20844 20913
imp 20939 89
all 20940
imp 20941 89
imp 2128 20942
spec 20943 1 3377
spec 210 1 3377
spec 209 127 20945
spec 896 1 3377
spec 895 127 20947
mp 12712 20948 3377
mp 1383 20946 20949
mp 20906 20950 3377
mp 1926 20944 20951
mp 18945 20938 20952
mp 20911 3377 20953
intro 20954
* 18326 112
s 20956
* 20913 20957
= 20844 20958
imp 20959 89
all 20960
imp 20961 89
subst 3711 1 127 3377 3720
* 748 400
s 20964
* 20965 1
= 20966 5
imp 20967 89
all 20968
imp 20969 89
* 20874 18666
= 1 20907
* 18915 1
* 1 18915
= 20973 20974
spec 66 18666 3377
spec 20975 20874 20976
refl 20875
law 20978
subst 20972 20875 20971 20977 20979
* 17328 1
= 20981 20830
imp 20982 89
all 20983
imp 20984 89
= 20966 20957
imp 20986 89
all 20987
imp 20988 89
* 20957 5
= 20966 20990
imp 20991 89
all 20992
imp 20993 89
imp 20989 20994
* 2093 511
s 20996
* 20997 1
= 20998 17
imp 20999 89
all 21000
imp 21001 89
= 20998 69
imp 21003 89
all 21004
imp 21005 89
imp 21002 21006
all 21007
spec 893 17299 3377
spec 21008 20874 21009
spec 20995 18666 21010
* 17299 17
= 21012 20874
spec 20983 17 3377
mp 21013 21014 3377
intro 21015
mp 20985 21011 21016
subst 20970 20971 20875 20980 21017
subst 20962 127 1 20963 21018
mp 20911 3377 21019
intro 21020
mp 20906 20955 21021
intro 21022
dne 21023
subst 20873 20875 20879 20905 21024
intro 21025
gen 21026
mp 20865 20868 21027
intro 21028
mp 20855 3377 21029
intro 21030
gen 21031
mp 20765 3377 21032
intro 21033
dne 21034
mp 20839 3377 21035
intro 21036
gen 21037
mp 20768 20828 21038
intro 21039
dne 21040
mp 20761 3377 21041
intro 21042
gen 21043
mp 20689 20750 21044
intro 21045
dne 21046
intro 21047
intro 21048
gen 21049
mp 20704 20746 21050
mp 20692 20696 21051
intro 21052
intro 21053
gen 21054
gen 21055
mp 1018 20685 21056
intro 21057
s 148
* 17 21059
+ 21060 5
* 112 21061
s 21062
= 21063 1
* 17 17
* 5 21065
* 1 21066
+ 4866 1307
+ 21067 21068
+ 51 21069
s 934
* 21071 21059
= 1 21072
= 21072 1
+ 51 1307
+ 51 4866
* 21075 21076
+ 51 11737
+ 51 355
* 21078 21079
= 21080 1
+ 21067 1307
+ 21076 21082
* 5 19780
+ 21084 11737
+ 21079 21085
= 21086 1
+ 4866 21082
+ 51 21088
+ 355 21085
+ 51 21090
= 21091 304
+ 21084 1
+ 355 21093
+ 355 1
+ 21084 21095
= 21094 21096
+ 16398 8
+ 16398 1
+ 5 21099
= 21098 21100
all 21101
spec 34 4866 3377
spec 21102 21067 21103
spec 21097 1307 21104
refl 21089
law 21106
subst 21092 21088 21069 21105 21107
+ 21079 1
+ 51 21095
= 21109 21110
spec 7029 4866 7030
spec 21111 21082 21112
subst 21087 21089 21070 21108 21113
* 51 21076
* 1307 21076
+ 21115 21116
* 51 21079
* 11737 21079
+ 21118 21119
= 21120 1
+ 21076 21116
+ 21079 21119
= 21123 21109
= 21119 1
+ 1307 21067
spec 11740 21067 11741
* 1307 4866
+ 20070 21128
* 11737 51
* 11737 355
+ 21130 21131
= 21132 1
+ 1307 21128
+ 11737 21131
= 21135 11738
= 21131 1
* 1 21065
* 5 21138
* 5 19779
* 17 21140
= 21141 1
* 64 21065
spec 20079 21065 20080
* 59 21065
* 69 19779
* 1 19779
= 21146 21147
= 70 4866
spec 66 5 3377
spec 21149 1 21150
refl 21145
law 21152
subst 21148 59 64 21151 21153
= 1 21146
* 148 1
* 112 59
= 21156 21157
all 21158
spec 86 5 3377
spec 21159 1 21160
spec 84 21065 21161
subst 21155 21145 21139 21162 21153
subst 21142 21145 21143 21154 21163
subst 21142 21143 21067 21144 21164
* 17 4866
* 5 21166
* 112 355
* 17 21168
= 21169 70
= 21168 1
* 4866 17
* 355 1
* 5 882
= 21173 21174
spec 85 17 14730
spec 21175 17 21176
* 70 17
* 148 112
= 21179 798
spec 11729 1 11730
refl 21178
law 21182
subst 21180 70 4866 21181 21183
= 1 21179
spec 20009 1 20010
spec 21158 17 21186
subst 21185 21178 21166 21187 21183
subst 21171 21178 21172 21184 21188
subst 21171 21172 21138 21177 21189
refl 21167
law 21191
subst 21170 21166 21138 21190 21192
* 17 882
= 20097 21194
spec 21159 17 21160
spec 21195 4866 21196
subst 21137 21167 21139 21193 21197
subst 21137 21139 21067 21165 21198
refl 21134
law 21200
subst 21136 21128 21067 21199 21201
+ 1 21131
= 21132 21203
spec 53 1307 3377
refl 21129
law 21206
subst 21204 20070 1307 21205 21207
subst 21133 21134 21126 21202 21208
* 11737 304
+ 21130 20097
= 21210 21211
* 13153 8
* 13153 5
+ 21214 20006
= 21213 21215
all 21216
spec 74 1307 3377
spec 21217 51 21218
spec 21212 4866 21219
subst 21125 21129 21126 21209 21220
subst 21125 21126 21082 21127 21221
refl 21122
law 21223
subst 21124 21116 21082 21222 21224
+ 1 21119
= 21120 21226
= 21118 1
* 51 4866
+ 7616 21229
* 51 355
+ 7616 21231
= 21232 1
+ 51 21229
+ 51 21231
= 21235 304
spec 56 4866 3377
refl 21234
law 21238
subst 21236 21229 4866 21237 21239
+ 1 21231
= 21232 21241
refl 21230
law 21243
subst 21242 7616 51 7621 21244
subst 21233 21234 21076 21240 21245
* 51 304
+ 7616 55
= 21247 21248
spec 20562 51 20563
spec 21249 4866 21250
subst 21228 21230 21076 21246 21251
refl 21117
law 21253
subst 21227 21115 21076 21252 21254
subst 21121 21122 21083 21225 21255
* 21078 1
+ 55 20097
= 21257 21258
spec 4861 1307 4862
spec 21259 21076 21260
subst 21081 21117 21083 21256 21261
subst 21081 21083 21070 21114 21262
* 21075 979
* 21078 21059
= 21265 21257
= 21059 1
+ 4866 51
+ 1 355
= 21095 21269
spec 15 4866 3377
spec 21270 51 21271
s 4866
+ 355 51
= 1 21274
= 21274 1
+ 4866 0
s 21277
+ 355 0
s 21279
= 21280 193
add0 4866
law 21282
refl 21278
law 21284
subst 21281 21277 4866 21283 21285
addS 4866 0
law 21287
subst 21276 21278 21273 21286 21288
refl 21268
law 21290
subst 21275 21268 21273 21289 21291
= 21059 193
refl 979
law 21294
subst 21293 70 4866 21181 21295
subst 21267 21273 21268 21292 21296
subst 21267 21268 21076 21272 21297
refl 21264
law 21299
subst 21266 979 21076 21298 21300
* 1 21059
= 21072 21302
= 21071 1
+ 1307 51
spec 11740 51 11741
s 1307
+ 11737 51
= 1 21308
= 21308 1
+ 1307 0
s 21311
+ 11737 0
s 21313
= 21314 193
add0 1307
law 21316
refl 21312
law 21318
subst 21315 21311 1307 21317 21319
addS 1307 0
law 21321
subst 21310 21312 21307 21320 21322
refl 21305
law 21324
subst 21309 21305 21307 21323 21325
= 21071 193
refl 984
law 21328
subst 21327 69 1307 11731 21329
subst 21304 21307 21305 21326 21330
subst 21304 21305 21075 21306 21331
refl 985
law 21333
subst 21303 984 21075 21332 21334
subst 21074 21264 21077 21301 21335
subst 21074 21077 21070 21263 21336
subst 21073 985 21070 21337 21334
+ 21069 51
+ 355 11737
+ 21084 21340
+ 21341 51
= 21342 1
+ 51 21068
+ 21067 21344
+ 21084 304
+ 51 21093
= 21346 21347
* 17 19802
+ 21349 8
+ 21349 1
+ 5 21351
= 21350 21352
all 21353
spec 34 21067 3377
spec 21354 51 21355
spec 21348 21068 21356
+ 21068 51
+ 21067 21358
+ 21340 51
+ 21084 21360
= 21361 21093
= 21360 1
+ 4866 21075
+ 355 304
= 21365 21110
spec 21102 51 21103
spec 21366 1307 21367
+ 4866 21305
+ 355 21308
= 21370 21095
refl 21369
law 21372
subst 21371 21305 21075 21306 21373
+ 21340 1
+ 355 11738
= 21375 21376
+ 16398 5
+ 21378 1
= 21379 21098
all 21380
spec 23 4866 3377
spec 21381 1307 21382
spec 21377 51 21383
subst 21363 21369 21364 21374 21384
subst 21363 21364 21344 21368 21385
refl 21359
law 21387
subst 21362 21358 21344 21386 21388
+ 21341 1
+ 21084 21375
= 21390 21391
+ 21349 5
+ 21393 1
= 21394 21350
all 21395
spec 23 21067 3377
spec 21396 21068 21397
spec 21392 51 21398
subst 21343 21359 21345 21389 21399
subst 21343 21345 21070 21357 21400
s 21069
= 1 21342
+ 21069 0
s 21404
+ 21341 0
s 21406
= 21407 193
add0 21069
law 21409
refl 21405
law 21411
subst 21408 21404 21069 21410 21412
addS 21069 0
law 21414
subst 21343 21405 21402 21413 21415
refl 21339
law 21417
subst 21403 21339 21402 21416 21418
= 21063 193
= 21062 1
* 1 1307
+ 21422 5
+ 1 21423
* 17 21424
* 5 11737
+ 21426 17
+ 5 21427
* 112 21428
= 21429 1
* 17 21423
+ 70 21431
* 112 21427
+ 148 21433
= 21434 1
+ 4866 21431
+ 355 21433
= 21437 21095
= 21433 1
* 17 21422
+ 21440 69
* 112 21426
+ 21442 934
= 21443 1
+ 21067 69
+ 21084 934
= 21446 21093
refl 21445
law 21448
subst 21447 69 1307 11731 21449
= 21443 11852
= 21442 1
* 17 1307
* 1 21453
* 5 20458
= 21455 59
= 20458 1
* 1307 17
spec 21195 17 21196
* 69 17
= 20464 798
refl 21460
law 21462
subst 21461 69 1307 11731 21463
= 1 20464
* 934 1
* 112 70
= 21466 21467
spec 20009 5 20010
spec 21468 17 21469
subst 21465 21460 21453 21470 21463
subst 21457 21460 21458 21464 21471
subst 21457 21458 21066 21459 21472
refl 21454
law 21474
subst 21456 21453 21066 21473 21475
* 4866 1307
spec 21175 1307 21176
* 70 1307
* 148 11737
= 21480 19778
refl 21479
law 21482
subst 21481 70 4866 21181 21483
= 1 21480
spec 21158 1307 21186
subst 21485 21479 21440 21486 21483
subst 21452 21479 21477 21484 21487
subst 21452 21477 21454 21478 21488
subst 21452 21454 21067 21476 21489
refl 21441
law 21491
subst 21451 21440 21067 21490 21492
subst 21444 21445 21082 21450 21493
+ 21426 1
* 112 21495
+ 21442 882
= 21496 21497
spec 5701 21422 5702
spec 21498 5 21499
subst 21439 21441 21082 21494 21500
refl 21436
law 21502
subst 21438 21431 21082 21501 21503
+ 1 21433
= 21434 21505
refl 21432
law 21507
subst 21506 70 4866 21181 21508
subst 21435 21436 21088 21504 21509
spec 5701 1 5702
spec 5016 21423 21511
subst 21430 21432 21088 21510 21512
subst 21430 21088 21069 21105 21513
= 21062 882
= 21061 1
+ 21423 1
+ 21427 5
= 21518 1
+ 21422 13
+ 21426 8
+ 5 21495
= 21521 21522
* 17 13153
+ 21524 8
+ 21524 1
+ 5 21526
= 21525 21527
all 21528
spec 34 21422 3377
spec 21529 1 21530
spec 21523 5 21531
+ 21422 8
+ 21426 18
= 21534 21495
refl 21533
law 21536
subst 21535 8 13 19373 21537
+ 21427 1
+ 21426 25
= 21539 21540
+ 21524 5
+ 21542 1
= 21543 21525
all 21544
spec 23 21422 3377
spec 21545 5 21546
spec 21541 1 21547
subst 21519 21533 21520 21538 21548
subst 21519 21520 21424 21532 21549
= 21061 13
= 21060 1
* 5 21076
* 17 21079
= 21554 1
+ 5 21422
spec 8033 21422 8034
* 5 4866
+ 4993 21558
* 17 355
+ 4995 21560
= 21561 1
+ 5 21558
+ 17 21560
= 21564 25
= 21560 1
* 64 17
spec 20079 17 20080
* 59 17
* 69 112
= 21570 798
refl 21569
law 21572
subst 21571 59 64 21151 21573
= 1 21570
spec 84 17 21161
subst 21575 21569 21558 21576 21573
subst 21566 21569 21567 21574 21577
subst 21566 21567 21422 21568 21578
refl 21563
law 21580
subst 21565 21558 21422 21579 21581
+ 1 21560
= 21561 21583
refl 21559
law 21585
subst 21584 4993 5 5001 21586
subst 21562 21563 21556 21582 21587
spec 5013 4866 5019
subst 21555 21559 21556 21588 21589
subst 21555 21556 21423 21557 21590
= 21060 70
refl 980
law 21593
subst 21592 979 21076 21298 21594
subst 21552 21553 21423 21591 21595
refl 981
law 21597
subst 21551 980 21423 21596 21598
subst 21516 21517 21424 21550 21599
refl 982
law 21601
subst 21515 981 21424 21600 21602
subst 21421 21425 21069 21514 21603
refl 983
law 21605
subst 21420 982 21069 21604 21606
subst 21064 21402 21339 21419 21607
subst 21064 21339 21070 21401 21608
subst 21064 21070 985 21338 21609
gen 21610
gen 21611
gen 21612
mp 989 21058 21613
intro 21614
* 16657 5
* 17299 1
s 21617
= 21616 21618
imp 21619 89
all 21620
imp 21621 89
imp 21622 89
all 21623
imp 21624 89
= 58 252
imp 21626 89
all 21627
spec 18048 193 3377
spec 483 1 3377
mp 483 21629 21630
imp 1117 186
imp 11804 21632
spec 20732 17 20733
spec 21633 112 21634
+ 193 5
= 21636 17
spec 998 5 3377
+ 6 17
= 21639 1
+ 51 13
+ 168 5
= 1 21642
= 21642 1
+ 11838 5
= 21645 1
+ 51 18
= 21647 304
refl 7027
law 21649
subst 21648 8 13 19373 21650
+ 11838 1
+ 51 25
= 21652 21653
spec 7029 5 7030
spec 21654 1 21655
subst 21646 7027 21641 21651 21656
= 21642 13
refl 7
law 21659
subst 21658 6 4857 11875 21660
subst 21644 7026 21641 21657 21661
subst 21643 7 21641 21662 21660
+ 304 5
spec 7028 5 7031
= 21639 42
refl 21636
law 21667
subst 21666 193 304 7067 21668
subst 21640 21664 21641 21665 21669
subst 21640 21641 7 21663 21670
subst 21640 7 17 3377 21671
mp 21637 21638 21672
intro 21673
mp 1000 21635 21674
mp 1836 21675 3377
mp 1949 21631 21676
* 18189 5
s 20981
= 21678 21679
imp 21680 89
all 21681
imp 21682 89
imp 21683 89
all 21684
imp 21685 89
* 16657 1
* 16656 16656
* 16656 21688
s 21689
= 21687 21690
imp 21691 89
all 21692
= 304 16656
imp 21694 89
all 21695
imp 21696 89
spec 932 957 3377
= 304 421
imp 21699 89
all 21700
imp 21701 89
imp 308 21702
imp 12315 21703
spec 816 168 3377
spec 21704 252 21705
mp 12311 21706 18752
mp 2284 21707 3377
mp 21697 21698 21708
* 531 400
s 21710
* 21711 5
s 20966
= 21712 21713
imp 21714 89
all 21715
imp 21716 89
imp 21717 89
all 21718
imp 21719 89
* 420 17
* 420 18188
* 21721 21722
+ 21723 5
* 18189 21724
= 21725 21679
imp 21726 89
all 21727
imp 21728 89
* 329 16656
* 10296 21730
+ 21731 1
spec 21718 21732 3377
* 16657 21732
* 17299 21731
s 21735
= 21734 21736
spec 21727 21731 3377
= 21725 1
* 16657 21731
+ 21740 21687
* 18189 21723
+ 21742 21678
= 21743 1
+ 21740 21690
* 18188 18188
* 18188 21746
s 21747
+ 21742 21748
= 21749 1
* 1070 21731
s 21751
+ 21740 21752
* 17212 21723
s 21754
+ 21742 21755
= 21756 1
+ 16657 1070
* 21758 21731
s 21759
+ 18189 17212
* 21761 21723
s 21762
* 1 21723
s 21764
= 21763 21765
= 1 17328
= 17328 1
+ 329 168
* 21769 395
s 21770
+ 420 329
* 21772 309
s 21773
= 21774 1
+ 16656 1070
s 21776
= 1 21761
+ 18189 1
+ 18188 1
s 21780
= 21779 21781
spec 11 16656 3377
spec 21782 1070 21783
refl 21758
law 21785
subst 21778 21758 21777 21784 21786
= 21774 193
* 21772 1
+ 600 616
= 21789 21790
+ 531 5
* 21792 1
* 531 1
+ 21794 59
= 21793 21795
all 21796
spec 80 329 3377
spec 21797 168 21798
spec 21791 395 21799
refl 21771
law 21801
subst 21788 21770 21776 21800 21802
subst 21775 21777 21758 21787 21803
s 14624
= 17328 21805
+ 329 17
s 21807
= 1 21772
addS 329 17
law 21810
refl 21769
law 21812
subst 21809 21769 21808 21811 21813
= 531 193
+ 420 112
= 1 21816
refl 21807
law 21818
subst 21817 21807 127 3377 21819
refl 420
law 21821
subst 21815 127 21807 21820 21822
subst 19342 21808 21769 21814 21823
refl 17299
law 21825
subst 21806 420 21769 21824 21826
subst 21768 21771 21758 21804 21827
subst 21767 17299 21758 21828 21826
refl 21760
law 21830
subst 21766 21758 17299 21829 21831
+ 21740 21751
s 21833
+ 21742 21754
s 21835
= 21836 193
= 1 21762
* 21761 1
* 18189 1
* 17212 1
+ 21840 21841
= 21839 21842
+ 21711 5
* 21844 1
* 21711 1
+ 21846 59
= 21845 21847
all 21848
spec 80 16657 3377
spec 21849 1070 21850
spec 21843 21731 21851
refl 21759
law 21853
subst 21838 21759 21833 21852 21854
refl 21834
law 21856
subst 21837 21833 21759 21855 21857
addS 21740 21751
law 21859
subst 21757 21834 21760 21858 21860
subst 21757 21760 21736 21832 21861
+ 21742 193
= 21749 21863
= 1 21754
= 21754 1
* 168 10296
* 395 21730
* 21867 21868
* 309 21722
* 1 21870
= 21871 21747
* 329 21721
= 1 21873
= 21873 1
* 329 12374
* 329 17
* 420 21877
= 21878 600
refl 21876
law 21880
subst 21879 12374 395 3377 21881
+ 21426 355
+ 1307 21883
+ 5 21884
= 1 21878
= 21878 1
+ 5 1307
* 14796 21888
* 14845 19782
= 21890 1
+ 21888 21883
+ 19782 1
+ 17 11738
= 21893 21894
spec 4808 1307 4809
spec 21895 21883 21896
* 51 21888
* 112 21888
+ 21898 21899
* 51 19782
* 127 19782
+ 21901 21902
= 21903 1
+ 21888 21899
+ 19782 21902
= 21906 21893
= 21902 1
+ 355 21426
+ 1 16398
= 21099 21910
spec 15 355 3377
spec 21911 21426 21912
* 112 1307
+ 148 21914
* 127 11737
+ 146 21916
= 21917 1
+ 355 21914
+ 16398 21916
= 21920 21099
= 21916 1
* 5 934
* 17 1917
= 21924 70
refl 21923
law 21926
subst 21925 934 11737 20165 21927
* 355 17
* 16398 1
* 17 5698
= 21930 21931
spec 21159 112 21160
spec 21932 17 21933
* 148 17
* 146 112
= 21936 798
refl 21935
law 21938
subst 21937 148 355 20493 21939
= 1 21936
* 146 1
* 127 70
= 21942 21943
spec 14748 5 14749
spec 21944 17 21945
subst 21941 21935 21914 21946 21939
subst 21922 21935 21929 21940 21947
subst 21922 21929 21923 21934 21948
subst 21922 21923 21426 21928 21949
refl 21919
law 21951
subst 21921 21914 21426 21950 21952
+ 1 21916
= 21917 21954
refl 21915
law 21956
subst 21955 148 355 20493 21957
subst 21918 21919 21909 21953 21958
* 127 25
+ 146 5698
= 21960 21961
* 252 8
+ 11515 4019
= 21963 21964
all 21965
spec 74 112 3377
spec 21966 5 21967
spec 21962 1307 21968
subst 21908 21915 21909 21959 21969
subst 21908 21909 21883 21913 21970
refl 21905
law 21972
subst 21907 21899 21883 21971 21973
+ 1 21902
= 21903 21975
= 21901 1
* 51 1307
+ 218 21978
+ 4838 20538
= 21980 1
+ 5 21978
+ 17 20538
= 21983 25
spec 56 1307 3377
refl 21982
law 21986
subst 21984 21978 1307 21985 21987
+ 1 20538
= 21980 21989
refl 21979
law 21991
subst 21990 218 5 4844 21992
subst 21981 21982 21888 21988 21993
spec 20558 1307 20564
subst 21977 21979 21888 21994 21995
refl 21900
law 21997
subst 21976 21898 21888 21996 21998
subst 21904 21905 21892 21974 21999
spec 20656 21888 20657
subst 21891 21900 21892 22000 22001
subst 21891 21892 21885 21897 22002
* 14796 12374
* 14845 21877
= 22005 20654
= 21877 1
* 11838 5
* 14796 17
= 22009 1
+ 218 69
+ 4838 934
= 22012 1
+ 5 69
+ 17 934
= 22015 25
refl 22014
law 22017
subst 22016 69 1307 11731 22018
= 22012 11852
refl 22011
law 22021
subst 22020 218 5 4844 22022
subst 22013 22014 21888 22019 22023
= 20636 20639
spec 4861 17 4862
spec 22025 5 22026
subst 22010 22011 21888 22024 22027
= 21877 4866
refl 12374
law 22030
subst 22029 168 11838 14836 22031
subst 22007 22008 21888 22028 22032
refl 22004
law 22034
subst 22006 12374 21888 22033 22035
* 1 21877
= 21878 22037
subst 22038 329 14796 20139 21881
subst 21887 22004 21889 22036 22039
subst 21887 21889 21885 22003 22040
subst 21886 21876 21885 22041 21881
+ 5 355
* 11838 22043
+ 17 16398
* 14796 22045
= 22046 1
+ 1307 21426
+ 22043 22048
+ 11737 21524
+ 22045 22050
= 22051 1
+ 355 22048
+ 5 22053
+ 16398 22050
+ 17 22055
= 22056 25
= 22055 1
+ 1307 21909
+ 16398 21524
+ 11737 22060
= 22061 11738
refl 22059
law 22063
subst 22062 21909 21883 21913 22064
+ 16398 11738
+ 11737 21099
= 22066 22067
+ 1219 8
+ 1219 1
+ 5 22070
= 22069 22071
all 22072
spec 34 355 3377
spec 22073 1307 22074
spec 22068 21426 22075
subst 22058 22059 21884 22065 22076
refl 22054
law 22078
subst 22057 22053 21884 22077 22079
+ 22045 1
+ 17 21099
= 22081 22082
spec 4808 355 4809
spec 22083 22048 22084
subst 22052 22054 21885 22080 22085
* 51 22043
* 17 22043
+ 22087 22088
* 51 22045
* 112 22045
+ 22090 22091
= 22092 1
+ 22043 22088
+ 22045 22091
= 22095 22081
= 22091 1
+ 69 21560
* 112 16398
+ 934 22099
= 22100 1
+ 1307 21560
+ 11737 22099
= 22103 11738
= 22099 1
* 1307 112
spec 21195 112 21196
* 934 127
= 22108 14734
refl 21570
law 22110
subst 22109 69 1307 11731 22111
= 1 22108
spec 21468 112 21469
subst 22113 21570 21560 22114 22111
subst 22105 21570 22106 22112 22115
subst 22105 22106 21426 22107 22116
refl 22102
law 22118
subst 22104 21560 21426 22117 22119
+ 1 22099
= 22100 22121
refl 22098
law 22123
subst 22122 69 1307 11731 22124
subst 22101 22102 22048 22120 22125
* 112 25
+ 934 882
= 22127 22128
spec 5701 5 5702
spec 22129 355 22130
subst 22097 22098 22048 22126 22131
refl 22094
law 22133
subst 22096 22088 22048 22132 22134
+ 1 22091
= 22092 22136
= 22090 1
+ 218 21231
* 51 16398
+ 4838 22140
= 22141 1
+ 5 21231
+ 17 22140
= 22144 25
spec 56 355 3377
refl 22143
law 22147
subst 22145 21231 355 22146 22148
+ 1 22140
= 22141 22150
refl 22139
law 22152
subst 22151 218 5 4844 22153
subst 22142 22143 22043 22149 22154
spec 20558 355 20564
subst 22138 22139 22043 22155 22156
refl 22089
law 22158
subst 22137 22087 22043 22157 22159
subst 22093 22094 22049 22135 22160
spec 22025 22043 22026
subst 22047 22089 22049 22161 22162
subst 22047 22049 21885 22086 22163
* 11838 10296
* 14796 21721
= 22166 20636
= 21721 1
* 14796 5
* 14845 17
= 22170 1
+ 218 148
+ 4838 146
= 22173 1
+ 5 148
+ 17 146
= 22176 25
refl 22175
law 22178
subst 22177 148 355 20493 22179
+ 1 146
= 22173 22181
refl 22172
law 22183
subst 22182 218 5 4844 22184
subst 22174 22175 22043 22180 22185
spec 20656 5 20657
subst 22171 22172 22043 22186 22187
= 21721 4866
refl 10296
law 22190
subst 22189 329 14796 20139 22191
subst 22168 22169 22043 22188 22192
refl 22165
law 22194
subst 22167 10296 22043 22193 22195
* 1 21721
= 21873 22197
refl 21867
law 22199
subst 22198 168 11838 14836 22200
subst 21875 22165 22044 22196 22201
subst 21875 22044 21885 22164 22202
subst 21875 21885 21876 22042 22203
subst 21875 21876 16656 21882 22204
subst 21874 21867 16656 22205 22200
* 18188 1
= 22207 21747
= 1 21870
= 21870 1
* 395 329
* 22211 16656
* 309 420
* 22213 18188
* 1 18188
= 22214 22215
* 309 1
= 22217 14624
spec 66 395 3377
spec 22218 329 22219
refl 22212
law 22221
subst 22216 22211 16656 22220 22222
= 1 22214
* 22213 1
* 309 600
= 22225 22226
* 9872 1
* 400 59
= 22228 22229
all 22230
spec 86 395 3377
spec 22231 329 22232
spec 22227 16656 22233
subst 22224 22212 21868 22234 22222
subst 22210 22212 21688 22223 22235
refl 21868
law 22237
subst 22209 21868 21688 22236 22238
refl 21689
law 22240
subst 22208 21688 21868 22239 22241
subst 21872 16656 21867 22206 22242
* 21721 1
* 17212 22244
* 21873 22217
= 22245 22246
* 17258 59
* 400 1
* 421 22249
= 22248 22250
all 22251
* 531 17
* 22253 59
* 532 70
= 22254 22255
all 22256
all 22257
spec 940 168 3377
spec 22258 395 22259
spec 22252 10296 22260
spec 22247 21730 22261
subst 21866 21869 21689 22243 22262
refl 21751
law 22264
subst 21865 21751 21689 22263 22265
refl 21745
law 22267
subst 21864 21689 21751 22266 22268
subst 21750 21753 21736 21862 22269
+ 21742 1
= 21743 22271
refl 21741
law 22273
subst 22272 21687 21690 3377 22274
subst 21744 21745 21736 22270 22275
+ 21723 1
* 18189 22277
+ 21742 21840
= 22278 22279
* 21711 8
+ 21712 21846
= 22281 22282
all 22283
spec 74 16657 3377
spec 22284 21731 22285
spec 22280 1 22286
subst 21739 21741 21736 22276 22287
mp 21737 21738 22288
intro 22289
mp 21729 21733 22290
intro 22291
mp 21720 3377 22292
intro 22293
gen 22294
mp 21693 21709 22295
intro 22296
dne 22297
mp 21686 3377 22298
intro 22299
gen 22300
mp 21628 21677 22301
intro 22302
dne 22303
mp 21625 3377 22304
intro 22305
gen 22306
mp 291 3377 22307
intro 22308
dne 22309
intro 22310
intro 22311
intro 22312
intro 22313
gen 22314
gen 22315
gen 22316
gen 22317
mp 978 21615 22318
intro 22319
* 1917 69
= 22321 1
* 112 83
* 112 69
* 127 22324
= 22325 1
* 112 20078
* 146 148
= 1 22328
spec 21944 70 21945
refl 936
law 22331
subst 22329 936 22327 22330 22332
= 22325 5698
= 22324 1
* 17 148
= 1 22336
= 22336 1
= 22336 70
refl 20078
law 22340
subst 22339 70 4866 21181 22341
subst 22338 21558 21422 21579 22342
subst 22337 20078 21422 22343 22341
* 17 64
= 21914 1
* 1 69
= 21923 59
refl 22347
law 22349
subst 22348 69 1307 11731 22350
* 4866 5
spec 21175 5 21176
* 70 5
= 21935 4866
refl 22354
law 22356
subst 22355 70 4866 21181 22357
= 1 21935
spec 21158 5 21186
subst 22359 22354 22345 22360 22357
subst 22346 22354 22352 22358 22361
subst 22346 22352 22347 22353 22362
subst 22346 22347 21422 22351 22363
= 22324 882
refl 83
law 22366
subst 22365 59 64 21151 22367
subst 22335 22345 21422 22364 22368
subst 22335 21422 20078 22344 22369
refl 22323
law 22371
subst 22334 83 20078 22370 22372
subst 22326 22327 936 22333 22373
spec 20473 59 20474
subst 22322 22323 936 22374 22375
gen 22376
gen 22377
gen 22378
gen 22379
mp 941 22320 22380
intro 22381
* 17 21065
s 22383
= 12377 22384
imp 22385 89
all 22386
imp 22387 89
s 59
* 6 22389
= 22390 927
spec 22386 22389 3377
s 64
* 193 22393
* 1 1
* 1 22395
s 22396
= 22394 22397
* 6 5
s 22399
* 7012 22400
= 22401 1
+ 22395 22396
+ 22395 22403
+ 22395 22404
+ 1 22405
+ 1 22406
+ 1 22407
+ 51 22408
+ 51 22409
* 193 193
* 193 22411
s 22412
* 6 6
* 6 22414
s 22415
= 1 22416
= 22416 1
+ 22409 51
+ 925 926
+ 925 22420
+ 925 22421
+ 5 22422
+ 5 22423
+ 5 22424
+ 51 22425
+ 22426 51
= 22427 1
+ 22408 51
+ 51 22429
+ 22425 51
+ 51 22431
= 22432 304
= 22431 1
+ 51 22407
+ 1 22435
spec 20593 22407 20595
+ 22407 51
+ 1 22438
+ 22424 51
+ 5 22440
= 22441 8
= 22440 1
+ 51 22406
+ 1 22444
spec 20593 22406 20595
+ 22406 51
+ 1 22447
+ 22423 51
+ 5 22449
= 22450 8
= 22449 1
+ 51 22405
+ 1 22453
spec 20593 22405 20595
+ 22405 51
+ 1 22456
+ 22422 51
+ 5 22458
= 22459 8
= 22458 1
+ 51 22404
+ 22395 22462
+ 925 304
+ 925 1
+ 51 22465
= 22464 22466
+ 21065 8
+ 21065 1
+ 5 22469
= 22468 22470
all 22471
spec 34 22395 3377
spec 22472 51 22473
spec 22467 22404 22474
+ 22404 51
+ 22395 22476
+ 22421 51
+ 925 22478
= 22479 22465
= 22478 1
+ 51 22403
+ 22395 22482
spec 22467 22403 22474
+ 22403 51
+ 22395 22485
+ 22420 51
+ 925 22487
= 22488 22465
= 22487 1
+ 51 22396
+ 22395 22491
spec 22467 22396 22474
+ 22396 51
+ 22395 22494
+ 926 51
+ 925 22496
= 22497 22465
+ 926 1
+ 1 926
= 22499 22500
spec 15 22396 3377
spec 22501 51 22502
refl 22495
law 22504
subst 22498 22494 22491 22503 22505
+ 22420 1
+ 925 22499
= 22507 22508
+ 21065 5
+ 22510 1
= 22511 22468
all 22512
spec 23 22395 3377
spec 22513 22396 22514
spec 22509 51 22515
subst 22490 22495 22492 22506 22516
subst 22490 22492 22482 22493 22517
refl 22486
law 22519
subst 22489 22485 22482 22518 22520
+ 22421 1
+ 925 22507
= 22522 22523
spec 22513 22403 22514
spec 22524 51 22525
subst 22481 22486 22483 22521 22526
subst 22481 22483 22462 22484 22527
refl 22477
law 22529
subst 22480 22476 22462 22528 22530
+ 22422 1
+ 925 22522
= 22532 22533
spec 22513 22404 22514
spec 22534 51 22535
subst 22461 22477 22463 22531 22536
subst 22461 22463 22453 22475 22537
refl 22457
law 22539
subst 22460 22456 22453 22538 22540
+ 22423 1
+ 5 22532
= 22542 22543
spec 22 22405 19135
spec 22544 51 22545
subst 22452 22457 22454 22541 22546
subst 22452 22454 22444 22455 22547
refl 22448
law 22549
subst 22451 22447 22444 22548 22550
+ 22424 1
+ 5 22542
= 22552 22553
spec 22 22406 19135
spec 22554 51 22555
subst 22443 22448 22445 22551 22556
subst 22443 22445 22435 22446 22557
refl 22439
law 22559
subst 22442 22438 22435 22558 22560
+ 22425 1
+ 5 22552
= 22562 22563
spec 22 22407 19135
spec 22564 51 22565
subst 22434 22439 22436 22561 22566
subst 22434 22436 22409 22437 22567
refl 22430
law 22569
subst 22433 22429 22409 22568 22570
+ 22426 1
+ 51 22562
= 22572 22573
spec 7029 22408 7030
spec 22574 51 22575
subst 22428 22430 22410 22571 22576
s 22409
= 1 22427
+ 22409 0
s 22580
+ 22426 0
s 22582
= 22583 193
add0 22409
law 22585
refl 22581
law 22587
subst 22584 22580 22409 22586 22588
addS 22409 0
law 22590
subst 22428 22581 22578 22589 22591
refl 22419
law 22593
subst 22579 22419 22578 22592 22594
= 22416 193
= 22415 1
+ 1 22395
+ 1 22598
+ 51 22599
* 304 22600
+ 5 925
+ 5 22602
+ 51 22603
* 4857 22604
= 22605 1
+ 1 22404
+ 22600 22607
+ 5 22421
+ 22604 22609
= 22610 1
+ 22599 22607
+ 51 22612
+ 22603 22609
+ 51 22614
= 22615 304
= 22614 1
+ 22598 22607
+ 1 22618
+ 22602 22609
+ 5 22620
= 22621 8
= 22620 1
+ 22395 22607
+ 1 22624
+ 925 22609
+ 5 22626
= 22627 8
+ 925 8
+ 5 22465
= 22629 22630
spec 22472 1 22473
spec 22631 22404 22632
refl 22625
law 22634
subst 22628 22624 22406 22633 22635
+ 22602 1
= 22637 22630
spec 22 22395 19135
spec 22638 22607 22639
subst 22623 22625 22407 22636 22640
refl 22619
law 22642
subst 22622 22618 22407 22641 22643
+ 22603 1
+ 5 22637
= 22645 22646
spec 22 22598 19135
spec 22647 22607 22648
subst 22617 22619 22408 22644 22649
refl 22613
law 22651
subst 22616 22612 22408 22650 22652
+ 22604 1
+ 51 22645
= 22654 22655
spec 7029 22599 7030
spec 22656 22607 22657
subst 22611 22613 22409 22653 22658
* 51 22600
* 1 22600
+ 22660 22661
* 51 22604
* 5 22604
+ 22663 22664
= 22665 1
+ 22600 22661
+ 22604 22664
= 22668 22654
= 22664 1
* 1 22599
+ 52 22671
* 5 22603
+ 4993 22673
= 22674 1
+ 1 22671
+ 5 22673
= 22677 8
= 22673 1
* 1 22598
+ 22395 22680
* 5 22602
+ 925 22682
= 22683 22465
* 5 8
+ 925 59
= 22685 22686
spec 73 1 19227
spec 22687 22395 22688
refl 22681
law 22690
subst 22684 22680 22403 22689 22691
spec 22687 22598 22688
subst 22679 22681 22404 22692 22693
refl 22676
law 22695
subst 22678 22671 22404 22694 22696
+ 1 22673
= 22674 22698
refl 22672
law 22700
subst 22699 52 1 19235 22701
subst 22675 22676 22607 22697 22702
spec 19242 22599 19243
subst 22670 22672 22607 22703 22704
refl 22667
law 22706
subst 22669 22661 22607 22705 22707
+ 1 22664
= 22665 22709
= 22663 1
* 51 22599
+ 7616 22712
* 51 22603
+ 7616 22714
= 22715 1
+ 51 22712
+ 51 22714
= 22718 304
= 22714 1
* 51 22598
+ 55 22721
* 51 22602
+ 218 22723
= 22724 1
+ 1 22721
+ 5 22723
= 22727 8
= 22723 1
* 51 22395
+ 55 22730
* 51 925
+ 218 22732
= 22733 1
+ 1 22730
+ 5 22732
= 22736 8
spec 56 22395 3377
refl 22735
law 22739
subst 22737 22730 22395 22738 22740
+ 1 22732
= 22733 22742
refl 22731
law 22744
subst 22743 55 1 13152 22745
subst 22734 22735 22598 22741 22746
spec 20562 1 20563
spec 20561 22395 22748
subst 22729 22731 22598 22747 22749
refl 22726
law 22751
subst 22728 22721 22598 22750 22752
+ 1 22723
= 22724 22754
refl 22722
law 22756
subst 22755 55 1 13152 22757
subst 22725 22726 22599 22753 22758
spec 20561 22598 22748
subst 22720 22722 22599 22759 22760
refl 22717
law 22762
subst 22719 22712 22599 22761 22763
+ 1 22714
= 22715 22765
refl 22713
law 22767
subst 22766 7616 51 7621 22768
subst 22716 22717 22600 22764 22769
spec 21249 22599 21250
subst 22711 22713 22600 22770 22771
refl 22662
law 22773
subst 22710 22660 22600 22772 22774
subst 22666 22667 22608 22708 22775
spec 4861 1 4862
spec 4860 22600 22777
subst 22606 22662 22608 22776 22778
subst 22606 22608 22409 22659 22779
* 304 22411
* 4857 22414
= 22782 4858
= 22414 1
* 304 304
* 4857 4857
= 22786 1
+ 304 22598
spec 7028 22598 7031
* 1 304
+ 21247 22790
* 51 4857
* 5 4857
+ 22792 22793
= 22794 1
+ 304 22790
+ 4857 22793
= 22797 7026
= 22793 1
+ 52 22395
+ 4993 925
+ 1 925
= 22801 22802
refl 22800
law 22804
subst 22803 52 1 19235 22805
spec 19242 1 19243
subst 22799 22800 22598 22806 22807
refl 22796
law 22809
subst 22798 22790 22598 22808 22810
+ 1 22793
= 22794 22812
= 22792 1
+ 7616 218
= 22815 1
+ 51 55
+ 51 218
= 22818 304
refl 22817
law 22820
subst 22819 55 1 13152 22821
+ 1 218
= 22815 22823
refl 21248
law 22825
subst 22824 7616 51 7621 22826
subst 22816 22817 304 22822 22827
spec 21249 1 21250
subst 22814 21248 304 22828 22829
refl 22791
law 22831
subst 22813 21247 304 22830 22832
subst 22795 22796 22788 22811 22833
spec 4860 304 22777
subst 22787 22791 22788 22834 22835
subst 22787 22788 22600 22789 22836
* 304 193
* 4857 6
= 22839 4858
refl 22838
law 22841
subst 22840 193 304 7067 22842
* 1 6
= 22414 22844
refl 22411
law 22846
subst 22845 193 304 7067 22847
subst 22784 22838 22785 22843 22848
subst 22784 22785 22600 22837 22849
refl 22781
law 22851
subst 22783 22411 22600 22850 22852
* 1 22414
= 22415 22854
refl 22412
law 22856
subst 22855 193 304 7067 22857
subst 22597 22781 22601 22853 22858
subst 22597 22601 22409 22780 22859
refl 22413
law 22861
subst 22596 22412 22409 22860 22862
subst 22418 22578 22419 22595 22863
subst 22418 22419 22410 22577 22864
subst 22417 22413 22410 22865 22862
+ 51 22598
* 7010 22867
+ 51 4857
+ 51 22602
* 22869 22870
= 22871 1
+ 1 22607
+ 51 22873
+ 22867 22874
+ 5 22609
+ 51 22876
+ 22870 22877
= 22878 1
+ 22598 22874
+ 51 22880
+ 22602 22877
+ 51 22882
= 22883 304
= 22882 1
+ 22395 22874
+ 1 22886
+ 925 22877
+ 5 22888
= 22889 8
= 22888 1
+ 22395 22873
+ 51 22892
+ 925 22876
+ 51 22894
= 22895 304
= 22894 1
spec 22631 22607 22632
subst 22897 22625 22407 22636 22898
refl 22893
law 22900
subst 22896 22892 22407 22899 22901
spec 22467 22873 22474
subst 22891 22893 22435 22902 22903
refl 22887
law 22905
subst 22890 22886 22435 22904 22906
spec 22638 22874 22639
subst 22885 22887 22436 22907 22908
subst 22885 22436 22409 22437 22909
refl 22881
law 22911
subst 22884 22880 22409 22910 22912
+ 22870 1
+ 51 22637
= 22914 22915
spec 7029 22598 7030
spec 22916 22874 22917
subst 22879 22881 22410 22913 22918
* 51 22867
* 304 22867
+ 22920 22921
* 51 22870
* 4857 22870
+ 22923 22924
= 22925 1
+ 22867 22921
+ 22870 22924
= 22928 22914
= 22924 1
+ 1 22403
+ 22867 22931
+ 5 22420
+ 22870 22933
= 22934 1
+ 22598 22931
+ 51 22936
+ 22602 22933
+ 51 22938
= 22939 304
= 22938 1
+ 22395 22931
+ 1 22942
+ 925 22933
+ 5 22944
= 22945 8
spec 22631 22403 22632
refl 22943
law 22948
subst 22946 22942 22607 22947 22949
spec 22638 22931 22639
subst 22941 22943 22873 22950 22951
refl 22937
law 22953
subst 22940 22936 22873 22952 22954
spec 22916 22931 22917
subst 22935 22937 22874 22955 22956
* 1 22867
+ 22920 22958
* 5 22870
+ 22923 22960
= 22961 1
+ 22867 22958
+ 22870 22960
= 22964 22914
= 22960 1
+ 52 22680
+ 4993 22682
= 22968 1
+ 1 22680
+ 5 22682
= 22971 8
refl 22970
law 22973
subst 22972 22680 22403 22689 22974
+ 1 22682
= 22968 22976
refl 22967
law 22978
subst 22977 52 1 19235 22979
subst 22969 22970 22931 22975 22980
spec 19242 22598 19243
subst 22966 22967 22931 22981 22982
refl 22963
law 22984
subst 22965 22958 22931 22983 22985
+ 1 22960
= 22961 22987
= 22923 1
+ 7616 22721
+ 7616 22723
= 22991 1
+ 51 22721
+ 51 22723
= 22994 304
refl 22993
law 22996
subst 22995 22721 22598 22750 22997
= 22991 22754
refl 22990
law 23000
subst 22999 7616 51 7621 23001
subst 22992 22993 22867 22998 23002
spec 21249 22598 21250
subst 22989 22990 22867 23003 23004
refl 22959
law 23006
subst 22988 22920 22867 23005 23007
subst 22962 22963 22932 22986 23008
spec 4860 22867 22777
subst 22930 22959 22932 23009 23010
subst 22930 22932 22874 22957 23011
refl 22927
law 23013
subst 22929 22921 22874 23012 23014
+ 1 22924
= 22925 23016
refl 22922
law 23018
subst 23017 22920 22867 23005 23019
subst 22926 22927 22875 23015 23020
* 22869 1
+ 55 4858
= 23022 23023
spec 4861 304 4862
spec 23024 22867 23025
subst 22872 22922 22875 23021 23026
subst 22872 22875 22410 22919 23027
* 193 1
s 23029
* 7010 23030
* 22869 22400
= 23032 23022
= 22400 1
+ 22598 51
+ 22602 51
= 23036 1
+ 51 22395
+ 1 23038
spec 20593 22395 20595
+ 22395 51
+ 1 23041
+ 925 51
+ 5 23043
= 23044 8
= 22465 22802
spec 15 22395 3377
spec 23046 51 23047
refl 23042
law 23049
subst 23045 23041 23038 23048 23050
spec 22638 51 22639
subst 23037 23042 23039 23051 23052
subst 23037 23039 22867 23040 23053
s 22598
= 1 23036
+ 22598 0
s 23057
+ 22602 0
s 23059
= 23060 193
add0 22598
law 23062
refl 23058
law 23064
subst 23061 23057 22598 23063 23065
addS 22598 0
law 23067
subst 23037 23058 23055 23066 23068
refl 23035
law 23070
subst 23056 23035 23055 23069 23071
= 22400 193
= 22399 1
* 304 1
* 4857 5
= 23076 1
+ 55 22395
+ 218 925
= 23079 22802
refl 23078
law 23081
subst 23080 55 1 13152 23082
spec 4860 1 22777
subst 23077 23078 22598 23083 23084
= 22399 64
refl 23029
law 23087
subst 23086 193 304 7067 23088
subst 23074 23075 22598 23085 23089
refl 23030
law 23091
subst 23073 23029 22598 23090 23092
subst 23034 23055 23035 23072 23093
subst 23034 23035 22867 23054 23094
refl 23031
law 23096
subst 23033 23030 22867 23095 23097
* 1 22400
= 22401 23099
* 7011 23030
refl 23101
law 23102
subst 23100 7011 7010 7072 23103
subst 22402 23031 22868 23098 23104
subst 22402 22868 22410 23028 23105
subst 22402 22410 22413 22866 23106
subst 22398 193 5 12677 23107
mp 22391 22392 23108
intro 23109
mp 22388 3377 23110
intro 23111
gen 23112
mp 196 12663 23113
intro 23114
dne 23115
intro 23116
gen 23117
mp 933 22382 23118
intro 23119
mp 192 15604 12629
intro 23121
gen 23122
mp 924 23120 23123
intro 23124
imp 1263 908
imp 308 23126
all 23127
imp 23128 912
imp 23129 89
imp 23130 89
imp 308 23131
imp 23132 89
imp 23133 89
all 23134
imp 23135 89
imp 920 23136
all 23137
imp 1306 908
imp 308 23139
all 23140
imp 23141 200
imp 23142 89
imp 23143 89
imp 308 23144
imp 23145 89
imp 23146 89
all 23147
imp 23148 89
ind 920
= 59 168
imp 23151 89
all 23152
imp 23153 89
imp 1306 23154
imp 308 23155
all 23156
imp 102 89
imp 23157 23158
imp 23159 89
imp 23160 89
imp 483 23161
imp 23162 89
spec 23147 193 3377
mp 483 3377 21630
spec 7968 0 12826
mp 308 23166 3377
mp 1306 23167 3377
mp 1302 15738 23168
intro 23169
dne 23170
intro 23171
intro 23172
gen 23173
mp 23157 3377 23174
mp 102 23175 18547
intro 23176
mp 23160 23165 23177
intro 23178
mp 23163 23164 23179
intro 23180
mp 23149 23150 23181
imp 15894 908
imp 308 23183
all 23184
imp 23185 10330
imp 23186 89
imp 23187 89
imp 308 23188
imp 23189 89
imp 23190 89
all 23191
imp 23192 89
* 5 168
= 304 23194
imp 23195 89
all 23196
imp 23197 89
* 17 329
= 59 23199
imp 23200 89
all 23201
imp 23202 89
imp 1263 23203
imp 308 23204
all 23205
= 113 23194
imp 23207 89
all 23208
imp 23209 89
imp 23210 89
imp 23206 23211
imp 23212 89
imp 23213 89
imp 23198 23214
imp 23215 89
spec 23191 22844 3377
spec 816 1 3377
spec 815 6 23218
mp 308 23219 3377
mp 1259 23220 15928
mp 23198 3377 23221
= 1 168
imp 23223 89
= 70 112
imp 23225 89
all 23226
imp 23227 89
= 70 148
imp 23229 89
all 23230
imp 23231 89
imp 23228 23232
spec 893 1 3377
spec 892 5 23234
spec 23233 168 23235
imp 562 993
imp 308 23237
spec 23238 1 3377
mp 308 23239 3377
spec 895 17 20947
spec 209 168 20945
mp 1263 23242 3377
mp 23224 23243 3377
mp 628 23241 23244
mp 451 23240 23245
mp 908 23236 23246
mp 23203 3377 23247
intro 23248
= 64 23194
spec 23201 5 3377
= 4866 23199
subst 3711 1 168 3377 3720
* 1 329
= 616 23254
spec 66 168 3377
spec 23255 5 23256
subst 23252 168 1 23253 23257
mp 23250 23251 23258
intro 23259
mp 23203 3377 23260
intro 23261
mp 23224 23249 23262
intro 23263
dne 23264
intro 23265
intro 23266
gen 23267
mp 23206 3377 23268
= 8 23194
imp 23270 89
all 23271
imp 23272 89
spec 6218 1 6219
spec 11277 22844 23274
mp 121 23275 3377
spec 903 1 3377
spec 902 6 23277
mp 1259 23278 15928
mp 23273 23276 23279
mp 23210 23269 23280
intro 23281
mp 23213 23222 23282
intro 23283
mp 23216 23217 23284
intro 23285
intro 23286
mp 121 3377 3377
intro 23288
intro 23289
mp 913 3377 23290
intro 23291
dne 23292
mp 121 23287 23293
intro 23294
mp 911 3377 3377
intro 23296
intro 23297
mp 913 3377 23298
intro 23299
dne 23300
mp 911 23295 23301
intro 23302
mp 914 3377 3377
intro 23304
intro 23305
mp 916 3377 23306
intro 23307
dne 23308
mp 914 23303 23309
intro 23310
mp 916 3377 17886
intro 23312
dne 23313
mp 308 23311 23314
intro 23315
mp 917 23316 3377
mp 23193 3377 23317
intro 23318
gen 23319
mp 919 3377 23320
intro 23321
dne 23322
intro 23323
gen 23324
mp 23138 23182 23325
gen 23326
mp 922 23125 23327
intro 23328
+ 4995 1
= 23330 69
imp 23331 89
all 23332
imp 23333 89
= 25 4995
imp 23335 89
all 23336
imp 23337 89
= 113 5679
imp 23339 89
all 23340
imp 23341 89
+ 5679 1
= 23343 5
imp 23344 89
all 23345
imp 23346 89
imp 23347 121
imp 23342 23348
spec 11278 4993 11279
spec 23349 59 23350
= 5 4993
imp 1934 121
spec 110 5 3377
spec 23353 4993 23354
= 1 4995
refl 4993
law 23357
subst 23356 4993 5 5001 23358
mp 23352 23355 23359
mp 23338 23351 23360
= 23343 148
imp 23362 89
all 23363
imp 23364 89
imp 308 23365
imp 6283 23366
all 11512
= 11514 148
imp 23369 89
all 23370
imp 23371 89
imp 108 23372
imp 12353 23373
all 23374
all 23375
spec 157 5 3377
spec 23376 5 23377
spec 23368 51 23378
spec 23367 1 23379
mp 17917 23380 17919
mp 308 23381 3377
mp 23334 23361 23382
intro 23383
gen 23384
gen 23385
mp 904 23329 23386
intro 23387
+ 8031 1
= 23389 6989
imp 23390 89
all 23391
imp 23392 89
= 14868 18
imp 23394 89
all 23395
imp 23396 89
imp 23397 8019
all 23398
spec 166 5 3377
spec 23399 1 23400
spec 164 51 23401
= 169 6989
imp 23403 89
all 23404
imp 23405 89
= 23389 168
imp 23407 89
all 23408
imp 23409 89
+ 14822 1
= 23411 329
imp 23412 89
all 23413
imp 23414 89
= 23411 5
imp 23416 89
all 23417
imp 23418 89
imp 11652 23419
imp 23415 23420
+ 14857 1
= 23422 17
imp 23423 89
all 23424
imp 23425 89
= 23422 5
imp 23427 89
all 23428
imp 23429 89
imp 108 23430
imp 23426 23431
all 23432
spec 125 6989 3377
spec 23433 6 23434
spec 23421 2501 23435
= 6989 6
imp 11862 23419
spec 110 6989 3377
spec 23438 6 23439
subst 23223 6 4857 11875 7254
subst 11862 4857 6 23441 8035
mp 23437 23440 23442
mp 23410 23436 23443
= 7 6989
imp 23445 89
all 23446
imp 23447 89
imp 186 11652
imp 12361 23449
spec 13012 193 13013
spec 23450 2501 23451
mp 173 23452 3377
= 193 2501
imp 4110 186
spec 110 193 3377
spec 23455 2501 23456
subst 7053 2501 304 7022 7065
subst 4110 304 2501 23458 7067
mp 23454 23457 23459
mp 23448 23453 23460
mp 23406 23444 23461
mp 23393 23402 23462
intro 23463
gen 23464
gen 23465
mp 897 23388 23466
intro 23467
= 5698 934
imp 23469 89
all 23470
imp 23471 89
* 112 64
= 23473 69
spec 23470 64 3377
* 127 1307
= 23476 1
* 882 5
* 1927 17
= 23479 4866
refl 23478
law 23481
subst 23480 882 17 3377 23482
= 1 23479
spec 14744 5 14750
subst 23484 23478 23473 23485 23482
subst 23477 23478 69 23483 23486
mp 23474 23475 23487
intro 23488
mp 23472 3377 23489
intro 23490
gen 23491
mp 885 3377 23492
intro 23493
dne 23494
intro 23495
gen 23496
gen 23497
gen 23498
mp 894 23468 23499
intro 23500
= 7 355
imp 23502 89
all 23503
imp 23504 89
imp 503 505
imp 393 505
= 330 253
imp 23508 89
all 23509
imp 23510 89
imp 23511 89
imp 451 23512
imp 23513 89
imp 23514 89
imp 6890 23515
imp 23516 89
imp 23517 89
all 23518
imp 23519 89
imp 387 23520
imp 495 23521
imp 23522 89
imp 23507 23523
imp 23524 89
imp 23525 89
imp 23506 23526
imp 23527 89
imp 859 23528
imp 204 23529
imp 797 23530
imp 387 23531
imp 495 23532
imp 2451 2487
imp 23534 89
imp 23535 89
all 23536
imp 23537 89
imp 499 23538
imp 1618 23539
imp 23540 89
imp 506 23541
imp 23542 89
imp 23543 89
imp 2436 23544
imp 23545 89
imp 23511 23546
imp 451 23547
imp 1512 23548
imp 499 23549
imp 1618 23550
all 23551
= 563 310
imp 23553 89
all 23554
imp 23555 89
imp 23556 89
imp 562 23557
imp 23558 89
imp 23559 89
imp 2378 23560
imp 23561 89
imp 23562 89
all 23563
imp 23564 89
imp 499 23565
imp 2310 23566
imp 23567 89
imp 506 23568
imp 23569 89
imp 23570 89
imp 2363 23571
imp 23572 89
imp 15612 23573
imp 451 23574
imp 2479 23575
imp 499 23576
imp 2310 23577
all 23578
all 23579
spec 592 17 3377
spec 23580 1 23581
spec 23552 5 23582
spec 23533 1 23583
mp 383 23584 3377
imp 797 308
imp 1512 308
all 23587
spec 835 17 3377
mp 499 23589 13114
spec 23588 5 23590
spec 23586 1 23591
mp 831 23592 3377
mp 308 23585 23593
mp 831 23594 3377
mp 92 23595 20694
+ 219 1
= 23597 355
imp 23598 89
all 23599
imp 23600 89
= 7 219
imp 23602 89
all 23603
imp 23604 89
= 169 16561
imp 23606 89
all 23607
imp 23608 89
+ 16561 1
= 23610 5
imp 23611 89
all 23612
imp 23613 89
imp 23614 186
imp 23609 23615
s 55
spec 20732 23617 20733
spec 23616 4866 23618
= 193 23617
spec 23455 23617 23456
= 1 219
= 219 1
= 219 193
refl 23617
law 23625
subst 23624 55 1 13152 23626
subst 23623 193 2501 7066 23627
subst 23623 2501 304 7022 23628
subst 23622 23617 304 23629 23626
subst 4110 304 23617 23630 7067
mp 23620 23621 23631
mp 23605 23619 23632
= 2007 355
imp 23634 89
all 23635
imp 23636 89
= 23597 148
imp 23638 89
all 23639
imp 23640 89
= 23610 146
imp 23642 89
all 23643
imp 23644 89
imp 11490 23614
imp 23645 23646
+ 16525 1
= 23648 17
imp 23649 89
all 23650
imp 23651 89
= 23648 5
imp 23653 89
all 23654
imp 23655 89
imp 108 23656
imp 23652 23657
all 23658
spec 125 23617 3377
spec 23659 70 23660
spec 23647 4866 23661
= 23610 1927
imp 23663 89
all 23664
imp 23665 89
imp 108 23666
imp 387 23667
imp 495 23668
= 23610 11515
imp 23670 89
all 23671
imp 23672 89
imp 108 23673
imp 387 23674
imp 1618 23675
all 23676
= 23610 148
imp 23678 89
all 23679
imp 23680 89
imp 108 23681
imp 387 23682
imp 383 23683
all 23684
all 23685
spec 852 51 3377
spec 23686 17 23687
spec 23677 1 23688
spec 23669 1 23689
mp 383 23690 3377
mp 308 23691 23593
mp 92 23692 20694
mp 23641 23662 23693
spec 15349 4866 15350
mp 21149 23695 21181
mp 23637 23694 23696
mp 23601 23633 23697
mp 23505 23596 23698
intro 23699
intro 23700
gen 23701
gen 23702
gen 23703
mp 881 23501 23704
intro 23705
+ 21721 1
= 23707 148
imp 23708 89
all 23709
imp 23710 89
= 842 21721
imp 23712 89
all 23713
imp 23714 89
= 1523 17591
imp 23716 89
all 23717
imp 23718 89
+ 17591 1
= 23720 5
imp 23721 89
all 23722
imp 23723 89
= 1523 5
imp 23725 89
all 23726
imp 23727 89
imp 23724 23728
imp 23719 23729
= 14647 17
imp 23731 89
all 23732
imp 23733 89
= 14647 5
imp 23735 89
all 23736
imp 23737 89
imp 108 23738
imp 23734 23739
all 23740
spec 125 21059 3377
spec 23741 10296 23742
spec 23730 70 23743
+ 146 51
+ 23745 1
= 23746 21721
imp 23747 89
all 23748
imp 23749 89
= 842 23745
imp 23751 89
all 23752
imp 23753 89
+ 1521 51
= 1523 23755
imp 23756 89
all 23757
imp 23758 89
+ 23755 1
= 23760 5
imp 23761 89
all 23762
imp 23763 89
imp 23764 23728
imp 23759 23765
+ 148 51
spec 23741 23767 23742
spec 23766 10296 23768
= 21059 23767
= 841 1
imp 23771 23728
spec 110 21059 3377
spec 23772 23767 23773
= 1 23745
= 23745 1
spec 21911 51 21912
= 23745 2501
refl 23767
law 23779
subst 23778 148 355 20493 23780
subst 23776 21274 21079 23777 23781
subst 23775 23767 21079 23782 23780
s 355
+ 16398 51
= 1 23785
= 23785 1
+ 16398 0
s 23788
= 23789 193
add0 355
law 23791
refl 21280
law 23793
subst 23790 21279 355 23792 23794
addS 355 0
law 23796
subst 23787 21280 23784 23795 23797
refl 21274
law 23799
subst 23786 21274 23784 23798 23800
= 841 193
refl 21059
law 23803
subst 23802 148 355 20493 23804
subst 23771 23784 21274 23801 23805
subst 23771 21274 21079 23777 23806
subst 23771 21079 23767 23783 23807
mp 23770 23774 23808
mp 23754 23769 23809
+ 146 17
+ 23811 1
= 23812 21721
imp 23813 89
all 23814
imp 23815 89
= 23746 23811
imp 23817 89
all 23818
imp 23819 89
+ 1521 112
= 23760 23821
imp 23822 89
all 23823
imp 23824 89
+ 23821 1
= 23826 5
imp 23827 89
all 23828
imp 23829 89
imp 23830 23764
imp 23825 23831
+ 2289 51
+ 23833 1
= 23834 17
imp 23835 89
all 23836
imp 23837 89
= 23834 5
imp 23839 89
all 23840
imp 23841 89
imp 108 23842
imp 23838 23843
all 23844
+ 148 5
spec 125 23767 3377
spec 23845 23846 23847
spec 23832 10296 23848
= 147 146
imp 23850 89
all 23851
imp 23852 89
= 2424 1521
imp 23854 89
all 23855
imp 23856 89
+ 1521 5
= 23760 23858
imp 23859 89
all 23860
imp 23861 89
imp 308 23862
imp 23857 23863
= 2290 2289
imp 23865 89
all 23866
imp 23867 89
+ 2289 17
+ 23869 1
+ 2289 5
= 23870 23871
imp 23872 89
all 23873
imp 23874 89
imp 108 23875
imp 23868 23876
all 23877
= 8072 112
imp 23879 89
all 23880
imp 23881 89
+ 8071 17
+ 23883 1
= 23884 135
imp 23885 89
all 23886
imp 23887 89
imp 108 23888
imp 23882 23889
all 23890
all 23891
spec 144 148 3377
spec 23892 148 23893
spec 23878 51 23894
spec 23864 5 23895
spec 92 148 3377
mp 23853 23896 23897
mp 387 23898 3377
mp 23820 23849 23899
= 23846 10296
= 23811 1
imp 23902 23830
spec 110 23846 3377
spec 23903 10296 23904
= 1 21721
subst 23906 10296 22043 22193 22191
+ 355 5
spec 21911 5 21912
= 23811 42
refl 23846
law 23911
subst 23910 148 355 20493 23912
subst 23902 23908 22043 23909 23913
subst 23902 22043 10296 23907 23914
mp 23901 23905 23915
mp 23816 23900 23916
mp 23750 23810 23917
mp 23715 23744 23918
= 23720 1927
imp 23920 89
all 23921
imp 23922 89
imp 121 23923
imp 11975 23924
* 748 17
+ 23926 1
= 23927 11515
imp 23928 89
all 23929
imp 23930 89
imp 108 23931
imp 11985 23932
all 23933
* 2093 17
+ 23935 1
= 23936 148
imp 23937 89
all 23938
imp 23939 89
imp 108 23940
imp 11998 23941
all 23942
all 23943
spec 157 329 3377
spec 23944 17 23945
spec 23934 5 23946
spec 23925 1 23947
mp 840 23948 3377
mp 108 23949 3377
mp 23711 23919 23950
intro 23951
intro 23952
intro 23953
gen 23954
gen 23955
gen 23956
gen 23957
mp 853 23706 23958
intro 23959
imp 783 308
all 23961
imp 833 23962
all 23963
imp 720 308
all 23965
ind 833
imp 354 721
spec 723 5 3377
spec 23968 1 23969
mp 720 23970 3377
subst 3711 1 51 23971 3720
spec 92 51 3377
subst 308 51 1 23972 23973
intro 23974
gen 23975
mp 23966 23967 23976
= 5 14734
imp 23978 89
imp 6890 23979
imp 23980 89
imp 23981 89
all 23982
imp 23983 89
imp 2672 23984
imp 14586 89
imp 14398 23986
all 23987
spec 808 17 3377
spec 23988 5 23989
spec 23985 1 23990
mp 783 23991 3377
mp 799 3377 3377
intro 23993
intro 23994
mp 801 3377 23995
intro 23996
dne 23997
subst 1441 5 798 23998 6390
spec 815 112 23218
imp 6890 308
spec 24001 1 3377
mp 797 3377 3377
intro 24003
intro 24004
mp 801 3377 24005
intro 24006
dne 24007
mp 797 24002 24008
mp 308 24000 24009
mp 945 24010 3377
subst 308 798 5 23999 24011
mp 387 3377 24012
intro 24013
gen 24014
mp 804 23992 24015
intro 24016
dne 24017
intro 24018
gen 24019
intro 24020
gen 24021
mp 23964 23977 24022
intro 24023
gen 24024
mp 836 23960 24025
intro 24026
+ 7616 1
= 24028 69
imp 24029 89
all 24030
imp 24031 89
= 304 7616
imp 24033 89
all 24034
imp 24035 89
= 24028 5
imp 24037 89
all 24038
imp 24039 89
imp 24040 308
imp 24036 24041
spec 7969 7616 7970
spec 24042 59 24043
= 51 7616
spec 6484 7616 6485
= 1 7616
refl 7616
law 24048
subst 24047 7616 51 7621 24049
mp 24045 24046 24050
mp 24036 24044 24051
= 24028 148
imp 24053 89
all 24054
imp 24055 89
imp 308 24056
imp 499 24057
= 6302 1927
imp 24059 89
all 24060
imp 24061 89
imp 108 24062
imp 945 24063
all 24064
spec 6317 5 6318
spec 24065 51 24066
spec 24058 1 24067
mp 387 24068 3377
mp 308 24069 3377
mp 24032 24052 24070
intro 24071
intro 24072
gen 24073
gen 24074
mp 817 24027 24075
intro 24076
imp 15155 89
= 112 12533
imp 24079 89
imp 15166 24080
imp 24081 89
imp 24082 89
all 24083
imp 24084 89
s 22253
= 7 24086
imp 24087 89
all 24088
imp 24089 89
* 1 24086
+ 24091 5
= 112 24092
imp 24093 89
all 24094
imp 24095 89
imp 24096 89
imp 24090 24097
imp 24098 89
imp 24099 89
all 24100
imp 16495 89
all 24102
imp 24103 89
all 24104
spec 746 5 3377
spec 24105 1 24106
spec 744 112 24107
= 127 14601
imp 24109 89
imp 15211 24110
imp 24111 89
imp 24112 89
all 24113
imp 24114 89
spec 24113 1 3377
= 127 225
imp 24117 89
all 24118
imp 24119 89
imp 24120 89
imp 223 24121
imp 24122 89
= 395 244
imp 24124 89
all 24125
imp 24126 89
imp 24127 89
imp 242 24128
imp 24129 89
= 395 519
imp 24131 89
all 24132
imp 24133 89
imp 24134 89
imp 518 24135
imp 24136 89
imp 24130 24137
imp 1563 24138
all 24139
all 24140
= 169 1568
imp 24142 89
all 24143
imp 24144 89
+ 1573 17
= 127 24146
imp 24147 89
all 24148
imp 24149 89
imp 24150 89
imp 24145 24151
imp 24152 89
imp 24153 89
imp 24141 24154
imp 24155 89
imp 24156 89
imp 24123 24157
imp 24158 89
imp 24159 89
all 24160
imp 24161 89
spec 15164 17 3377
= 217 16561
imp 24164 89
all 24165
imp 24166 89
+ 16566 51
= 112 24168
imp 24169 89
all 24170
imp 24171 89
imp 24172 89
imp 24167 24173
imp 24174 89
* 256 127
s 24176
= 403 24177
imp 24178 89
all 24179
imp 24180 89
* 1 24177
+ 24182 401
= 252 24183
imp 24184 89
all 24185
imp 24186 89
imp 24187 89
imp 24181 24188
imp 24189 89
imp 1208 24190
imp 510 24191
all 24192
all 24193
imp 24194 24100
imp 24195 89
imp 24196 89
imp 24175 24197
imp 24198 89
spec 24160 5 3377
mp 24175 3377 3377
= 330 2095
imp 24202 89
all 24203
imp 24204 89
* 1264 252
s 24206
= 514 24207
imp 24208 89
all 24209
imp 24210 89
* 1 24207
+ 24212 512
= 395 24213
imp 24214 89
all 24215
imp 24216 89
imp 24217 89
imp 24211 24218
imp 24219 89
imp 17297 24220
imp 24205 24221
* 256 395
s 24223
= 1629 24224
imp 24225 89
all 24226
imp 24227 89
* 1 24224
+ 24229 1627
= 309 24230
imp 24231 89
all 24232
imp 24233 89
imp 24234 89
imp 24228 24235
imp 24236 89
imp 1084 24237
imp 3746 24238
all 24239
spec 24240 5 3377
spec 24222 1 24241
= 2750 2093
imp 24243 89
all 24244
imp 24245 89
imp 17523 11652
imp 10834 24247
spec 13012 395 13013
spec 24248 748 24249
mp 510 24250 3377
spec 102 395 3377
mp 24246 24251 24252
mp 2641 24242 24253
mp 1208 24254 3377
intro 24255
intro 24256
gen 24257
gen 24258
mp 24194 3377 24259
mp 24099 24260 3377
intro 24261
mp 24196 24201 24262
intro 24263
mp 24199 24200 24264
intro 24265
mp 24162 24163 24266
intro 24267
mp 15166 3377 24268
* 2645 17
s 24270
= 693 24271
imp 24272 89
all 24273
imp 24274 89
* 1 24271
+ 24276 691
= 112 24277
imp 24278 89
all 24279
imp 24280 89
imp 24281 89
imp 24275 24282
imp 24283 89
= 563 24271
imp 24285 89
all 24286
imp 24287 89
+ 24276 127
= 112 24289
imp 24290 89
all 24291
imp 24292 89
imp 24293 89
imp 24288 24294
imp 24295 89
* 6752 112
s 24297
= 1384 24298
imp 24299 89
all 24300
imp 24301 89
* 1 24298
+ 24303 252
= 127 24304
imp 24305 89
all 24306
imp 24307 89
imp 24308 89
imp 24302 24309
imp 24310 89
= 7 24298
imp 24312 89
all 24313
imp 24314 89
+ 24303 5
= 127 24316
imp 24317 89
all 24318
imp 24319 89
imp 24320 89
imp 24315 24321
imp 24322 89
imp 24323 6986
imp 24311 24324
* 3750 127
s 24326
= 169 24327
imp 24328 89
all 24329
imp 24330 89
* 1 24327
+ 24332 17
= 252 24333
imp 24334 89
all 24335
imp 24336 89
imp 24337 89
imp 24331 24338
imp 24339 89
= 7 24327
imp 24341 89
all 24342
imp 24343 89
+ 24332 5
= 252 24345
imp 24346 89
all 24347
imp 24348 89
imp 24349 89
imp 24344 24350
imp 24351 89
imp 24352 104
imp 24340 24353
all 24354
imp 17297 104
imp 17285 24356
all 24357
all 24358
= 309 664
imp 24360 89
all 24361
imp 24362 89
imp 24363 89
imp 662 24364
imp 24365 89
= 309 676
imp 24367 89
all 24368
imp 24369 89
imp 24370 89
imp 675 24371
imp 24372 89
imp 24373 104
imp 24366 24374
all 24375
all 24376
all 24377
spec 689 17 3377
spec 24378 5 24379
spec 24359 420 24380
spec 24355 112 24381
spec 24325 12533 24382
mp 24296 24383 3377
= 1384 531
imp 24385 89
all 24386
imp 24387 89
= 2383 748
imp 24389 89
all 24390
imp 24391 89
* 748 112
s 24393
= 7 24394
imp 24395 89
all 24396
imp 24397 89
* 1 24394
+ 24399 5
= 127 24400
imp 24401 89
all 24402
imp 24403 89
imp 24404 89
imp 24398 24405
imp 24406 89
= 312 24298
imp 24408 89
all 24409
imp 24410 89
+ 24303 310
= 127 24412
imp 24413 89
all 24414
imp 24415 89
imp 24416 89
imp 24411 24417
imp 24418 89
imp 24407 24419
imp 24392 24420
imp 2641 24191
all 24422
spec 24423 127 3377
spec 24421 1 24424
spec 92 420 3377
mp 24388 24425 24426
mp 24099 24427 3377
mp 24284 24384 24428
mp 24079 24269 24429
intro 24430
mp 24082 24116 24431
intro 24432
mp 24115 3377 24433
intro 24434
gen 24435
mp 24101 24108 24436
intro 24437
dne 24438
intro 24439
mp 771 3377 3377
intro 24441
intro 24442
mp 773 3377 24443
intro 24444
dne 24445
mp 771 24440 24446
intro 24447
mp 755 3377 3377
intro 24449
intro 24450
mp 773 3377 24451
intro 24452
dne 24453
mp 755 24448 24454
intro 24455
mp 774 3377 3377
intro 24457
intro 24458
mp 776 3377 24459
intro 24460
dne 24461
mp 774 24456 24462
intro 24463
mp 776 3377 17187
intro 24465
dne 24466
mp 232 24464 24467
intro 24468
mp 777 24469 3377
mp 24085 3377 24470
intro 24471
gen 24472
mp 779 3377 24473
intro 24474
dne 24475
mp 24078 3377 24476
intro 24477
gen 24478
mp 782 3377 24479
intro 24480
dne 24481
intro 24482
gen 24483
gen 24484
gen 24485
mp 809 24077 24486
intro 24487
imp 651 89
all 24489
+ 1032 5
= 24491 17
imp 24492 89
all 24493
imp 24494 89
imp 24495 89
imp 675 24496
imp 24497 89
imp 24498 89
all 24499
imp 24500 89
* 193 5
spec 735 24502 3377
spec 24501 17 24503
imp 683 89
all 24505
imp 24506 89
spec 24505 1 3377
= 24491 252
imp 24509 89
all 24510
imp 24511 89
imp 24512 89
imp 675 24513
imp 24514 89
imp 24515 683
* 958 1
+ 24517 5
= 24518 395
imp 24519 89
all 24520
imp 24521 89
imp 24522 89
imp 16363 24523
imp 24524 89
imp 24525 16372
all 24526
= 644 309
imp 24528 89
all 24529
imp 24530 89
imp 24531 89
imp 242 24532
imp 24533 89
= 309 244
imp 24535 89
all 24536
imp 24537 89
imp 24538 89
imp 242 24539
imp 24540 89
imp 24534 24541
all 24542
all 24543
spec 740 112 3377
spec 24544 17 24545
spec 24527 5 24546
spec 24516 1 24547
mp 651 24548 3377
mp 251 24508 24549
intro 24550
mp 24507 3377 24551
intro 24552
gen 24553
mp 24490 24504 24554
intro 24555
dne 24556
gen 24557
gen 24558
gen 24559
mp 747 24488 24560
intro 24561
mp 242 3377 3377
intro 24563
intro 24564
mp 650 3377 24565
intro 24566
dne 24567
mp 242 3377 24568
mp 648 3377 3377
intro 24570
intro 24571
mp 650 3377 24572
intro 24573
dne 24574
spec 666 1 3377
+ 18652 17
= 24577 42
= 1032 663
spec 66 238 3377
spec 24579 1 24580
refl 644
law 24582
subst 24578 643 243 24581 24583
= 1 24577
subst 24585 644 127 3377 24583
subst 4109 644 244 24584 24586
mp 245 24576 24587
intro 24588
mp 668 3377 24589
intro 24590
gen 24591
mp 647 24575 24592
intro 24593
dne 24594
mp 248 24569 24595
intro 24596
intro 24597
gen 24598
gen 24599
gen 24600
gen 24601
mp 741 24562 24602
intro 24603
= 629 168
imp 24605 89
all 24606
imp 24607 89
imp 24608 89
imp 628 24609
imp 24610 89
imp 24611 89
all 24612
imp 24613 89
imp 734 24614
all 24615
= 12682 0
imp 24617 89
all 24618
imp 24619 89
imp 24620 89
imp 12681 24621
imp 24622 89
imp 24623 89
all 24624
imp 24625 89
ind 734
+ 58 0
= 24628 0
imp 24629 89
all 24630
imp 24631 89
imp 24632 89
imp 483 24633
imp 24634 89
spec 24624 0 3377
* 193 0
+ 24637 0
= 24638 0
spec 24630 0 3377
* 6 0
+ 24641 0
= 24642 1
mul0 193
law 24644
add0 24637
law 24646
subst 24643 24637 0 24645 24647
mp 24639 24640 24648
intro 24649
mp 24632 23165 24650
intro 24651
mp 24635 24636 24652
intro 24653
mp 24626 24627 24654
+ 600 5
= 24656 329
imp 24657 89
all 24658
imp 24659 89
imp 24660 89
imp 12697 24661
imp 24662 89
imp 24663 89
all 24664
imp 24665 89
mp 728 3377 3377
intro 24667
intro 24668
mp 730 3377 24669
intro 24670
dne 24671
+ 21794 5
= 24673 420
imp 24674 89
all 24675
imp 24676 89
imp 24677 89
imp 12712 24678
imp 24679 89
imp 24680 89
all 24681
imp 24682 89
= 6 329
imp 24684 89
= 16600 420
imp 24686 89
all 24687
imp 24688 89
+ 600 168
= 24690 329
imp 24691 89
all 24692
imp 24693 89
imp 24694 89
imp 24689 24695
imp 24696 89
spec 24681 6 3377
imp 6987 89
= 1265 5
imp 24700 89
all 24701
imp 24702 89
imp 24699 24703
imp 11652 24704
spec 210 6 3377
spec 24705 329 24706
mp 17925 24707 3377
mp 24685 24708 3377
mp 24689 3377 24709
+ 616 6
= 24711 168
spec 24692 1 3377
+ 421 168
= 24714 1
s 629
+ 421 17
s 24717
= 24718 193
refl 24716
law 24720
subst 24719 629 17 3377 24721
addS 616 5
law 24723
subst 24715 24716 168 24722 24724
mp 24712 24713 24725
intro 24726
mp 24694 24710 24727
intro 24728
mp 24697 24698 24729
intro 24730
mp 24683 3377 24731
intro 24732
+ 600 0
= 24734 329
imp 24735 89
all 24736
imp 24737 89
imp 24738 89
imp 12315 24739
imp 24740 89
spec 24681 0 3377
spec 483 112 3377
mp 12315 3377 24743
* 329 193
+ 24745 0
= 24746 168
spec 24736 193 3377
* 420 6
+ 24749 0
= 24750 1
+ 616 329
+ 421 420
= 24753 1
+ 64 1
+ 64 168
= 24755 24756
= 1 420
subst 23223 6 329 3377 7254
subst 24758 329 6 24759 11753
+ 58 6
refl 24761
law 24762
subst 24757 6 329 24760 24763
subst 24754 24711 168 24725 24764
mulS 329 1
law 24766
add0 24745
law 24768
subst 24751 24745 24752 24767 24769
subst 24751 24752 168 24765 24770
mp 24747 24748 24771
intro 24772
mp 24738 24744 24773
intro 24774
mp 24741 24742 24775
intro 24776
mp 24683 3377 24777
intro 24778
mp 24685 24733 24779
intro 24780
dne 24781
mp 24683 3377 24782
intro 24783
gen 24784
mp 727 24672 24785
intro 24786
dne 24787
intro 24788
mp 628 3377 3377
intro 24790
intro 24791
mp 730 3377 24792
intro 24793
dne 24794
mp 628 24789 24795
mp 24666 3377 24796
intro 24797
gen 24798
mp 733 3377 24799
intro 24800
dne 24801
intro 24802
gen 24803
mp 24616 24655 24804
gen 24805
mp 736 24604 24806
intro 24807
= 17 51
= 563 16561
imp 24810 89
all 24811
imp 24812 89
+ 16566 127
= 112 24814
imp 24815 89
all 24816
imp 24817 89
imp 24818 89
imp 24813 24819
imp 24820 89
imp 16574 6247
imp 24821 24822
= 169 16525
imp 24824 89
all 24825
imp 24826 89
+ 16530 17
= 127 24828
imp 24829 89
all 24830
imp 24831 89
imp 24832 89
imp 24827 24833
imp 24834 89
= 7 16525
imp 24836 89
all 24837
imp 24838 89
+ 16530 5
= 127 24840
imp 24841 89
all 24842
imp 24843 89
imp 24844 89
imp 24839 24845
imp 24846 89
imp 24847 104
imp 24835 24848
all 24849
= 395 664
imp 24851 89
all 24852
imp 24853 89
imp 24854 89
imp 662 24855
imp 24856 89
= 395 676
imp 24858 89
all 24859
imp 24860 89
imp 24861 89
imp 675 24862
imp 24863 89
imp 24864 104
imp 24857 24865
all 24866
all 24867
all 24868
spec 689 5 3377
spec 24869 1 24870
spec 687 0 24871
spec 24850 17 24872
spec 24823 51 24873
mp 342 24874 3377
mp 232 24875 3377
intro 24876
mp 342 3377 3377
intro 24878
intro 24879
mp 710 3377 24880
intro 24881
dne 24882
mp 342 24877 24883
intro 24884
mp 709 3377 3377
intro 24886
intro 24887
mp 710 3377 24888
intro 24889
dne 24890
mp 709 24885 24891
intro 24892
mp 711 3377 3377
intro 24894
intro 24895
mp 713 3377 24896
intro 24897
dne 24898
mp 711 24893 24899
intro 24900
mp 713 3377 17187
intro 24902
dne 24903
mp 232 24901 24904
intro 24905
mp 714 24906 3377
mp 24809 3377 24907
intro 24908
gen 24909
mp 716 3377 24910
intro 24911
dne 24912
mp 6597 3377 24913
intro 24914
gen 24915
mp 719 3377 24916
intro 24917
dne 24918
intro 24919
gen 24920
gen 24921
mp 724 24808 24922
intro 24923
+ 1032 17
= 24925 252
imp 24926 89
all 24927
imp 24928 89
imp 24929 89
imp 662 24930
imp 24931 89
+ 18773 112
= 24933 395
imp 24934 89
all 24935
imp 24936 89
imp 24937 89
imp 18633 24938
imp 24939 89
= 7 18020
imp 24941 89
all 24942
imp 24943 89
+ 18773 5
= 24945 395
imp 24946 89
all 24947
imp 24948 89
imp 24949 89
imp 24944 24950
imp 24951 89
imp 24952 1934
imp 24940 24953
+ 18785 17
= 24955 309
imp 24956 89
all 24957
imp 24958 89
imp 24959 89
imp 18055 24960
imp 24961 89
= 7 18051
imp 24963 89
all 24964
imp 24965 89
+ 18785 5
= 24967 309
imp 24968 89
all 24969
imp 24970 89
imp 24971 89
imp 24966 24972
imp 24973 89
imp 24974 104
imp 24962 24975
all 24976
= 617 400
imp 24978 89
all 24979
imp 24980 89
imp 24981 89
imp 615 24982
imp 24983 89
= 629 400
imp 24985 89
all 24986
imp 24987 89
imp 24988 89
imp 628 24989
imp 24990 89
imp 24991 104
imp 24984 24992
all 24993
all 24994
spec 641 127 3377
spec 24995 237 24996
spec 24977 5 24997
spec 24954 1 24998
+ 18025 5
= 395 25000
imp 25001 89
all 25002
imp 25003 89
imp 25004 89
imp 24944 25005
imp 25006 89
imp 25007 24952
+ 18807 5
= 25009 309
imp 25010 89
all 25011
imp 25012 89
imp 25013 89
imp 1075 25014
imp 25015 89
imp 1084 25016
all 25017
= 400 244
imp 25019 89
all 25020
imp 25021 89
imp 25022 89
imp 242 25023
imp 25024 89
= 644 400
imp 25026 89
all 25027
imp 25028 89
imp 25029 89
imp 242 25030
imp 25031 89
imp 25025 25032
all 25033
all 25034
spec 655 127 3377
spec 25035 112 25036
spec 25018 17 25037
spec 25008 5 25038
mp 671 25039 3377
mp 24932 24999 25040
spec 25008 1 25038
mp 683 25042 3377
mp 24515 25041 25043
intro 25044
intro 25045
gen 25046
gen 25047
gen 25048
gen 25049
gen 25050
mp 690 24924 25051
intro 25052
mp 250 3377 24565
intro 25054
dne 25055
mp 242 3377 25056
spec 24927 1 3377
= 24577 1
subst 25059 244 127 18577 24584
mp 645 25058 25060
intro 25061
mp 24929 3377 25062
intro 25063
gen 25064
mp 247 18570 25065
intro 25066
dne 25067
mp 648 25057 25068
intro 25069
intro 25070
gen 25071
gen 25072
gen 25073
gen 25074
mp 656 25053 25075
intro 25076
imp 602 89
all 25078
= 598 24717
= 2801 3673
imp 25081 10806
spec 12472 17 12473
spec 25082 421 25083
+ 22253 127
= 25085 1
+ 21794 112
+ 22253 112
= 25087 25088
= 330 531
imp 25090 89
all 25091
imp 25092 89
= 563 748
imp 25094 89
all 25095
imp 25096 89
+ 532 112
= 25098 395
+ 21794 127
= 25100 395
imp 25101 204
imp 25099 25102
imp 25097 25103
= 1384 2093
imp 25105 89
all 25106
imp 25107 89
+ 1567 127
= 25109 309
* 748 1
+ 25111 252
= 25112 309
imp 25113 204
imp 25110 25114
imp 25108 25115
all 25116
= 2383 2095
imp 25118 89
all 25119
imp 25120 89
+ 2723 252
= 25122 400
* 2093 1
+ 25124 17
= 25125 400
imp 25126 204
imp 25123 25127
imp 25121 25128
all 25129
all 25130
= 563 2900
imp 25132 89
all 25133
imp 25134 89
+ 2096 112
= 25136 511
* 2095 1
+ 25138 17
= 25139 511
imp 25140 204
imp 25137 25141
imp 25135 25142
all 25143
all 25144
all 25145
all 12403
spec 610 252 3377
spec 25147 127 25148
spec 25146 17 25149
spec 25131 112 25150
spec 25117 1 25151
spec 25104 5 25152
mp 25093 25153 3377
mp 602 25154 3377
mp 599 25155 3377
mp 108 13289 25156
= 1384 748
imp 25158 89
all 25159
imp 25160 89
= 25085 395
= 25087 395
imp 25163 451
imp 25162 25164
imp 25161 25165
= 2383 2093
imp 25167 89
all 25168
imp 25169 89
+ 1567 252
= 25171 309
+ 25111 127
= 25173 309
imp 25174 204
imp 25172 25175
imp 25170 25176
all 25177
= 2094 2095
imp 25179 89
all 25180
imp 25181 89
+ 2723 395
= 25183 400
imp 25184 25127
imp 25182 25185
all 25186
all 25187
spec 25146 112 25149
spec 25188 17 25189
spec 25178 5 25190
spec 25166 1 25191
mp 597 25192 3377
mp 599 25193 3377
mp 602 25194 3377
mp 204 25157 25195
subst 1441 5 1 25196 6390
subst 3711 1 5 25197 3720
refl 24717
law 25199
subst 25089 5 1 25198 25200
= 1 25098
refl 601
law 25203
subst 25202 601 252 3377 25204
subst 4719 601 24717 25201 25205
subst 25086 252 24717 25206 3377
mp 25080 25084 25207
mp 10786 3377 25208
intro 25209
gen 25210
mp 25079 3377 25211
intro 25212
dne 25213
mp 37 3377 25214
intro 25215
gen 25216
mp 620 3377 25217
intro 25218
dne 25219
intro 25220
mp 633 3377 3377
intro 25222
intro 25223
mp 635 3377 25224
intro 25225
dne 25226
mp 633 25221 25227
intro 25228
mp 635 3377 24792
intro 25230
dne 25231
mp 628 25229 25232
intro 25233
mp 636 25234 3377
intro 25235
mp 621 3377 3377
intro 25237
intro 25238
mp 623 3377 25239
intro 25240
dne 25241
mp 621 25236 25242
intro 25243
intro 12728
intro 25245
mp 623 3377 25246
intro 25247
dne 25248
mp 615 25244 25249
intro 25250
mp 624 25251 3377
intro 25252
intro 25253
gen 25254
gen 25255
gen 25256
gen 25257
mp 642 25077 25258
intro 25259
s 25085
+ 25261 1
= 25262 25085
imp 25263 89
all 25264
imp 25265 89
spec 181 598 3377
+ 25098 1
= 25268 25085
imp 25269 89
all 25270
imp 25271 89
= 25262 25098
imp 25273 89
all 25274
imp 25275 89
+ 24393 252
s 25277
+ 25278 1
+ 23926 127
= 25279 25280
imp 25281 89
all 25282
imp 25283 89
+ 25280 1
= 25285 5
imp 25286 89
all 25287
imp 25288 89
= 25279 5
imp 25290 89
all 25291
imp 25292 89
imp 25289 25293
imp 25284 25294
* 2093 127
+ 25296 395
s 25297
+ 25298 1
= 25299 17
imp 25300 89
all 25301
imp 25302 89
= 25299 5
imp 25304 89
all 25305
imp 25306 89
imp 108 25307
imp 25303 25308
all 25309
s 598
spec 125 25311 3377
spec 25310 601 25312
spec 25295 598 25313
+ 22253 531
+ 25315 1
= 25316 25098
imp 25317 89
all 25318
imp 25319 89
= 25262 25315
imp 25321 89
all 25322
imp 25323 89
+ 24393 748
= 25279 25325
imp 25326 89
all 25327
imp 25328 89
+ 25325 1
= 25330 5
imp 25331 89
all 25332
imp 25333 89
imp 25334 25293
imp 25329 25335
spec 25310 24753 25312
spec 25336 601 25337
+ 22253 420
+ 25339 1
= 25340 25315
imp 25341 89
all 25342
imp 25343 89
= 25262 25339
imp 25345 89
all 25346
imp 25347 89
+ 24393 531
= 25279 25349
imp 25350 89
all 25351
imp 25352 89
+ 25349 1
= 25354 5
imp 25355 89
all 25356
imp 25357 89
imp 25358 25293
imp 25353 25359
+ 421 329
spec 25310 25361 25312
spec 25360 24753 25362
= 25311 25361
= 25261 1
imp 25365 25293
spec 110 25311 3377
spec 25366 25361 25367
= 1 25339
addS 421 112
law 25370
refl 25361
law 25372
subst 25369 25361 25311 25371 25373
mp 25364 25368 25374
mp 25348 25363 25375
+ 22253 1
= 25377 22253
imp 25378 89
all 25379
imp 25380 89
+ 24393 1
= 25382 24393
imp 25383 89
all 25384
imp 25385 89
+ 24393 5
= 25354 25387
imp 25388 89
all 25389
imp 25390 89
imp 11588 25391
imp 25386 25392
+ 25296 1
= 25394 25296
imp 25395 89
all 25396
imp 25397 89
+ 25296 17
+ 25399 1
+ 25296 5
= 25400 25401
imp 25402 89
all 25403
imp 25404 89
imp 108 25405
imp 25398 25406
all 25407
+ 17049 1
= 25409 112
imp 25410 89
all 25411
imp 25412 89
+ 17049 17
+ 25414 1
= 25415 135
imp 25416 89
all 25417
imp 25418 89
imp 108 25419
imp 25413 25420
all 25421
all 25422
spec 144 421 3377
spec 25423 421 25424
spec 25408 329 25425
spec 25393 420 25426
spec 92 421 3377
mp 25381 25427 25428
mp 597 25429 3377
mp 25344 25376 25430
mp 25324 25338 25431
+ 532 1
= 25433 25098
imp 25434 89
all 25435
imp 25436 89
= 25316 532
imp 25438 89
all 25439
imp 25440 89
= 25330 23926
imp 25442 89
all 25443
imp 25444 89
= 23927 5
imp 25446 89
all 25447
imp 25448 89
imp 25449 25334
imp 25445 25450
+ 25296 2093
+ 25452 1
= 25453 17
imp 25454 89
all 25455
imp 25456 89
= 25453 5
imp 25458 89
all 25459
imp 25460 89
imp 108 25461
imp 25457 25462
all 25463
spec 125 24753 3377
spec 25464 600 25465
spec 25451 601 25466
* 531 168
+ 25468 1
= 25469 532
imp 25470 89
all 25471
imp 25472 89
= 25316 25468
imp 25474 89
all 25475
imp 25476 89
* 748 329
= 25330 25478
imp 25479 89
all 25480
imp 25481 89
+ 25478 1
= 25483 5
imp 25484 89
all 25485
imp 25486 89
imp 25487 25334
imp 25482 25488
spec 25464 24749 25465
spec 25489 600 25490
= 24753 24749
= 25315 1
imp 25493 25334
spec 110 24753 3377
spec 25494 24749 25495
= 1 25468
mulS 420 5
law 25498
refl 24749
law 25500
subst 25497 24749 24753 25499 25501
mp 25492 25496 25502
mp 25477 25491 25503
= 25483 1567
imp 25505 89
all 25506
imp 25507 89
imp 11652 25508
imp 24392 25509
= 2094 2093
imp 25511 89
all 25512
imp 25513 89
= 23936 2723
imp 25515 89
all 25516
imp 25517 89
imp 108 25518
imp 25514 25519
all 25520
= 2229 112
imp 25522 89
all 25523
imp 25524 89
* 2095 17
+ 25526 1
= 25527 148
imp 25528 89
all 25529
imp 25530 89
imp 108 25531
imp 25525 25532
all 25533
all 25534
spec 157 420 3377
spec 25535 420 25536
spec 25521 6 25537
spec 25510 1 25538
mp 24388 25539 24426
mp 186 25540 3377
mp 25473 25504 25541
mp 25441 25467 25542
= 601 601
spec 25435 17 3377
mp 25544 25545 25204
intro 25546
mp 25437 25543 25547
mp 25320 25432 25548
mp 25276 25314 25549
= 601 598
= 25098 1
imp 25552 25289
spec 110 601 3377
spec 25553 598 25554
= 1 25085
refl 598
law 25557
subst 25556 598 252 3377 25558
subst 25552 252 598 25559 3377
mp 25551 25555 25560
mp 25272 25550 25561
mp 25266 25267 25562
intro 25563
mp 186 25564 11665
intro 25565
dne 25566
intro 25567
intro 25568
intro 25569
gen 25570
gen 25571
gen 25572
gen 25573
gen 25574
gen 25575
mp 611 25260 25576
intro 25577
imp 3690 1253
imp 1618 25579
spec 6051 112 6052
spec 25580 51 25581
mp 495 25582 3377
mp 503 25583 3377
mp 1342 6046 25584
intro 25585
dne 25586
intro 25587
mp 504 3377 25588
= 113 0
imp 25590 89
all 25591
imp 25592 89
spec 13109 0 13110
mp 499 25594 3377
spec 6248 0 6249
mp 505 25596 3377
mp 25593 25595 25597
mp 1302 15738 25598
intro 25599
dne 25600
intro 25601
mp 506 3377 25602
spec 574 1 3377
mp 456 17981 3377
intro 25605
mp 459 16305 25606
intro 25607
mp 462 25604 25608
intro 25609
intro 25610
intro 25611
mp 578 25603 25612
intro 25613
mp 581 25589 25614
intro 25615
intro 25616
intro 25617
intro 25618
intro 25619
intro 25620
gen 25621
gen 25622
gen 25623
gen 25624
mp 593 25578 25625
intro 25626
mp 186 3377 11665
intro 25628
dne 25629
intro 25630
gen 25631
gen 25632
mp 491 25627 25633
intro 25634
imp 3711 89
spec 209 5 20945
mp 204 25637 15383
spec 23353 1 23354
subst 3711 1 5 3377 3720
mp 104 25639 25640
mp 108 3377 25641
intro 25642
mp 25636 25638 25643
intro 25644
gen 25645
gen 25646
mp 487 25635 25647
intro 25648
gen 7977
mp 484 25649 25650
intro 25651
mp 470 3377 3377
intro 25653
intro 25654
mp 472 3377 25655
intro 25656
dne 25657
mp 467 3377 3377
intro 25659
intro 25660
mp 469 25658 25661
intro 25662
dne 25663
mp 383 25664 3377
mp 387 25665 3377
intro 25666
intro 25667
intro 25668
gen 25669
gen 25670
gen 25671
mp 479 25652 25672
intro 25673
imp 709 276
imp 25675 89
imp 25676 89
imp 232 25677
imp 25678 89
imp 25679 89
all 25680
imp 25681 89
imp 25682 89
all 25683
imp 25684 89
= 7 4838
imp 25686 89
all 25687
imp 25688 89
imp 25689 89
imp 308 25690
imp 25691 89
imp 25692 89
imp 25685 25693
imp 25694 89
spec 366 51 3377
spec 287 5 3377
mp 25685 3377 25697
= 1 4838
refl 218
law 25700
subst 25699 218 5 4844 25701
subst 186 5 218 25702 3377
mp 25689 17884 25703
intro 25704
mp 25692 25698 25705
intro 25706
mp 25695 25696 25707
intro 25708
intro 25709
intro 25710
mp 370 13268 25711
intro 25712
mp 373 15715 25713
intro 25714
intro 25715
gen 25716
gen 25717
mp 379 25674 25718
intro 25719
= 51 225
imp 25721 89
all 25722
imp 25723 89
imp 25724 89
imp 223 25725
imp 25726 89
= 51 244
imp 25728 89
all 25729
imp 25730 89
imp 25731 89
imp 242 25732
imp 25733 89
s 452
+ 25735 1
= 25736 258
imp 25737 89
all 25738
imp 25739 89
+ 263 452
= 51 25741
imp 25742 89
all 25743
imp 25744 89
imp 25745 89
imp 25740 25746
imp 25747 89
imp 25734 25748
imp 236 25749
all 25750
all 25751
imp 25727 89
imp 25752 25753
imp 25754 89
imp 25755 89
imp 25727 25756
imp 25757 89
imp 25758 89
all 25759
imp 25760 89
spec 285 51 3377
s 7616
= 217 25763
imp 25764 89
all 25765
imp 25766 89
* 1 25763
+ 25768 51
= 51 25769
imp 25770 89
all 25771
imp 25772 89
imp 25773 89
imp 25767 25774
imp 25775 89
* 168 51
s 25777
= 7 25778
imp 25779 89
all 25780
imp 25781 89
* 1 25778
+ 25783 5
= 51 25784
imp 25785 89
all 25786
imp 25787 89
imp 25788 89
imp 25782 25789
imp 25790 89
+ 23784 1
* 256 51
s 25793
= 25792 25794
imp 25795 89
all 25796
imp 25797 89
* 1 25794
+ 25799 355
= 51 25800
imp 25801 89
all 25802
imp 25803 89
imp 25804 89
imp 25798 25805
imp 25806 89
imp 25791 25807
imp 236 25808
all 25809
all 25810
imp 25776 89
imp 25811 25812
imp 25813 89
imp 25814 89
imp 25776 25815
imp 25816 89
spec 25759 51 3377
+ 216 0
= 25819 25763
spec 25765 0 3377
= 25819 1
= 1 25763
= 25763 1
= 25763 193
refl 25763
law 25826
subst 25825 7616 51 7621 25827
subst 25824 216 4833 4883 25828
subst 25823 25763 4833 25829 25827
+ 4833 0
add0 4833
law 25832
= 25819 3843
refl 25819
law 25835
subst 25834 216 4833 4883 25836
subst 25822 25831 4833 25833 25837
subst 25822 4833 25763 25830 25838
mp 25820 25821 25839
intro 25840
mp 25767 3377 25841
* 0 25763
+ 25843 51
= 51 25844
spec 25771 0 3377
= 1 25844
= 25844 1
= 25844 2501
= 25843 1
* 0 4833
spec 49 4833 3377
= 25843 48
refl 25843
law 25854
subst 25853 25763 4833 25829 25855
subst 25850 25851 0 25852 25856
refl 25844
law 25858
subst 25849 25843 0 25857 25859
subst 25848 6517 51 6519 25860
subst 25847 25844 51 25861 25859
mp 25845 25846 25862
intro 25863
mp 25773 25842 25864
intro 25865
mp 25776 3377 25866
mp 25811 3377 17976
mp 25776 25868 25866
intro 25869
mp 25814 25867 25870
intro 25871
mp 25817 25818 25872
intro 25873
mp 25761 25762 25874
intro 25875
gen 25876
mp 288 25720 25877
intro 25878
spec 13012 1 13013
spec 20731 5 25880
spec 16873 1 16874
mp 108 25882 3377
mp 187 25883 3377
mp 186 25881 25884
mp 204 25885 3377
mp 12998 12999 25886
intro 25887
dne 25888
intro 25889
intro 25890
gen 25891
gen 25892
mp 215 25879 25893
intro 25894
spec 838 1 3377
+ 420 5
= 25897 1
= 1 133
refl 135
law 25900
subst 25899 135 17 3377 25901
subst 1876 17 135 25902 7007
= 25897 128
+ 51 3673
+ 112 193
+ 127 6
= 1 25907
= 25907 1
+ 127 4857
= 25910 1
+ 51 11805
= 25912 304
spec 19561 1 19562
refl 14848
law 25915
subst 25913 113 3673 25914 25916
spec 4124 1 4130
subst 25911 14848 25905 25917 25918
= 25907 128
refl 25906
law 25921
subst 25920 193 304 7067 25922
subst 25909 14847 25905 25919 25923
subst 25908 25906 25905 25924 25922
+ 14796 1
+ 14845 5
= 25927 1
+ 14845 1
= 25929 4123
spec 7029 112 7030
spec 25930 1 25931
subst 25928 14848 25905 25917 25932
= 25897 13
refl 330
law 25935
subst 25934 329 14796 20139 25936
subst 25898 25926 25905 25933 25937
subst 25898 25905 25906 25925 25938
subst 25904 193 5 12677 25939
subst 25898 135 17 25903 25940
mp 1691 25896 25941
intro 25942
mp 840 3377 25943
intro 25944
gen 25945
mp 196 15605 25946
intro 25947
dne 25948
mp 1694 3377 25949
intro 25950
= 112 113
subst 25952 0 1 10398 14575
subst 6247 25 5 3377 25953
mp 37 3377 25954
intro 25955
dne 25956
mp 1694 3377 25957
intro 25958
mp 192 25951 25959
intro 25960
dne 25961
mp 1694 3377 25962
intro 25963
gen 25964
mp 107 3377 25965
intro 25966
dne 25967
intro 25968
intro 25969
gen 25970
gen 25971
mp 211 25895 25972
intro 25973
= 8 168
imp 25975 89
all 25976
imp 25977 89
imp 488 25978
all 25979
imp 206 25980
all 25981
imp 97 89
imp 25983 1306
all 25984
ind 206
mp 97 3377 7976
intro 25987
dne 25988
intro 25989
gen 25990
mp 25985 25986 25991
= 25 329
imp 25993 89
all 25994
imp 25995 89
spec 174 17 13119
spec 10331 1 3377
imp 1117 12337
spec 175 17 3377
spec 25999 1 26000
mp 121 26001 3377
subst 1698 193 5 12677 26002
mp 1694 3377 26003
intro 26004
mp 912 25998 26005
mp 451 25997 26006
subst 15894 193 5 12677 26007
mp 25996 3377 26008
intro 26009
gen 26010
mp 196 15605 26011
intro 26012
dne 26013
mp 25978 3377 26014
intro 26015
spec 97 6 3377
subst 1263 0 1 10398 26017
mp 25978 3377 26018
intro 26019
mp 192 26016 26020
intro 26021
dne 26022
intro 26023
gen 26024
intro 26025
gen 26026
mp 25982 25992 26027
mp 207 25974 26028
intro 26029
imp 13194 89
imp 4202 89
all 26032
imp 26033 89
imp 26031 26034
imp 198 26035
all 26036
imp 297 89
imp 13260 89
all 26039
imp 26040 89
imp 26038 26041
ind 198
mp 297 3377 6188
intro 26044
dne 26045
intro 26046
mp 26042 26043 26047
= 193 193
spec 26032 1 3377
mp 26049 26050 4507
intro 26051
intro 26052
intro 26053
gen 26054
mp 26037 26048 26055
mp 199 26030 26056
intro 26057
mp 186 25881 3377
spec 110 1 3377
spec 109 5 26060
subst 1441 5 1 3377 6390
mp 3711 26061 26062
mp 204 26059 26063
mp 12998 12999 26064
intro 26065
intro 26066
gen 26067
gen 26068
mp 190 26058 26069
intro 26070
nz 1
law 26072
+ 5 193
= 26074 3855
+ 1 6
= 26076 3843
imp 26077 1254
+ 1 168
= 26079 13
= 168 5
imp 26080 26081
all 26082
spec 46 193 3377
spec 26083 0 26084
spec 26078 5 26085
+ 17 6
= 26087 1
= 1 11863
refl 3855
law 26090
subst 26089 3855 5 11867 26091
subst 21644 5 3855 26092 3377
+ 17 4857
= 26094 1
+ 17 304
= 26096 21653
spec 19415 51 19416
spec 26097 1 26098
subst 26095 7027 21641 21651 26099
= 26087 25
refl 26074
law 26102
subst 26101 193 304 7067 26103
subst 26088 20592 21641 26100 26104
subst 26088 21641 7 21663 26105
subst 26088 7 3855 26093 26106
mp 26075 26086 26107
mp 13194 26073 26108
mp 89 3377 26109
intro 26110
gen 26111
mp 179 3377 26112
intro 26113
dne 26114
intro 26115
gen 26116
mp 182 26071 26117
intro 26118
spec 12359 1 3377
= 11952 193
subst 3681 25 5 3377 3698
subst 1441 5 25 26122 6390
= 11952 1
+ 51 42
s 25
= 1 11953
= 11953 1
+ 42 51
+ 12861 51
= 26130 1
+ 1 11838
spec 20593 17 20595
+ 1 8031
+ 5 14822
= 26135 8
refl 26134
law 26137
subst 26136 8031 11838 14821 26138
= 12862 19413
spec 22 17 19135
spec 26140 51 26141
subst 26131 26134 26132 26139 26142
subst 26131 26132 26125 26133 26143
s 42
= 1 26130
+ 42 0
s 26147
+ 12861 0
s 26149
= 26150 193
add0 42
law 26152
refl 26148
law 26154
subst 26151 26147 42 26153 26155
addS 42 0
law 26157
subst 26131 26148 26145 26156 26158
refl 26129
law 26160
subst 26146 26129 26145 26159 26161
= 11953 193
refl 26126
law 26164
subst 26163 25 42 12922 26165
subst 26128 26145 26129 26162 26166
subst 26128 26129 26125 26144 26167
subst 26127 26126 26125 26168 26165
+ 14796 5
= 26170 1
+ 51 135
= 26172 304
refl 21653
law 26174
subst 26173 25 42 12922 26175
= 25926 14848
spec 7029 17 7030
spec 26177 1 26178
subst 26171 21653 26125 26176 26179
= 11952 13
refl 169
law 26182
subst 26181 168 11838 14836 26183
subst 26124 21652 26125 26180 26184
subst 26124 26125 26126 26169 26185
subst 26121 25 5 26123 26186
mp 170 26120 26187
intro 26188
mp 12361 3377 26189
intro 26190
gen 26191
mp 107 3377 26192
intro 26193
dne 26194
intro 26195
gen 26196
gen 26197
mp 176 26119 26198
intro 26199
spec 130 1 3377
+ 113 5
= 26202 18
= 14868 113
= 11805 112
imp 26204 26205
= 17448 8
= 3823 5
imp 26207 26208
all 26209
spec 40 113 3377
spec 26210 17 26211
spec 26206 5 26212
+ 11805 17
= 26214 1
+ 1 12861
+ 133 5
= 1 26217
= 26217 1
+ 12884 5
= 26220 1
+ 5 3673
spec 32 112 19431
+ 17 11805
= 26224 25
refl 19413
law 26226
subst 26225 113 3673 25914 26227
+ 17 128
= 12885 26229
spec 4808 112 4809
spec 26230 1 26231
subst 26221 19413 26222 26228 26232
subst 26221 26222 26216 26223 26233
= 26217 13
spec 19561 5 19562
refl 159
law 26237
subst 26235 135 12861 26236 26238
subst 26219 12862 26216 26234 26239
subst 26218 159 26216 26240 26238
+ 3673 5
+ 5 127
+ 26243 17
= 26244 1
+ 1 135
+ 5 133
= 26247 8
refl 26246
law 26249
subst 26248 135 12861 26236 26250
+ 26243 1
= 26252 14851
spec 22 112 19135
spec 26253 5 26254
subst 26245 26246 26216 26251 26255
= 26214 42
refl 26202
law 26258
subst 26257 113 3673 25914 26259
subst 26215 26242 26216 26256 26260
subst 26215 26216 159 26241 26261
subst 26215 159 18 3377 26262
mp 26203 26213 26263
mp 114 26201 26264
intro 26265
mp 132 3377 26266
intro 26267
gen 26268
mp 162 3377 26269
intro 26270
dne 26271
intro 26272
gen 26273
gen 26274
gen 26275
mp 167 26200 26276
intro 26277
= 2424 146
imp 26279 89
all 26280
imp 26281 89
= 2290 1521
imp 26283 89
all 26284
imp 26285 89
+ 355 5698
+ 1521 26287
= 26288 146
spec 26284 26287 3377
+ 16398 64
+ 2289 26291
= 26292 798
= 1 2757
refl 1037
law 26295
subst 26294 1037 127 3377 26296
subst 3940 127 1037 26297 12480
* 2757 5
+ 16398 26299
+ 2289 26300
* 2757 1
= 26301 26302
= 1 11805
refl 113
law 26305
subst 26304 113 17 3377 26306
subst 1876 17 113 26307 7007
= 26301 1
+ 355 1219
+ 12533 26310
+ 64 26311
* 1037 113
* 2757 11805
= 1 26314
= 26314 1
+ 5 252
* 26317 3673
+ 17 395
* 26319 26243
= 26320 1
+ 64 355
+ 12533 1219
+ 26322 26323
+ 1307 16398
+ 691 6718
+ 26325 26326
= 26327 1
+ 355 26323
+ 64 26329
+ 16398 26326
+ 1307 26331
= 26332 11736
+ 16398 13623
+ 691 21099
= 26334 26335
spec 22073 12533 22074
spec 26336 1219 26337
refl 26330
law 26339
subst 26333 26329 26311 26338 26340
+ 26325 1
+ 1307 21099
= 26342 26343
spec 19924 355 19925
spec 26344 26323 26345
subst 26328 26330 26312 26341 26346
* 5 3673
* 252 3673
+ 26348 26349
* 17 26243
* 395 26243
+ 26351 26352
= 26353 1
+ 26322 26349
+ 26325 26352
= 26356 26342
= 26352 1
+ 4019 1521
+ 9393 2289
= 26360 1
+ 12533 1521
+ 691 2289
= 26363 13623
spec 19638 112 19639
refl 26362
law 26366
subst 26364 1521 1219 26365 26367
+ 1 2289
= 26360 26369
refl 26359
law 26371
subst 26370 4019 12533 19640 26372
subst 26361 26362 26323 26368 26373
* 395 8
+ 9393 4020
= 26375 26376
* 309 8
+ 9847 22217
= 26378 26379
all 26380
spec 74 252 3377
spec 26381 1 26382
spec 26377 112 26383
subst 26358 26359 26323 26374 26384
refl 26355
law 26386
subst 26357 26349 26323 26385 26387
+ 1 26352
= 26353 26389
= 26351 1
+ 59 355
+ 69 16398
= 26393 21910
refl 26392
law 26395
subst 26394 59 64 21151 26396
spec 5017 1 5018
spec 72 112 26398
subst 26391 26392 26322 26397 26399
refl 26350
law 26401
subst 26390 26348 26322 26400 26402
subst 26354 26355 26324 26388 26403
* 26319 1
+ 70 4020
= 26405 26406
spec 5032 252 5033
spec 26407 3673 26408
subst 26321 26350 26324 26404 26409
subst 26321 26324 26312 26347 26410
* 26317 113
* 26319 11805
= 26413 26405
refl 26412
law 26415
subst 26414 113 3673 25914 26416
* 1 11805
= 26314 26418
spec 19282 5 19283
refl 26313
law 26421
subst 26419 1037 26317 26420 26422
subst 26316 26412 26318 26417 26423
subst 26316 26318 26312 26411 26424
subst 26315 26313 26312 26425 26422
+ 12533 355
+ 64 26427
+ 1219 26428
+ 691 16398
+ 1307 26430
+ 6718 26431
= 26432 1
+ 1219 26427
+ 64 26434
+ 6718 26430
+ 1307 26436
= 26437 11736
= 26436 1
+ 1219 355
+ 12533 26440
+ 6718 16398
+ 691 26442
= 26443 13623
+ 6718 1
+ 1 6718
= 26445 26446
spec 15 1219 3377
spec 26447 355 26448
refl 26441
law 26450
subst 26444 26440 26310 26449 26451
+ 6718 13623
+ 691 26445
= 26453 26454
+ 16333 8
+ 16333 1
+ 5 26457
= 26456 26458
all 26459
spec 34 1219 3377
spec 26460 12533 26461
spec 26455 355 26462
subst 26439 26441 26311 26452 26463
refl 26435
law 26465
subst 26438 26434 26311 26464 26466
+ 6718 11736
+ 1307 26445
= 26468 26469
spec 26460 64 26461
spec 26470 26427 26471
subst 26433 26435 26312 26467 26472
* 1037 1
+ 355 26474
+ 1219 26475
+ 6718 26300
= 26477 26445
= 26300 1
+ 64 12533
+ 355 26480
+ 1307 691
+ 16398 26482
= 26483 1
+ 355 12533
+ 64 26485
+ 16398 691
+ 1307 26487
= 26488 11736
spec 21911 12533 21912
refl 26486
law 26491
subst 26489 26485 26427 26490 26492
+ 16398 11736
= 26494 26343
spec 22073 64 22074
spec 26495 12533 26496
subst 26484 26486 26428 26493 26497
= 26300 21099
= 26299 1
* 26317 1
* 26319 5
= 26502 1
+ 59 4019
+ 69 9393
= 26505 1
+ 64 4019
+ 1307 9393
= 26508 11736
refl 26507
law 26510
subst 26509 4019 12533 19640 26511
= 26505 19644
refl 26504
law 26514
subst 26513 59 64 21151 26515
subst 26506 26507 26480 26512 26516
spec 26407 1 26408
subst 26503 26504 26480 26517 26518
= 26299 64
refl 26474
law 26521
subst 26520 1037 26317 26420 26522
subst 26500 26501 26480 26519 26523
refl 26475
law 26525
subst 26499 26474 26480 26524 26526
subst 26479 26481 26428 26498 26527
refl 26476
law 26529
subst 26478 26475 26428 26528 26530
+ 1 26300
= 26301 26532
+ 1521 26475
refl 26534
law 26535
subst 26533 1521 1219 26365 26536
subst 26309 26476 26429 26531 26537
subst 26309 26429 26312 26473 26538
subst 26309 26312 26313 26426 26539
subst 26303 113 17 26308 26540
subst 26293 1037 127 26298 26541
mp 26289 26290 26542
intro 26543
mp 26286 3377 26544
intro 26545
gen 26546
mp 116 3377 26547
intro 26548
dne 26549
mp 26282 3377 26550
intro 26551
gen 26552
mp 131 3377 26553
intro 26554
dne 26555
intro 26556
intro 26557
gen 26558
gen 26559
gen 26560
gen 26561
mp 158 26278 26562
intro 26563
= 12936 133
imp 26565 89
all 26566
imp 26567 89
+ 1524 1
= 26569 11921
imp 26570 89
all 26571
imp 26572 89
+ 11921 8
= 26574 133
spec 26571 8 3377
+ 1524 18
= 26577 3673
+ 2757 1
= 26577 26579
= 26577 1
+ 5 12901
+ 1 26582
+ 1037 113
+ 2757 11805
= 1 26585
= 26585 1
+ 26317 3673
+ 26319 26243
= 26589 1
+ 1 12901
+ 5 26591
spec 32 12901 19431
+ 252 3673
+ 5 26594
+ 395 26243
+ 17 26596
= 26597 25
= 26596 1
+ 1 11921
+ 5 1524
= 26601 8
spec 19282 112 19283
refl 26600
law 26604
subst 26602 11921 12901 26603 26605
+ 309 8
+ 5 2750
= 26607 26608
all 26609
spec 34 252 3377
spec 26610 1 26611
spec 14813 112 26612
subst 26599 26600 26591 26606 26613
refl 26595
law 26615
subst 26598 26594 26591 26614 26616
+ 26319 1
+ 17 2251
= 26618 26619
spec 4808 252 4809
spec 26620 3673 26621
subst 26590 26595 26592 26617 26622
subst 26590 26592 26583 26593 26623
+ 26317 113
+ 26319 11805
= 26626 26618
refl 26625
law 26628
subst 26627 113 3673 25914 26629
+ 1 11805
= 26585 26631
refl 26584
law 26633
subst 26632 1037 26317 26420 26634
subst 26587 26625 26588 26630 26635
subst 26587 26588 26583 26624 26636
subst 26586 26584 26583 26637 26634
+ 12901 13
+ 127 395
+ 26640 12900
= 26641 1
+ 1 26317
+ 112 26643
+ 5 26319
+ 127 26645
= 26646 1
+ 112 26317
+ 1 26648
+ 127 26319
+ 5 26650
= 26651 8
+ 127 25
= 26653 26229
spec 4128 5 4129
spec 26654 252 26655
refl 26649
law 26657
subst 26652 26648 26582 26656 26658
spec 14852 26317 19576
subst 26647 26649 26583 26659 26660
+ 252 13
+ 112 26662
+ 395 12900
+ 127 26664
= 26665 128
= 26664 1
+ 1 1037
+ 5 2757
= 26669 8
refl 26668
law 26671
subst 26670 1037 26317 26420 26672
spec 14813 5 26612
subst 26667 26668 26643 26673 26674
refl 26663
law 26676
subst 26666 26662 26643 26675 26677
+ 26640 1
+ 127 2251
= 26679 26680
spec 4177 252 4178
spec 26681 13 26682
subst 26642 26663 26644 26678 26683
subst 26642 26644 26583 26661 26684
+ 12901 8
+ 26640 18
= 26687 26679
refl 26686
law 26689
subst 26688 8 13 19373 26690
+ 1 18
= 26577 26692
refl 26574
law 26694
subst 26693 11921 12901 26603 26695
subst 26581 26686 26639 26691 26696
subst 26581 26639 26583 26685 26697
subst 26581 26583 26584 26638 26698
subst 26580 113 17 26308 26699
subst 26578 1037 127 26298 26700
mp 26575 26576 26701
intro 26702
mp 26573 3377 26703
intro 26704
gen 26705
mp 116 3377 26706
intro 26707
dne 26708
mp 26568 3377 26709
intro 26710
gen 26711
mp 131 3377 26712
intro 26713
dne 26714
intro 26715
intro 26716
gen 26717
gen 26718
gen 26719
gen 26720
mp 145 26564 26721
intro 26722
= 14850 17
spec 12351 8 3377
+ 252 18
= 26726 1
= 26726 13
= 1 3823
subst 26729 11805 112 3377 17572
subst 3978 112 11805 26730 3995
+ 1 26243
+ 3823 5
= 1 26733
= 26733 1
+ 17734 5
= 26736 1
+ 5 2801
spec 32 127 19431
+ 17 1037
= 26740 25
spec 14802 1 14803
refl 14851
law 26743
subst 26741 128 2801 26742 26744
+ 17734 1
+ 17 1619
= 26746 26747
spec 4808 127 4809
spec 26748 1 26749
subst 26737 14851 26738 26745 26750
subst 26737 26738 26732 26739 26751
= 26733 13
spec 14802 5 14803
refl 14868
law 26755
subst 26753 11805 26243 26754 26756
subst 26735 26252 26732 26752 26757
subst 26734 14868 26732 26758 26756
+ 127 13
+ 252 12900
= 26761 1
+ 5 3823
= 26763 8
refl 26631
law 26765
subst 26764 11805 26243 26754 26766
spec 14814 1 14815
spec 4127 5 26768
subst 26762 26631 26732 26767 26769
= 26726 1619
refl 14850
law 26772
subst 26771 8 13 19373 26773
subst 26727 26760 26732 26770 26774
subst 26727 26732 14868 26759 26775
subst 26728 11805 112 26731 26776
subst 26727 113 17 26308 26777
mp 26724 26725 26778
intro 26779
mp 12353 3377 26780
intro 26781
gen 26782
mp 116 3377 26783
intro 26784
dne 26785
mp 8019 3377 26786
intro 26787
gen 26788
mp 116 3377 26789
intro 26790
dne 26791
intro 26792
intro 26793
gen 26794
gen 26795
gen 26796
mp 126 26723 26797
intro 26798
spec 106 0 3377
= 11863 1
subst 26801 5 1 3377 11867
mp 15413 26800 26802
intro 26803
intro 26804
gen 26805
gen 26806
mp 111 26799 26807
intro 26808
= 2501 193
spec 100 51 3377
= 1 6
subst 26812 193 304 7067 4507
subst 7054 304 193 26813 7022
mp 26810 26811 26814
intro 26815
gen 26816
mp 103 26809 26817
intro 26818
spec 95 1 3377
mp 3 26820 12175
intro 26821
gen 26822
mp 98 26819 26823
intro 26824
= 3843 1
spec 90 0 3377
mp 26826 26827 3858
intro 26828
gen 26829
mp 93 26825 26830
intro 26831
* 69 193
* 5 193
* 17 26834
= 26833 26835
imp 84 26836
all 26837
* 59 0
* 5 6408
= 26839 26840
ind 84
* 69 0
= 26843 1
= 10658 70
= 1 10729
mul0 1
law 26847
refl 6408
law 26849
subst 26846 6408 0 26848 26850
refl 10729
law 26852
subst 26845 0 6408 26851 26853
= 1 10658
subst 26855 10729 0 10741 26853
subst 6179 10729 26840 26854 26856
mul0 59
law 26858
subst 26844 0 26840 26857 26859
mp 26841 26842 26860
* 934 6
= 26862 1
+ 82 69
* 934 5
+ 26865 934
= 26866 1
+ 83 69
+ 22324 934
= 26869 1
+ 59 5
* 17 26871
+ 69 17
* 112 26873
= 26874 882
= 1 1997
mulS 5 1
law 26877
refl 26834
law 26879
subst 26876 26834 26871 26878 26880
refl 26872
law 26882
subst 26875 26871 26834 26881 26883
= 1 26874
* 112 1862
+ 22324 882
= 26886 26887
spec 5701 59 5702
spec 26888 5 26889
subst 26885 26872 26868 26890 26883
subst 26870 26872 26835 26884 26891
= 26866 11852
refl 26864
law 26894
subst 26893 82 83 3377 26895
subst 26867 26868 26835 26892 26896
mulS 69 1
law 26898
subst 26863 26864 26835 26897 26899
intro 26900
gen 26901
mp 26838 26861 26902
gen 26903
gen 26904
mp 87 26832 26905
intro 26906
* 1425 5
= 26908 1
* 1 18
* 5 1425
= 26911 1
+ 4866 64
+ 355 1307
= 26914 1
+ 70 64
+ 148 1307
= 26917 2007
spec 66 1 3377
spec 65 5 26919
refl 26916
law 26921
subst 26918 64 59 26920 26922
= 26914 11726
spec 65 17 26919
refl 26913
law 26926
subst 26924 4866 70 26925 26927
subst 26915 26916 77 26923 26928
* 5 113
+ 355 59
= 26930 26931
spec 73 17 19227
spec 26932 5 26933
subst 26912 26913 77 26929 26934
* 1425 1
* 1 1425
= 26936 26937
spec 66 18 3377
spec 26938 1 26939
subst 26909 26910 77 26935 26940
gen 26941
gen 26942
gen 26943
mp 81 26907 26944
intro 26945
* 17 26074
* 17 193
+ 69 26948
= 26947 26949
imp 72 26950
all 26951
* 5 3843
+ 59 10729
= 26953 26954
ind 72
* 17 3855
= 26957 1
= 69 1
+ 59 0
+ 69 0
= 26961 1862
refl 26960
law 26963
subst 26962 0 10729 26856 26964
= 1 26961
add0 59
law 26967
subst 26966 26960 59 26968 26964
subst 26959 26960 26954 26965 26969
= 26957 70
refl 26953
law 26972
subst 26971 3843 1 3858 26973
subst 26958 59 26954 26970 26974
mp 26955 26956 26975
* 112 26087
= 26977 1
* 17 9
s 18
* 112 26980
= 26981 1
+ 68 17
* 112 18
+ 26984 112
= 26985 1
+ 71 17
+ 934 148
+ 26988 112
= 26989 1
+ 70 17
+ 69 26991
+ 148 112
+ 934 26993
= 26994 1950
* 112 6
= 1 26996
mulS 17 1
law 26998
refl 26948
law 27000
subst 26997 26948 26991 26999 27001
refl 26992
law 27003
subst 26995 26991 26948 27002 27004
+ 26988 1
+ 934 2007
= 27006 27007
+ 10788 1
+ 1917 8
= 27009 27010
all 27011
spec 23 69 3377
spec 27012 70 27013
spec 27008 17 27014
subst 26990 26992 26949 27005 27015
= 26985 3673
refl 26983
law 27018
subst 27017 68 71 3377 27019
subst 26986 26987 26949 27016 27020
mulS 17 8
law 27022
subst 26982 26983 26949 27021 27023
= 26977 882
addS 5 1
law 27026
refl 26947
law 27028
subst 27025 26074 9 27027 27029
subst 26978 26979 26949 27024 27030
intro 27031
gen 27032
mp 26952 26976 27033
gen 27034
gen 27035
mp 75 26946 27036
intro 27037
= 26834 24502
imp 65 27039
all 27040
= 6408 48
ind 65
= 10729 1
= 1 12177
spec 49 1 3377
refl 48
law 27047
subst 27045 48 0 27046 27048
subst 27044 0 48 27049 26848
mp 27042 27043 27050
= 1997 1
= 26873 1
+ 64 5
* 6 17
= 1 27055
spec 62 1 3377
spec 61 5 27057
refl 24502
law 27059
subst 27056 24502 27054 27058 27060
= 26873 42
refl 26871
law 27063
subst 27062 59 64 3377 27064
subst 27053 27054 24502 27061 27065
subst 27052 26871 24502 27066 26878
intro 27067
gen 27068
mp 27041 27051 27069
gen 27070
mp 67 27038 27071
intro 27072
* 6 193
+ 26834 193
= 27074 27075
imp 61 27076
all 27077
+ 6408 0
= 24637 27079
ind 61
= 24641 1
= 1 10730
add0 6408
law 27084
refl 27079
law 27086
subst 27083 27079 6408 27085 27087
subst 6179 6408 27079 27088 26851
subst 27082 0 27079 27089 24645
mp 27080 27081 27090
* 168 6
= 27092 1
+ 12374 168
= 27094 1
+ 60 6
+ 69 5
+ 27097 168
= 27098 1
+ 60 5
s 27100
+ 27097 17
s 27102
= 27103 1
+ 26871 1
s 27105
+ 26873 5
s 27107
= 27108 1
+ 26871 193
+ 26873 6
= 27111 26076
refl 27110
law 27113
subst 27112 26871 26834 26881 27114
= 1 27111
addS 26871 1
law 27117
subst 27116 27110 27106 27118 27114
subst 27109 27110 27075 27115 27119
= 27103 193
+ 27097 1
+ 1862 5
= 27122 27123
+ 1020 1
+ 1950 5
= 27125 27126
all 27127
spec 29 59 3377
spec 27128 1 27129
spec 27124 5 27130
refl 27101
law 27132
subst 27121 27100 27105 27131 27133
subst 27104 27106 27075 27120 27134
addS 60 5
law 27136
subst 27099 27101 27075 27135 27137
= 27094 26079
subst 27139 58 60 3377 24763
subst 27095 27096 27075 27138 27140
mulS 6 1
law 27142
subst 27093 24761 27075 27141 27143
intro 27144
gen 27145
mp 27078 27091 27146
gen 27147
mp 63 27073 27148
intro 27149
* 51 193
= 27151 193
imp 56 27152
all 27153
* 51 0
= 27155 0
ind 56
mul0 51
law 27158
mp 27156 27157 27159
* 51 6
= 27161 1
+ 55 51
+ 218 51
= 27164 1
+ 55 0
s 27166
+ 218 0
s 27168
= 27169 1
subst 23624 55 1 3377 23626
= 27169 193
add0 55
law 27173
refl 27167
law 27175
subst 27172 27166 55 27174 27176
subst 27170 23617 193 27171 27177
addS 55 0
law 27179
subst 27165 27167 193 27178 27180
mulS 51 1
law 27182
subst 27162 27163 193 27181 27183
intro 27184
gen 27185
mp 27154 27160 27186
mp 57 27150 27187
intro 27188
= 4993 1
+ 6408 1
+ 10729 5
= 27192 1
= 27192 13
refl 27191
law 27195
subst 27194 6408 0 26848 27196
subst 27193 2 1 12175 27197
mulS 1 0
law 27199
subst 27190 27191 1 27198 27200
gen 27201
mp 54 27189 27202
intro 27203
* 0 193
= 27205 0
imp 49 27206
all 27207
* 0 0
= 27209 0
ind 49
mul0 0
law 27212
mp 27210 27211 27213
* 0 6
= 27215 1
+ 48 0
+ 12177 0
= 27218 1
add0 48
law 27220
subst 27219 48 0 3377 27221
mulS 0 1
law 27223
subst 27216 27217 0 27222 27224
intro 27225
gen 27226
mp 27208 27214 27227
mp 50 27204 27228
intro 27229
= 113 25
imp 27231 10786
= 128 8
imp 27233 12227
all 27234
spec 40 17 3377
spec 27235 5 27236
spec 27232 1 27237
= 135 1
spec 14 5 7021
subst 12918 13 8 27240 3377
subst 27239 42 8 27241 12922
mp 36 27238 27242
intro 27243
gen 27244
gen 27245
gen 27246
mp 47 27230 27247
intro 27248
+ 17 193
= 27250 26074
imp 27251 37
imp 38 27252
all 27253
= 3855 3843
imp 27255 104
ind 38
subst 26801 3843 1 3858 3377
subst 1934 3855 1 27258 26092
intro 27259
mp 27256 27257 27260
= 26126 9
inj 25 8
law 27263
+ 112 6
= 27265 1
subst 27266 26074 9 27027 3377
= 1 27265
addS 17 1
law 27269
refl 27250
law 27271
subst 27268 27250 26126 27270 27272
subst 26128 27250 9 27267 27273
mp 27262 27264 27274
mp 36 3377 27275
intro 27276
intro 27277
gen 27278
mp 27254 27261 27279
gen 27280
gen 27281
mp 41 27249 27282
intro 27283
+ 112 18
= 27285 1
+ 1425 5
= 27287 1
+ 12900 1
+ 12863 1
= 27290 19841
spec 4808 17 4809
spec 27291 1 27292
= 27287 13
refl 19
law 27295
subst 27294 18 12900 12956 27296
subst 27288 27289 31 27293 27297
= 1 27287
= 1432 19840
spec 14870 5 14871
spec 27300 1 27301
subst 27299 19 20 27302 27296
subst 27286 19 31 27298 27303
gen 27304
gen 27305
gen 27306
mp 35 27284 27307
intro 27308
+ 17 13
+ 135 17
= 1 27311
spec 14870 1 14871
spec 4807 5 27313
refl 26
law 27315
subst 27312 26 27310 27314 27316
= 27285 113
refl 20
law 27319
subst 27318 8 13 19373 27320
subst 27286 27310 26 27317 27321
subst 27288 20 26 27322 27302
gen 27323
gen 27324
gen 27325
mp 30 27309 27326
intro 27327
+ 18 193
+ 17 26074
= 27329 27330
imp 21 27331
all 27332
+ 8 0
+ 5 3843
= 27334 27335
ind 21
+ 18 0
= 27338 1
refl 8
law 27340
subst 3672 1 3843 3861 27341
add0 8
law 27343
subst 27339 8 27335 27342 27344
mp 27336 27337 27345
+ 1425 6
= 27347 1
s 19
s 27287
= 27350 1
s 20
s 27285
= 27353 1
+ 17 9
+ 112 26980
= 27356 113
= 1 26087
subst 27358 26074 9 27027 26103
refl 27355
law 27360
subst 27357 9 26074 27359 27361
= 1 27356
addS 17 8
law 27364
subst 27363 27355 27352 27365 27361
subst 27354 27355 27330 27362 27366
= 27350 193
refl 27349
law 27369
subst 27368 19 20 3377 27370
subst 27351 27352 27330 27367 27371
addS 18 1
law 27373
subst 27348 27349 27330 27372 27374
intro 27375
gen 27376
mp 27333 27346 27377
gen 27378
gen 27379
mp 24 27328 27380
intro 27381
= 26074 21636
imp 14 27383
all 27384
= 3843 2
ind 14
+ 0 5
= 1 27388
refl 2
law 27390
subst 27389 2 1 12175 27391
subst 15413 1 2 27392 3858
mp 27386 27387 27393
= 26980 1
s 13
= 1 21639
spec 11 1 3377
spec 10 5 27398
subst 27397 21636 27396 27399 21668
= 26980 193
refl 9
law 27402
subst 27401 8 13 3377 27403
subst 27395 27396 21636 27400 27404
subst 26088 9 21636 27405 27027
intro 27406
gen 27407
mp 27385 27394 27408
gen 27409
mp 16 27382 27410
intro 27411
+ 6 193
s 26074
= 27413 27414
imp 10 27415
all 27416
+ 193 0
= 27418 7055
ind 10
+ 6 0
= 27421 1
subst 4202 1 3843 3861 4507
add0 193
law 27424
subst 27422 193 7055 27423 27425
mp 27419 27420 27426
+ 168 6
= 27428 1
s 7
s 21642
= 27431 1
s 9
s 26980
= 27434 193
refl 27433
law 27436
subst 27435 9 26074 27359 27437
= 27431 193
refl 27430
law 27440
subst 27439 7 9 3377 27441
subst 27432 27433 27414 27438 27442
addS 6 1
law 27444
subst 27429 27430 27414 27443 27445
intro 27446
gen 27447
mp 27417 27427 27448
gen 27449
mp 12 27412 27450
intro 27451
= 6043 193
imp 3 27453
all 27454
= 6400 0
ind 3
mp 27456 27457 6402
+ 0 6
= 27459 1
s 2
s 27388
= 27462 193
refl 27461
law 27464
subst 27463 2 1 3377 27465
addS 0 1
law 27467
subst 27460 27461 193 27466 27468
intro 27469
gen 27470
mp 27455 27458 27471
mp 4 27452 27472"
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
noncomputable def part10 := take Peanis.Theory.pa part9.rest 9
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 10
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 8
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 5
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 4
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 1
theorem result15 : part15.passed := by decide +kernel
noncomputable def part16 := take Peanis.Theory.pa part15.rest 1
theorem result16 : part16.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part16.rest := by decide +kernel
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
    (link Peanis.Theory.pa target part9.rest 9 result10
    (link Peanis.Theory.pa target part10.rest 10 result11
    (link Peanis.Theory.pa target part11.rest 8 result12
    (link Peanis.Theory.pa target part12.rest 5 result13
    (link Peanis.Theory.pa target part13.rest 4 result14
    (link Peanis.Theory.pa target part14.rest 1 result15
    (link Peanis.Theory.pa target part15.rest 1 result16 bodyOk)))))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((n0 + n3) = (Nat.succ 0)) → False)) → False) → (((∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * (Nat.succ (Nat.succ 0)))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((∀ n5 : Nat, (((n0 + n5) = ((n1 + n0) * n3)) → False)) → False) → ((n0 + n4) = ((n1 + n0) * n3))) → ((((∀ n5 : Nat, (((((n1 + n0) * n3) + n5) = n0) → False)) → False) → (n4 = 0)) → False)) → False) → (n4 = 0))))) → False) → (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n2) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * (Nat.succ (Nat.succ 0)))) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n3) + n9) = (Nat.succ ((Nat.succ n2) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((∀ n7 : Nat, (((n0 + n7) = ((n1 + n0) * n3)) → False)) → False) → ((n0 + n4) = ((n1 + n0) * n3))) → ((((∀ n7 : Nat, (((((n1 + n0) * n3) + n7) = n0) → False)) → False) → (n4 = 0)) → False)) → False) → (((((n4 = 0) → (n5 = 0)) → ((((n4 = 0) → False) → (∀ n7 : Nat, ((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ 0)) → False)) → False) → (n7 = 0)) → (((((n4 = 0) → (n7 = 0)) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n8 : Nat, ((((Nat.succ 0) + n8) = n4) → False)) → False) → ((∀ n8 : Nat, (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n7) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ (n12 * (Nat.succ (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n7) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n7) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((n8 + n9) = n4) → False)) → False) → (((∀ n9 : Nat, ((((Nat.succ n4) + n9) = (n8 * (Nat.succ (Nat.succ 0)))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → (n5 = (Nat.succ n7))))) → False)) → False) → (((((n1 = 0) → (n6 = 0)) → ((((n1 = 0) → False) → (∀ n7 : Nat, ((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ 0)) → False)) → False) → (n7 = 0)) → (((((n1 = 0) → (n7 = 0)) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n8 : Nat, ((((Nat.succ 0) + n8) = n1) → False)) → False) → ((∀ n8 : Nat, (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n7) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ (n12 * (Nat.succ (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n7) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n7) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((n8 + n9) = n1) → False)) → False) → (((∀ n9 : Nat, ((((Nat.succ n1) + n9) = (n8 * (Nat.succ (Nat.succ 0)))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → (n6 = (Nat.succ n7))))) → False)) → False) → (n5 = (n6 + n2))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, ((n0 + n3) = (Nat.succ 0))) → (((∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * (Nat.succ (Nat.succ 0)))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n3)))))))) → ((((∃ n5 : Nat, ((n0 + n5) = ((n1 + n0) * n3))) → ((n0 + n4) = ((n1 + n0) * n3))) ∧ ((∃ n5 : Nat, ((((n1 + n0) * n3) + n5) = n0)) → (n4 = 0))) → (n4 = 0))))) → False) → (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n2)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * (Nat.succ (Nat.succ 0)))) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n3) + n9) = (Nat.succ ((Nat.succ n2) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n3)))))))) → ((((∃ n7 : Nat, ((n0 + n7) = ((n1 + n0) * n3))) → ((n0 + n4) = ((n1 + n0) * n3))) ∧ ((∃ n7 : Nat, ((((n1 + n0) * n3) + n7) = n0)) → (n4 = 0))) → ((((n4 = 0) → (n5 = 0)) ∧ (((n4 = 0) → False) → (∀ n7 : Nat, ((((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ 0))) → (n7 = 0)) ∧ (((n4 = 0) → (n7 = 0)) ∧ ((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ (Nat.succ 0)))) → ((∃ n8 : Nat, (((Nat.succ 0) + n8) = n4)) → (∃ n8 : Nat, ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n7)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ (n12 * (Nat.succ (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n7) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n7) * n10))) + n8)))))))) ∧ ((∃ n9 : Nat, ((n8 + n9) = n4)) ∧ (∃ n9 : Nat, (((Nat.succ n4) + n9) = (n8 * (Nat.succ (Nat.succ 0)))))))))))) → (n5 = (Nat.succ n7)))))) → ((((n1 = 0) → (n6 = 0)) ∧ (((n1 = 0) → False) → (∀ n7 : Nat, ((((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ 0))) → (n7 = 0)) ∧ (((n1 = 0) → (n7 = 0)) ∧ ((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ (Nat.succ 0)))) → ((∃ n8 : Nat, (((Nat.succ 0) + n8) = n1)) → (∃ n8 : Nat, ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n7)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ (n12 * (Nat.succ (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n7) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n7) * n10))) + n8)))))))) ∧ ((∃ n9 : Nat, ((n8 + n9) = n1)) ∧ (∃ n9 : Nat, (((Nat.succ n1) + n9) = (n8 * (Nat.succ (Nat.succ 0)))))))))))) → (n6 = (Nat.succ n7)))))) → (n5 = (n6 + n2))))))))))))))) :=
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
