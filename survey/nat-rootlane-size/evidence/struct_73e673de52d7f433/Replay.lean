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
* 10 1
v n1
+ 11 12
= 13 3
imp 14 6
* 10 0
v n3
+ 16 17
= 18 3
= 12 3
imp 19 20
imp 19 6
+ 10 1
= 23 4
imp 24 6
all 25
imp 26 6
= 1 3
imp 27 28
* 10 17
v n4
+ 30 31
= 32 3
imp 33 28
= 23 10
imp 35 6
all 36
imp 37 6
+ 4 1
* 10 31
v n5
+ 40 41
= 39 42
imp 43 6
all 44
imp 45 6
* 4 12
s 47
= 23 48
imp 49 6
all 50
imp 51 6
* 1 48
+ 53 4
= 0 54
imp 55 6
all 56
imp 57 6
imp 58 6
imp 52 59
imp 60 6
s 0
+ 62 1
v n6
= 63 64
imp 65 6
all 66
imp 67 6
s 12
+ 69 1
* 62 17
s 71
= 70 72
imp 73 6
all 74
imp 75 6
* 1 72
+ 77 12
= 31 78
imp 79 6
all 80
imp 81 6
imp 82 6
imp 76 83
imp 84 6
* 12 10
s 86
+ 87 1
s 62
* 89 17
s 90
= 88 91
imp 92 6
all 93
imp 94 6
* 1 91
+ 96 86
= 31 97
imp 98 6
all 99
imp 100 6
imp 101 6
imp 95 102
imp 103 6
imp 85 104
imp 68 105
all 106
all 107
s 17
+ 109 1
s 31
* 111 12
s 112
= 110 113
imp 114 6
all 115
imp 116 6
* 1 113
+ 118 17
= 0 119
imp 120 6
all 121
imp 122 6
imp 123 6
imp 117 124
imp 125 6
imp 126 6
imp 108 127
imp 128 6
imp 129 6
imp 61 130
imp 131 6
imp 132 6
all 133
imp 134 6
imp 135 6
all 136
imp 137 6
+ 12 1
* 10 41
+ 140 64
= 139 141
imp 142 6
all 143
imp 144 6
s 141
+ 146 1
= 147 86
imp 148 6
all 149
imp 150 6
imp 151 6
imp 145 152
imp 153 6
imp 154 6
imp 138 155
imp 156 6
imp 157 6
all 158
imp 159 6
imp 46 160
imp 38 161
imp 162 6
imp 34 163
imp 164 6
imp 165 6
imp 29 166
imp 167 6
s 1
= 0 169
imp 168 170
all 171
imp 22 172
imp 173 6
imp 21 174
imp 175 6
= 0 3
imp 177 28
imp 177 6
= 17 3
imp 180 28
= 39 31
imp 182 6
all 183
imp 184 6
= 139 41
imp 186 6
all 187
imp 188 6
s 41
+ 190 1
= 191 86
imp 192 6
all 193
imp 194 6
imp 195 6
imp 189 196
imp 197 6
imp 198 6
imp 138 199
imp 200 6
imp 201 6
all 202
imp 203 6
imp 185 204
imp 38 205
imp 206 6
imp 181 207
imp 208 6
imp 209 6
imp 29 210
imp 211 6
= 12 169
imp 212 213
all 214
imp 179 215
imp 216 6
imp 178 217
imp 218 6
imp 219 213
imp 176 220
all 221
all 222
imp 15 223
imp 9 224
all 225
all 226"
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
imp 956 201
imp 117 191
imp 1339 89
imp 1338 1340
imp 1341 89
imp 1342 89
all 1343
imp 1344 89
all 1345
all 1346
= 70 5
imp 1348 89
all 1349
imp 1350 89
imp 192 108
imp 1351 1352
all 1353
all 1354
imp 831 89
all 1356
imp 1357 89
all 1358
all 1359
= 563 533
imp 1361 89
all 1362
imp 1363 89
+ 538 127
= 17 1365
imp 1366 89
all 1367
imp 1368 89
imp 1369 89
imp 1364 1370
imp 1371 89
imp 1372 89
imp 786 1373
imp 1374 89
imp 1375 89
imp 232 1376
imp 1377 89
imp 1378 89
all 1379
imp 1380 89
imp 1381 89
all 1382
imp 1383 89
imp 797 104
imp 1384 1385
all 1386
all 1387
all 1388
all 1389
imp 399 527
all 1391
all 1392
imp 1393 436
imp 1394 89
imp 1395 89
imp 232 1396
imp 1397 89
imp 1398 89
all 1399
imp 1400 89
imp 1401 89
all 1402
imp 1403 89
+ 400 395
= 169 1405
imp 1406 89
all 1407
imp 1408 89
imp 1409 527
all 1410
all 1411
* 252 112
s 1413
+ 1414 1
+ 395 127
s 1416
* 1417 5
s 1418
= 1415 1419
imp 1420 89
all 1421
imp 1422 89
* 1 1419
+ 1424 1413
= 17 1425
imp 1426 89
all 1427
imp 1428 89
imp 1429 89
imp 1423 1430
imp 1431 89
imp 1432 89
imp 1412 1433
imp 1434 89
imp 1435 89
imp 232 1436
imp 1437 89
imp 1438 89
all 1439
imp 1440 89
imp 1441 89
all 1442
imp 1443 89
imp 1404 1444
all 1445
all 1446
imp 831 1447
all 1448
all 1449
all 1450
= 169 400
imp 1452 89
all 1453
imp 1454 89
imp 1455 527
all 1456
all 1457
* 748 5
s 1459
= 563 1460
imp 1461 89
all 1462
imp 1463 89
* 1 1460
+ 1465 127
= 17 1466
imp 1467 89
all 1468
imp 1469 89
imp 1470 89
imp 1464 1471
imp 1472 89
imp 1473 89
imp 1458 1474
imp 1475 89
imp 1476 89
imp 232 1477
imp 1478 89
imp 1479 89
all 1480
imp 1481 89
imp 1482 89
all 1483
imp 1484 89
imp 558 1351
imp 1485 1486
imp 132 1487
all 1488
all 1489
all 1490
all 1491
all 1492
= 304 252
imp 1494 89
all 1495
imp 1496 89
imp 558 108
imp 1485 1498
imp 132 1499
imp 1497 1500
all 1501
all 1502
all 1503
all 1504
all 1505
= 217 252
imp 1507 89
all 1508
imp 1509 89
+ 252 1
= 1511 51
imp 1512 89
all 1513
imp 1514 89
imp 1515 505
= 112 0
imp 1517 505
v n10
* 5 1519
s 1520
+ 1521 1
= 1522 258
imp 1523 89
all 1524
imp 1525 89
+ 263 1520
= 127 1527
imp 1528 89
all 1529
imp 1530 89
imp 1531 89
imp 1526 1532
imp 1533 89
imp 251 1534
imp 1455 1535
all 1536
all 1537
= 330 1460
imp 1539 89
all 1540
imp 1541 89
+ 1465 112
= 17 1543
imp 1544 89
all 1545
imp 1546 89
imp 1547 89
imp 1542 1548
imp 1549 89
imp 1550 89
imp 1538 1551
imp 1552 89
imp 1553 89
imp 232 1554
imp 1555 89
imp 1556 89
all 1557
imp 1558 89
imp 1559 89
all 1560
imp 1561 89
= 8 252
imp 1563 89
all 1564
imp 1565 89
+ 531 1
= 1567 691
imp 1568 89
all 1569
imp 1570 89
imp 1571 89
imp 1566 1572
imp 1573 89
imp 1574 89
imp 1562 1575
imp 1576 89
imp 1577 89
all 1578
imp 1579 89
imp 945 1580
imp 1510 1581
imp 1582 89
imp 1518 1583
imp 1584 89
imp 1585 89
imp 1516 1586
imp 1587 89
= 330 17
imp 1589 89
all 1590
imp 1591 89
= 563 5
imp 1593 89
all 1594
imp 1595 89
imp 1404 1596
imp 1592 1597
imp 1588 1598
imp 945 1599
imp 1510 1600
all 1601
all 1602
all 1603
all 1604
all 1605
= 169 51
imp 1607 89
all 1608
imp 1609 89
imp 1610 272
all 1611
all 1612
* 216 5
s 1614
= 330 1615
imp 1616 89
all 1617
imp 1618 89
* 1 1615
+ 1620 112
= 17 1621
imp 1622 89
all 1623
imp 1624 89
imp 1625 89
imp 1619 1626
imp 1627 89
imp 1628 89
imp 1613 1629
imp 1630 89
imp 1631 89
imp 232 1632
imp 1633 89
imp 1634 89
all 1635
imp 1636 89
imp 1637 89
all 1638
imp 1639 89
all 1640
imp 473 308
imp 117 1642
imp 383 1643
all 1644
all 1645
all 1646
= 113 127
imp 1648 89
all 1649
imp 1650 89
= 18 112
imp 1651 1652
imp 132 393
imp 1654 89
imp 1653 1655
imp 1656 89
= 159 127
imp 1658 89
all 1659
imp 1660 89
imp 1661 204
imp 1657 1662
all 1663
all 1664
all 1665
all 1666
imp 562 956
imp 1404 1668
imp 1588 1669
imp 1510 1670
all 1671
all 1672
all 1673
all 1674
all 1675
+ 69 1
= 1677 112
imp 1678 89
imp 1000 1679
imp 1680 89
imp 1681 89
all 1682
imp 1683 89
imp 1684 89
all 1685
imp 1686 89
imp 308 1687
all 1688
all 1689
= 1 112
imp 505 1691
+ 882 5
= 1693 127
imp 1694 89
all 1695
imp 1696 89
imp 1697 89
imp 1000 1698
imp 1699 89
imp 499 1700
imp 1701 89
imp 1692 1702
imp 1703 89
imp 1681 1704
all 1705
all 1706
all 1707
all 1708
= 1 17
imp 393 1710
+ 70 5
= 1712 112
imp 1713 89
all 1714
imp 1715 89
imp 1716 89
imp 292 1717
imp 1718 89
imp 387 1719
imp 1720 89
imp 1711 1721
imp 1722 89
imp 1723 89
all 1724
imp 1725 89
all 1726
all 1727
= 330 252
imp 1729 89
all 1730
imp 1731 89
* 127 112
+ 1733 17
= 1734 252
imp 1735 89
imp 1732 1736
imp 1737 89
= 7 252
imp 1739 89
all 1740
imp 1741 89
* 127 5
+ 1743 1
= 1744 252
imp 1745 89
imp 1742 1746
imp 1747 89
= 112 5
= 17 1
imp 1750 89
imp 1749 1751
imp 1752 89
imp 1748 1753
imp 1738 1754
all 1755
all 1756
all 1757
all 1758
all 1759
all 1760
= 7 127
imp 1762 89
all 1763
imp 1764 89
+ 934 1
= 1766 127
imp 1767 89
imp 1765 1768
imp 1769 89
imp 1770 89
all 1771
imp 1772 89
imp 499 1773
imp 1774 89
imp 506 1775
imp 1776 89
imp 1704 1681
imp 1777 1778
imp 499 1779
all 1780
all 1781
all 1782
all 1783
imp 1704 1678
imp 1777 1785
all 1786
all 1787
all 1788
all 1789
imp 387 1684
imp 1791 89
imp 394 1792
imp 1793 89
all 1679
imp 1795 89
imp 1794 1796
all 1797
all 1798
all 1799
s 133
+ 1801 1
= 1802 135
imp 1803 89
all 1804
imp 1805 89
imp 108 1806
imp 840 1807
all 1808
all 1809
all 1810
all 1811
* 17 6
= 330 1813
imp 1814 89
all 1815
imp 1816 89
imp 1794 1817
imp 387 1818
all 1819
all 1820
all 1821
+ 148 1
= 1823 127
imp 1824 89
all 1825
imp 1826 89
imp 204 1827
imp 1827 204
imp 1829 89
imp 1828 1830
imp 1831 89
imp 1777 1832
imp 499 1833
all 1834
all 1835
all 1836
all 1837
imp 1404 562
imp 956 1839
imp 1588 1840
imp 945 1841
imp 1510 1842
all 1843
all 1844
all 1845
all 1846
all 1847
imp 1306 191
all 1849
imp 473 191
imp 391 1851
all 1852
all 1853
all 1854
all 1842
all 1856
all 1857
all 1858
all 1859
imp 296 191
imp 297 191
= 304 355
imp 1863 89
all 1864
imp 1865 89
imp 1866 89
imp 1306 1867
imp 1868 89
imp 1869 89
imp 831 1870
imp 1871 89
imp 1872 89
all 1873
imp 1874 89
imp 1302 1875
imp 303 1876
imp 1877 89
imp 1862 1878
imp 1879 89
imp 1880 89
imp 1861 1881
imp 1882 89
imp 1883 191
all 1884
all 1885
imp 505 191
imp 1765 1825
imp 1888 89
imp 1889 89
all 1890
imp 1891 89
imp 499 1892
imp 1893 89
imp 1887 1894
imp 1895 89
imp 1896 104
imp 1777 1897
all 1898
all 1899
all 1900
all 1901
= 1677 0
imp 1903 89
imp 1000 1904
imp 1905 89
imp 1906 89
all 1907
imp 1908 89
imp 387 1909
imp 1910 89
imp 394 1911
imp 1912 89
imp 1913 191
all 1914
all 1915
= 169 1519
imp 1917 89
all 1918
imp 1919 89
v n12
* 5 1921
s 1922
+ 1923 1
= 1924 258
imp 1925 89
all 1926
imp 1927 89
+ 263 1922
= 127 1929
imp 1930 89
all 1931
imp 1932 89
imp 1933 89
imp 1928 1934
imp 1935 89
imp 251 1936
imp 1920 1937
all 1938
all 1939
s 309
+ 1941 1
s 400
* 1943 5
s 1944
= 1942 1945
imp 1946 89
all 1947
imp 1948 89
* 1 1945
+ 1950 309
= 17 1951
imp 1952 89
all 1953
imp 1954 89
imp 1955 89
imp 1949 1956
imp 1957 89
imp 1958 89
imp 1940 1959
imp 1960 89
imp 1961 89
imp 232 1962
imp 1963 89
imp 1964 89
all 1965
imp 1966 89
imp 1967 89
all 1968
imp 1969 89
= 127 0
imp 1971 1517
= 7 395
imp 1973 89
all 1974
imp 1975 89
* 252 127
+ 1977 1
= 1978 309
imp 1979 89
imp 1976 1980
imp 1981 89
imp 1982 89
all 1983
imp 1984 89
imp 1497 1985
imp 1986 89
imp 1972 1987
imp 1988 89
+ 400 1
= 1990 51
imp 1991 89
all 1992
imp 1993 89
imp 1994 505
= 217 400
imp 1996 89
all 1997
imp 1998 89
v n13
* 5 2000
s 2001
+ 2002 1
= 2003 258
imp 2004 89
all 2005
imp 2006 89
+ 263 2001
= 127 2008
imp 2009 89
all 2010
imp 2011 89
imp 2012 89
imp 2007 2013
imp 2014 89
imp 251 2015
imp 1455 2016
all 2017
all 2018
imp 2019 1551
imp 2020 89
imp 2021 89
imp 232 2022
imp 2023 89
imp 2024 89
all 2025
imp 2026 89
imp 2027 89
all 2028
imp 2029 89
= 1567 512
imp 2031 89
all 2032
imp 2033 89
imp 2034 89
imp 1566 2035
imp 2036 89
imp 2037 89
imp 2030 2038
imp 2039 89
imp 2040 89
all 2041
imp 2042 89
imp 945 2043
imp 1999 2044
imp 2045 89
imp 1518 2046
imp 2047 89
imp 2048 89
imp 1995 2049
imp 2050 89
imp 1994 393
= 395 0
imp 2053 393
= 304 309
imp 2055 89
all 2056
imp 2057 89
imp 510 2016
all 2059
all 2060
imp 2061 547
imp 2062 89
imp 2063 89
imp 232 2064
imp 2065 89
imp 2066 89
all 2067
imp 2068 89
imp 2069 89
all 2070
imp 2071 89
= 8 400
imp 2073 89
all 2074
imp 2075 89
+ 1943 1
= 2077 512
imp 2078 89
all 2079
imp 2080 89
imp 2081 89
imp 2076 2082
imp 2083 89
imp 2084 89
imp 2072 2085
imp 2086 89
imp 2087 89
all 2088
imp 2089 89
imp 2058 2090
imp 1999 2091
imp 2092 89
imp 2054 2093
imp 2094 89
imp 2095 89
imp 2052 2096
imp 2097 89
+ 395 1
= 2099 17
imp 2100 89
all 2101
imp 2102 89
= 1511 5
imp 2103 2104
= 25 395
imp 2106 89
all 2107
imp 2108 89
imp 2109 191
imp 2110 89
imp 2105 2111
imp 2112 89
imp 2113 1750
imp 2098 2114
imp 2051 2115
imp 1989 2116
imp 1970 2117
all 2118
all 2119
all 2120
all 2121
all 2122
all 2123
all 2124
all 2125
= 252 0
imp 2127 1517
= 304 395
imp 2129 89
all 2130
imp 2131 89
= 7 309
imp 2133 89
all 2134
imp 2135 89
* 395 127
+ 2137 1
= 2138 252
imp 2139 89
imp 2136 2140
imp 2141 89
imp 2142 89
all 2143
imp 2144 89
imp 2132 2145
imp 2146 89
imp 2128 2147
imp 2148 89
= 2099 51
imp 2150 89
all 2151
imp 2152 89
imp 2153 505
= 217 395
imp 2155 89
all 2156
imp 2157 89
v n11
* 5 2159
s 2160
+ 2161 1
= 2162 258
imp 2163 89
all 2164
imp 2165 89
+ 263 2160
= 127 2167
imp 2168 89
all 2169
imp 2170 89
imp 2171 89
imp 2166 2172
imp 2173 89
imp 251 2174
imp 1455 2175
all 2176
all 2177
imp 2178 1551
imp 2179 89
imp 2180 89
imp 232 2181
imp 2182 89
imp 2183 89
all 2184
imp 2185 89
imp 2186 89
all 2187
imp 2188 89
= 1567 310
imp 2190 89
all 2191
imp 2192 89
imp 2193 89
imp 1566 2194
imp 2195 89
imp 2196 89
imp 2189 2197
imp 2198 89
imp 2199 89
all 2200
imp 2201 89
imp 945 2202
imp 2158 2203
imp 2204 89
imp 1518 2205
imp 2206 89
imp 2207 89
imp 2154 2208
imp 2209 89
imp 2153 393
imp 1971 393
imp 510 2175
all 2213
all 2214
imp 2215 547
imp 2216 89
imp 2217 89
imp 232 2218
imp 2219 89
imp 2220 89
all 2221
imp 2222 89
imp 2223 89
all 2224
imp 2225 89
= 8 395
imp 2227 89
all 2228
imp 2229 89
+ 748 1
= 2231 310
imp 2232 89
all 2233
imp 2234 89
imp 2235 89
imp 2230 2236
imp 2237 89
imp 2238 89
imp 2226 2239
imp 2240 89
imp 2241 89
all 2242
imp 2243 89
imp 1497 2244
imp 2158 2245
imp 2246 89
imp 2212 2247
imp 2248 89
imp 2249 89
imp 2211 2250
imp 2251 89
imp 387 305
imp 1861 89
imp 2253 2254
imp 2255 89
imp 2256 1750
imp 2252 2257
imp 2210 2258
imp 2149 2259
all 2260
all 2261
all 2262
all 2263
all 2264
all 2265
= 1511 127
imp 2267 89
all 2268
imp 2269 89
imp 1971 505
+ 1413 1
= 2272 127
imp 2273 89
imp 1976 2274
imp 2275 89
imp 2276 89
all 2277
imp 2278 89
imp 1497 2279
imp 2280 89
imp 2271 2281
imp 2282 89
imp 1515 393
imp 1517 393
imp 510 1535
all 2286
all 2287
imp 2288 547
imp 2289 89
imp 2290 89
imp 232 2291
imp 2292 89
imp 2293 89
all 2294
imp 2295 89
imp 2296 89
all 2297
imp 2298 89
imp 2299 1575
imp 2300 89
imp 2301 89
all 2302
imp 2303 89
imp 945 2304
imp 1510 2305
imp 2306 89
imp 2285 2307
imp 2308 89
imp 2309 89
imp 2284 2310
imp 2311 89
imp 1515 191
imp 399 1535
all 2314
all 2315
imp 2316 436
imp 2317 89
imp 2318 89
imp 232 2319
imp 2320 89
imp 2321 89
all 2322
imp 2323 89
imp 2324 89
all 2325
imp 2326 89
= 563 691
imp 2328 89
all 2329
imp 2330 89
imp 2331 89
imp 562 2332
imp 2333 89
imp 2334 89
imp 2327 2335
imp 2336 89
imp 2337 89
all 2338
imp 2339 89
imp 499 2340
imp 1510 2341
imp 2342 89
imp 1887 2343
imp 2344 89
imp 2345 89
imp 2313 2346
imp 2347 89
+ 1 51
= 5 2349
imp 2348 2350
imp 2312 2351
imp 2283 2352
imp 2270 2353
imp 1510 2354
all 2355
all 2356
all 2357
all 2358
all 2359
imp 1681 1777
all 2361
all 2362
all 2363
all 2364
= 217 51
imp 2366 89
all 2367
imp 2368 89
imp 2369 393
* 216 17
+ 2371 112
= 2372 0
imp 2373 393
= 217 216
imp 2375 89
all 2376
imp 2377 89
* 216 112
+ 2379 127
= 304 2380
imp 2381 89
all 2382
imp 2383 89
* 5 216
s 2385
+ 2386 1
= 2387 258
imp 2388 89
all 2389
imp 2390 89
+ 263 2385
= 127 2392
imp 2393 89
all 2394
imp 2395 89
imp 2396 89
imp 2391 2397
imp 2398 89
imp 251 2399
imp 510 2400
all 2401
all 2402
imp 2403 547
imp 2404 89
imp 2405 89
imp 232 2406
imp 2407 89
imp 2408 89
all 2409
imp 2410 89
imp 2411 89
all 2412
imp 2413 89
* 216 127
+ 2415 252
= 8 2416
imp 2417 89
all 2418
imp 2419 89
s 2416
+ 2421 1
= 2422 2385
imp 2423 89
all 2424
imp 2425 89
imp 2426 89
imp 2420 2427
imp 2428 89
imp 2429 89
imp 2414 2430
imp 2431 89
imp 2432 89
all 2433
imp 2434 89
imp 2384 2435
imp 2378 2436
imp 2437 89
imp 2374 2438
imp 2439 89
imp 2440 89
imp 2370 2441
imp 2442 89
imp 2369 191
imp 399 2400
all 2445
all 2446
imp 2447 436
imp 2448 89
imp 2449 89
imp 232 2450
imp 2451 89
imp 2452 89
all 2453
imp 2454 89
imp 2455 89
all 2456
imp 2457 89
= 563 2385
imp 2459 89
all 2460
imp 2461 89
imp 2462 89
imp 562 2463
imp 2464 89
imp 2465 89
imp 2458 2466
imp 2467 89
imp 2468 89
all 2469
imp 2470 89
imp 499 2471
imp 2378 2472
imp 2473 89
imp 1887 2474
imp 2475 89
imp 2476 89
imp 2444 2477
imp 2478 89
imp 2479 2350
imp 2443 2480
all 2481
all 2482
imp 192 2483
imp 296 2484
all 2485
all 2486
imp 503 191
imp 1404 571
imp 2489 89
imp 2490 89
all 2491
imp 2492 89
imp 499 2493
imp 495 2494
imp 2495 89
imp 1887 2496
imp 2497 89
imp 2498 89
imp 2488 2499
imp 2500 89
imp 2501 104
imp 584 2502
all 2503
all 2504
all 2505
all 2506
imp 505 89
hyp
= 2380 0
imp 2510 191
= 304 2416
imp 2512 89
all 2513
imp 2514 89
* 216 252
+ 2516 395
= 8 2517
imp 2518 89
all 2519
imp 2520 89
s 2517
+ 2522 1
= 2523 2385
imp 2524 89
all 2525
imp 2526 89
imp 2527 89
imp 2521 2528
imp 2529 89
imp 2530 89
imp 2458 2531
imp 2532 89
imp 2533 89
all 2534
imp 2535 89
imp 2515 2536
imp 2378 2537
imp 2538 89
imp 2511 2539
imp 2540 89
imp 2541 89
imp 2444 2542
imp 2543 89
imp 2544 89
all 2545
= 330 2385
imp 2547 89
all 2548
imp 2549 89
imp 2550 89
imp 451 2551
imp 2552 89
imp 2553 89
imp 2458 2554
imp 2555 89
imp 2556 89
all 2557
imp 2558 89
imp 387 2559
imp 2378 2560
imp 2561 89
imp 394 2562
imp 2563 89
imp 2564 89
imp 2444 2565
imp 2566 89
imp 2567 89
all 2568
imp 2569 89
spec 1336 216 2509
spec 2570 2372 2571
= 17 6
imp 1971 191
= 2231 2385
imp 2575 89
all 2576
imp 2577 89
imp 2578 89
imp 2230 2579
imp 2580 89
imp 2581 89
imp 2458 2582
imp 2583 89
imp 2584 89
all 2585
imp 2586 89
imp 1497 2587
imp 2378 2588
imp 2589 89
imp 2574 2590
imp 2591 89
imp 2592 89
imp 2444 2593
imp 2594 89
imp 2595 89
all 2596
spec 2570 112 2571
= 112 168
= 127 1
= 168 1
s 2349
+ 5 51
s 2603
= 2604 193
imp 2127 191
= 8 309
imp 2607 89
all 2608
imp 2609 89
= 1942 2385
imp 2611 89
all 2612
imp 2613 89
imp 2614 89
imp 2610 2615
imp 2616 89
imp 2617 89
imp 2458 2618
imp 2619 89
imp 2620 89
all 2621
imp 2622 89
imp 2132 2623
imp 2378 2624
imp 2625 89
imp 2606 2626
imp 2627 89
imp 2628 89
imp 2444 2629
imp 2630 89
= 112 193
imp 2631 2632
imp 1971 89
all 2633
imp 2634 2635
imp 2636 89
imp 2271 2637
mp 2636 2509 2509
intro 2639
intro 2640
mp 2638 2509 2641
intro 2642
dne 2643
mp 2634 2644 2509
spec 2633 1 2645
mp 2595 2646 2509
refl 17
law 2648
subst 1691 17 193 2647 2649
= 2604 1
+ 51 304
s 193
s 6
= 1 2654
= 2654 1
+ 304 51
+ 51 5
+ 2658 51
= 2659 1
+ 51 2349
+ 51 2603
= 2662 304
spec 15 1 2509
spec 14 51 2664
refl 2661
law 2666
subst 2663 2349 304 2665 2667
+ 2658 1
+ 51 8
= 2669 2670
all 2671
spec 23 51 2509
spec 2672 1 2673
spec 2671 51 2674
subst 2660 2661 2652 2668 2675
s 304
= 1 2659
+ 304 0
s 2679
+ 2658 0
s 2681
= 2682 193
add0 304
law 2684
refl 2680
law 2686
subst 2683 2679 304 2685 2687
addS 304 0
law 2689
subst 2660 2680 2677 2688 2690
refl 2657
law 2692
subst 2678 2657 2677 2691 2693
= 2654 193
= 6 1
= 1 2603
= 2603 1
+ 1 0
s 2699
+ 5 0
s 2701
= 2702 193
add0 1
law 2704
refl 2700
law 2706
subst 2703 2699 1 2705 2707
addS 1 0
law 2709
subst 2698 2700 193 2708 2710
refl 2349
law 2712
subst 2697 2349 193 2711 2713
subst 2696 2349 304 2665 2714
refl 2653
law 2716
subst 2695 193 304 2715 2717
subst 2656 2677 2657 2694 2718
subst 2656 2657 2652 2676 2719
subst 2655 2653 2652 2720 2717
refl 2602
law 2722
subst 2605 2349 304 2665 2723
subst 2651 2677 2657 2694 2724
subst 2651 2657 2652 2676 2725
subst 2651 2652 2653 2721 2726
subst 2605 193 17 2650 2727
= 168 193
= 2416 0
imp 2730 393
= 304 2517
imp 2732 89
all 2733
imp 2734 89
* 216 395
+ 2736 309
= 8 2737
imp 2738 89
all 2739
imp 2740 89
s 2737
+ 2742 1
= 2743 2385
imp 2744 89
all 2745
imp 2746 89
imp 2747 89
imp 2741 2748
imp 2749 89
imp 2750 89
imp 2414 2751
imp 2752 89
imp 2753 89
all 2754
imp 2755 89
imp 2735 2756
imp 2378 2757
imp 2758 89
imp 2731 2759
imp 2760 89
imp 2761 89
imp 2370 2762
imp 2763 89
imp 2369 505
= 2517 0
imp 2766 505
= 304 2737
imp 2768 89
all 2769
imp 2770 89
imp 1455 2400
all 2772
all 2773
imp 2774 1551
imp 2775 89
imp 2776 89
imp 232 2777
imp 2778 89
imp 2779 89
all 2780
imp 2781 89
imp 2782 89
all 2783
imp 2784 89
* 216 309
+ 2786 400
= 8 2787
imp 2788 89
all 2789
imp 2790 89
s 2787
+ 2792 1
= 2793 2385
imp 2794 89
all 2795
imp 2796 89
imp 2797 89
imp 2791 2798
imp 2799 89
imp 2800 89
imp 2785 2801
imp 2802 89
imp 2803 89
all 2804
imp 2805 89
imp 2771 2806
imp 2378 2807
imp 2808 89
imp 2767 2809
imp 2810 89
imp 2811 89
imp 2765 2812
imp 2813 89
= 17 2349
imp 2631 2815
imp 2814 2816
= 2737 0
imp 2818 393
= 304 2787
imp 2820 89
all 2821
imp 2822 89
* 216 400
+ 2824 511
= 8 2825
imp 2826 89
all 2827
imp 2828 89
s 2825
+ 2830 1
= 2831 2385
imp 2832 89
all 2833
imp 2834 89
imp 2835 89
imp 2829 2836
imp 2837 89
imp 2838 89
imp 2414 2839
imp 2840 89
imp 2841 89
all 2842
imp 2843 89
imp 2823 2844
imp 2378 2845
imp 2846 89
imp 2819 2847
imp 2848 89
imp 2849 89
imp 2370 2850
imp 2851 89
imp 2053 191
= 2077 2385
imp 2854 89
all 2855
imp 2856 89
imp 2857 89
imp 2076 2858
imp 2859 89
imp 2860 89
imp 2458 2861
imp 2862 89
imp 2863 89
all 2864
imp 2865 89
imp 2058 2866
imp 2378 2867
imp 2868 89
imp 2853 2869
imp 2870 89
imp 2871 89
imp 2444 2872
imp 2873 89
imp 2874 2350
imp 2852 2875
all 2876
+ 309 1
= 2878 51
imp 2879 89
all 2880
imp 2881 89
+ 2371 400
= 2883 0
imp 2884 393
+ 2379 511
= 304 2886
imp 2887 89
all 2888
imp 2889 89
+ 2415 1519
= 8 2891
imp 2892 89
all 2893
imp 2894 89
s 2891
+ 2896 1
= 2897 2385
imp 2898 89
all 2899
imp 2900 89
imp 2901 89
imp 2895 2902
imp 2903 89
imp 2904 89
imp 2414 2905
imp 2906 89
imp 2907 89
all 2908
imp 2909 89
imp 2890 2910
imp 2378 2911
imp 2912 89
imp 2885 2913
imp 2914 89
imp 2915 89
imp 2370 2916
imp 2917 89
imp 2918 2480
all 2919
all 2920
imp 192 2921
imp 2882 2922
spec 2486 252 2509
spec 2923 127 2924
mp 2153 2925 2509
mp 2634 2926 2509
spec 2877 5 2927
spec 2817 1 2928
mp 2764 2929 2509
mp 2595 2930 2509
refl 6
law 2932
subst 2729 5 2349 2931 2933
subst 2601 2602 168 2728 2934
imp 2766 191
imp 2458 2801
imp 2937 89
imp 2938 89
all 2939
imp 2940 89
imp 2771 2941
imp 2378 2942
imp 2943 89
imp 2936 2944
imp 2945 89
imp 2946 89
imp 2444 2947
imp 2948 89
= 127 193
imp 2949 2950
imp 2730 89
imp 2730 1517
all 2951
imp 2952 2954
imp 2955 89
imp 2953 2956
mp 2955 2509 2509
intro 2958
intro 2959
mp 2957 2509 2960
intro 2961
dne 2962
mp 2952 2963 2509
spec 2951 5 2964
mp 2764 2965 2509
subst 2600 6 168 2935 2966
mp 2599 2509 2967
intro 2968
gen 2969
mp 2597 2598 2970
intro 2971
dne 2972
mp 2573 2509 2973
intro 2974
gen 2975
mp 2546 2572 2976
intro 2977
dne 2978
mp 194 2509 2979
intro 2980
= 2372 51
= 112 1
= 51 193
imp 1517 89
= 17 193
imp 2595 2986
all 2987
imp 2985 2988
imp 2989 89
imp 2285 2990
mp 2285 2509 2509
intro 2992
intro 2993
mp 2991 2509 2994
intro 2995
dne 2996
mp 1517 2997 2509
refl 5
law 2999
subst 1710 5 0 2998 3000
refl 51
law 3002
subst 2984 0 5 3001 3003
= 6 193
imp 2369 297
imp 2510 297
imp 236 2400
all 3008
all 3009
imp 3010 343
imp 3011 89
imp 3012 89
imp 232 3013
imp 3014 89
imp 3015 89
all 3016
imp 3017 89
imp 3018 89
all 3019
imp 3020 89
imp 3021 2531
imp 3022 89
imp 3023 89
all 3024
imp 3025 89
imp 2515 3026
imp 2378 3027
imp 3028 89
imp 3007 3029
imp 3030 89
imp 3031 89
imp 3006 3032
imp 3033 89
imp 2730 191
imp 2458 2751
imp 3036 89
imp 3037 89
all 3038
imp 3039 89
imp 2735 3040
imp 2378 3041
imp 3042 89
imp 3035 3043
imp 3044 89
imp 3045 89
imp 2444 3046
imp 3047 89
imp 3048 104
imp 2764 3049
imp 2766 393
imp 2414 2801
imp 3052 89
imp 3053 89
all 3054
imp 3055 89
imp 2771 3056
imp 2378 3057
imp 3058 89
imp 3051 3059
imp 3060 89
imp 3061 89
imp 2370 3062
imp 3063 89
imp 2949 104
imp 3064 3065
all 3066
imp 2414 2466
imp 3068 89
imp 3069 89
all 3070
imp 3071 89
imp 499 3072
imp 2378 3073
imp 3074 89
imp 506 3075
imp 3076 89
imp 3077 89
imp 2370 3078
imp 3079 89
imp 2479 104
imp 3080 3081
all 3082
all 3083
spec 2506 216 2509
spec 3084 2380 3085
spec 3067 1 3086
spec 3050 0 3087
mp 2544 3088 2509
= 169 2385
imp 3090 89
all 3091
imp 3092 89
imp 3093 89
imp 204 3094
imp 3095 89
imp 3096 89
imp 3021 3097
imp 3098 89
imp 3099 89
all 3100
imp 3101 89
imp 308 3102
imp 2378 3103
imp 3104 89
imp 299 3105
imp 3106 89
imp 3107 89
imp 3006 3108
imp 3109 89
= 1 2416
refl 2380
law 3112
subst 3111 2380 51 2509 3113
= 7 216
imp 3115 89
all 3116
imp 3117 89
imp 3118 3110
spec 378 216 2509
spec 3119 51 3120
spec 92 216 2509
mp 2378 3121 3122
subst 3110 51 2380 3114 3123
mp 3034 3089 3124
refl 193
law 3126
subst 3005 1 0 3125 3127
subst 2696 51 6 3004 3128
imp 3048 2632
imp 2510 89
imp 2510 505
all 3130
imp 3131 3133
imp 3134 89
imp 3132 3135
mp 3134 2509 2509
intro 3137
intro 3138
mp 3136 2509 3139
intro 3140
dne 3141
mp 3131 3142 2509
spec 3130 1 3143
mp 2544 3144 2509
subst 2983 193 6 3129 3145
mp 2573 2509 3146
intro 3147
gen 3148
mp 2546 2572 3149
intro 3150
dne 3151
intro 3152
= 2380 1
= 1 127
imp 2104 89
all 3156
imp 3157 89
imp 1566 2600
imp 3158 3159
spec 214 112 2509
spec 3160 51 3161
mp 503 3162 2509
= 0 112
imp 3164 89
= 2 127
imp 3166 89
all 3167
imp 3168 89
= 0 1
imp 3170 89
imp 3171 308
imp 97 3172
spec 210 0 2509
spec 3173 112 3174
spec 97 112 2509
mp 3169 3175 3176
* 216 1
+ 3178 127
= 3179 0
subst 1691 17 0 2509 2649
* 216 0
+ 3182 1
= 3183 0
refl 112
law 3185
subst 3155 112 0 2509 3186
+ 3182 0
= 3188 1
+ 0 0
add0 0
law 3191
= 3188 2699
= 3182 1
+ 51 51
* 3195 0
mul0 3195
law 3197
* 1 0
= 3182 3199
= 1 3195
= 3195 1
+ 51 0
s 3203
= 3204 193
add0 51
law 3206
refl 3204
law 3208
subst 3205 3203 51 3207 3209
addS 51 0
law 3211
subst 3202 3204 216 3210 3212
refl 3195
law 3214
subst 3201 3195 216 3213 3215
refl 3182
law 3217
subst 3200 216 3195 3216 3218
subst 3194 3196 0 3198 3219
refl 3188
law 3221
subst 3193 3182 0 3220 3222
subst 3189 3190 0 3192 3223
subst 3184 0 112 3187 3224
subst 3180 0 17 3181 3225
mp 2373 2509 3226
intro 3227
refl 0
law 3229
subst 191 0 112 2509 3230
mp 1517 3228 3231
intro 3232
mp 3165 3177 3233
mp 945 3163 3234
subst 3155 112 51 3235 3186
subst 721 51 112 3236 3003
= 3179 127
+ 3182 127
= 3239 1
+ 0 112
spec 3 112 2509
+ 1 127
= 3239 3243
+ 3182 112
refl 3245
law 3246
subst 3244 3182 0 3220 3247
subst 3240 3241 112 3242 3248
subst 3238 0 17 3181 3249
subst 3154 112 51 3237 3250
mp 2982 3153 3251
mp 194 2509 3252
intro 3253
mp 2508 2981 3254
intro 3255
dne 3256
intro 3257
intro 3258
gen 3259
gen 3260
intro 3261
intro 3262
gen 3263
gen 3264
intro 3265
imp 503 89
imp 451 1750
imp 121 3268
spec 214 5 2509
spec 3269 1 3270
imp 292 89
spec 490 1 2509
spec 489 5 3273
imp 1517 191
imp 2327 1575
imp 3276 89
imp 3277 89
all 3278
imp 3279 89
imp 945 3280
imp 1510 3281
imp 3282 89
imp 3275 3283
imp 3284 89
imp 3285 89
imp 2313 3286
imp 3287 89
imp 3288 3280
imp 945 3289
imp 1510 3290
imp 2153 191
imp 399 2175
all 3293
all 3294
imp 3295 436
imp 3296 89
imp 3297 89
imp 232 3298
imp 3299 89
imp 3300 89
all 3301
imp 3302 89
imp 3303 89
all 3304
imp 3305 89
= 330 310
imp 3307 89
all 3308
imp 3309 89
imp 3310 89
imp 451 3311
imp 3312 89
imp 3313 89
imp 3306 3314
imp 3315 89
imp 3316 89
all 3317
imp 3318 89
imp 387 3319
imp 2158 3320
imp 3321 89
imp 394 3322
imp 3323 89
imp 3324 89
imp 3292 3325
imp 3326 89
imp 3327 3319
imp 387 3328
imp 2158 3329
all 3330
spec 478 112 2509
spec 3331 17 3332
spec 3291 5 3333
mp 495 3334 2509
mp 499 3335 2509
mp 584 3336 2509
= 563 127
imp 3338 89
all 3339
imp 3340 89
spec 181 112 2509
= 1567 17
imp 3343 89
all 3344
imp 3345 89
= 1567 5
imp 3347 89
all 3348
imp 3349 89
imp 108 3350
imp 3346 3351
= 2231 17
imp 3353 89
all 3354
imp 3355 89
= 2231 5
imp 3357 89
all 3358
imp 3359 89
imp 108 3360
imp 3356 3361
all 3362
spec 125 329 2509
spec 3363 1 3364
spec 3352 112 3365
imp 2189 2239
imp 3367 89
imp 3368 89
all 3369
imp 3370 89
imp 1497 3371
imp 2158 3372
imp 3373 89
imp 2271 3374
imp 3375 89
imp 3376 89
imp 2154 3377
imp 3378 89
= 330 127
imp 3380 89
all 3381
imp 3382 89
imp 1562 3350
imp 3383 3384
imp 3379 3385
imp 1497 3386
imp 2158 3387
= 217 309
imp 3389 89
all 3390
imp 3391 89
imp 2882 1517
= 169 511
imp 3394 89
all 3395
imp 3396 89
imp 3397 1937
all 3398
all 3399
* 1941 5
s 3401
= 330 3402
imp 3403 89
all 3404
imp 3405 89
* 1 3402
+ 3407 112
= 17 3408
imp 3409 89
all 3410
imp 3411 89
imp 3412 89
imp 3406 3413
imp 3414 89
imp 3415 89
imp 3400 3416
imp 3417 89
imp 3418 89
imp 232 3419
imp 3420 89
imp 3421 89
all 3422
imp 3423 89
imp 3424 89
all 3425
imp 3426 89
= 1942 401
imp 3428 89
all 3429
imp 3430 89
imp 3431 89
imp 2610 3432
imp 3433 89
imp 3434 89
imp 3427 3435
imp 3436 89
imp 3437 89
all 3438
imp 3439 89
imp 2132 3440
imp 3392 3441
imp 3442 89
imp 2128 3443
imp 3444 89
imp 3445 89
imp 3393 3446
imp 3447 89
= 563 17
imp 3449 89
all 3450
imp 3451 89
imp 3306 3360
imp 3452 3453
imp 3448 3454
imp 2132 3455
imp 3392 3456
all 3457
imp 2053 505
imp 2030 2085
imp 3460 89
imp 3461 89
all 3462
imp 3463 89
imp 2058 3464
imp 1999 3465
imp 3466 89
imp 3459 3467
imp 3468 89
imp 3469 89
imp 1995 3470
imp 3471 89
imp 399 1937
all 3473
all 3474
imp 3475 436
imp 3476 89
imp 3477 89
imp 232 3478
imp 3479 89
imp 3480 89
all 3481
imp 3482 89
imp 3483 89
all 3484
imp 3485 89
= 1942 5
imp 3487 89
all 3488
imp 3489 89
imp 3486 3490
imp 1592 3491
imp 3472 3492
imp 2058 3493
imp 1999 3494
all 3495
all 3496
= 217 511
imp 3498 89
all 3499
imp 3500 89
+ 511 1
= 3502 51
imp 3503 89
all 3504
imp 3505 89
imp 3506 505
v n14
* 5 3508
s 3509
+ 3510 1
= 3511 258
imp 3512 89
all 3513
imp 3514 89
+ 263 3509
= 127 3516
imp 3517 89
all 3518
imp 3519 89
imp 3520 89
imp 3515 3521
imp 3522 89
imp 251 3523
imp 1455 3524
all 3525
all 3526
imp 3527 1551
imp 3528 89
imp 3529 89
imp 232 3530
imp 3531 89
imp 3532 89
all 3533
imp 3534 89
imp 3535 89
all 3536
imp 3537 89
= 1567 1520
imp 3539 89
all 3540
imp 3541 89
imp 3542 89
imp 1566 3543
imp 3544 89
imp 3545 89
imp 3538 3546
imp 3547 89
imp 3548 89
all 3549
imp 3550 89
imp 945 3551
imp 3501 3552
imp 3553 89
imp 1518 3554
imp 3555 89
imp 3556 89
imp 3507 3557
imp 3558 89
imp 399 2016
all 3560
all 3561
imp 3562 436
imp 3563 89
imp 3564 89
imp 232 3565
imp 3566 89
imp 3567 89
all 3568
imp 3569 89
imp 3570 89
all 3571
imp 3572 89
imp 3573 1596
imp 1592 3574
imp 3559 3575
imp 945 3576
imp 3501 3577
all 3578
all 3579
all 3580
spec 1605 127 2509
spec 3581 112 3582
spec 3497 5 3583
spec 3458 17 3584
spec 3388 1 3585
mp 1510 3586 2509
mp 945 3587 2509
mp 2312 3588 2509
mp 1201 3589 2509
mp 558 3590 2509
mp 1596 3366 3591
mp 562 3592 2509
mp 3341 3342 3593
intro 3594
mp 567 2509 2509
intro 3596
intro 3597
mp 569 2509 3598
intro 3599
dne 3600
mp 567 3595 3601
intro 3602
mp 562 2509 2509
intro 3604
intro 3605
mp 569 2509 3606
intro 3607
dne 3608
mp 562 3603 3609
intro 3610
mp 570 2509 2509
intro 3612
intro 3613
mp 572 2509 3614
intro 3615
dne 3616
mp 570 3611 3617
intro 3618
mp 558 2509 2509
intro 3620
intro 3621
mp 572 2509 3622
intro 3623
dne 3624
mp 558 3619 3625
intro 3626
mp 573 3627 2509
mp 89 2509 3628
intro 3629
gen 3630
mp 575 3337 3631
intro 3632
dne 3633
intro 3634
mp 3272 3274 3635
mp 108 3271 3636
= 330 5
imp 3638 89
all 3639
imp 3640 89
imp 3641 89
imp 3642 451
spec 490 5 2509
spec 3643 1 3644
spec 3291 1 3333
mp 495 3646 2509
mp 499 3647 2509
mp 2501 3648 2509
imp 2153 1517
imp 3397 2175
all 3651
all 3652
imp 3653 3416
imp 3654 89
imp 3655 89
imp 232 3656
imp 3657 89
imp 3658 89
all 3659
imp 3660 89
imp 3661 89
all 3662
imp 3663 89
imp 3664 2239
imp 3665 89
imp 3666 89
all 3667
imp 3668 89
imp 1497 3669
imp 2158 3670
imp 3671 89
imp 1972 3672
imp 3673 89
imp 3674 89
imp 3650 3675
imp 3676 89
imp 2299 3350
imp 840 3678
imp 3677 3679
imp 1497 3680
imp 2158 3681
imp 2882 1971
imp 2127 1971
= 330 1945
imp 3685 89
all 3686
imp 3687 89
+ 1950 112
= 17 3689
imp 3690 89
all 3691
imp 3692 89
imp 3693 89
imp 3688 3694
imp 3695 89
imp 3696 89
imp 1940 3697
imp 3698 89
imp 3699 89
imp 232 3700
imp 3701 89
imp 3702 89
all 3703
imp 3704 89
imp 3705 89
all 3706
imp 3707 89
imp 3708 3435
imp 3709 89
imp 3710 89
all 3711
imp 3712 89
imp 2132 3713
imp 3392 3714
imp 3715 89
imp 3684 3716
imp 3717 89
imp 3718 89
imp 3683 3719
imp 3720 89
imp 3346 3453
imp 3721 3722
imp 2132 3723
imp 3392 3724
all 3725
spec 3497 17 3583
spec 3726 5 3727
spec 3682 1 3728
mp 1510 3729 2509
mp 945 3730 2509
mp 1588 3731 2509
mp 1592 3732 2509
mp 1404 3733 2509
mp 1596 3366 3734
mp 562 3735 2509
mp 3341 3342 3736
intro 3737
mp 567 3738 3601
intro 3739
mp 562 3740 3609
intro 3741
mp 2489 2509 3614
intro 3743
dne 3744
mp 570 3742 3745
intro 3746
mp 1404 2509 2509
intro 3748
intro 3749
mp 2489 2509 3750
intro 3751
dne 3752
mp 1404 3747 3753
intro 3754
mp 2490 3755 2509
mp 89 2509 3756
intro 3757
gen 3758
mp 2492 3649 3759
intro 3760
dne 3761
intro 3762
mp 488 3645 3763
mp 204 3637 3764
intro 3765
= 0 17
imp 3767 89
= 2 112
imp 3769 89
all 3770
imp 3771 89
spec 3173 17 3174
spec 97 17 2509
mp 3772 3773 3774
subst 191 0 17 2509 3230
mp 505 2509 3776
intro 3777
mp 3768 3775 3778
mp 499 3766 3779
intro 3780
imp 3158 89
imp 3782 1742
spec 486 112 2509
spec 3783 51 3784
mp 3267 3785 2509
mp 495 3781 3786
mp 104 2509 3787
intro 3788
= 1 5
= 304 253
imp 3791 89
all 3792
imp 3793 89
imp 3794 89
imp 1306 3795
imp 3796 89
imp 3797 89
imp 1404 3798
imp 3799 89
imp 3800 89
all 3801
imp 3802 89
imp 1302 3803
imp 495 3804
imp 3805 89
imp 1862 3806
imp 3807 89
imp 3808 89
imp 2488 3809
imp 3810 89
= 304 691
imp 3812 89
all 3813
imp 3814 89
imp 3815 89
imp 1306 3816
imp 3817 89
imp 3818 89
imp 2327 3819
imp 3820 89
imp 3821 89
all 3822
imp 3823 89
imp 1302 3824
imp 1510 3825
imp 3826 89
imp 1862 3827
imp 3828 89
imp 3829 89
imp 2313 3830
imp 3831 89
imp 3832 191
spec 1885 112 2509
spec 3833 1 3834
= 169 691
imp 3836 89
all 3837
imp 3838 89
imp 3839 89
imp 204 3840
imp 3841 89
imp 3842 89
imp 2299 3843
imp 3844 89
imp 3845 89
all 3846
imp 3847 89
imp 308 3848
imp 1510 3849
imp 3850 89
imp 855 3851
imp 3852 89
imp 3853 89
imp 2284 3854
imp 3855 89
subst 3856 17 0 2509 2509
mp 3811 3835 3857
refl 1
law 3859
subst 3790 1 0 3858 3860
imp 297 393
imp 558 3798
imp 3863 89
imp 3864 89
all 3865
imp 3866 89
imp 1302 3867
imp 495 3868
imp 3869 89
imp 3862 3870
imp 3871 89
imp 3872 89
imp 504 3873
imp 3874 89
spec 3833 5 3834
imp 191 505
imp 1562 3843
imp 3878 89
imp 3879 89
all 3880
imp 3881 89
imp 308 3882
imp 1510 3883
imp 3884 89
imp 3877 3885
imp 3886 89
imp 3887 89
imp 1516 3888
imp 3889 89
subst 3890 17 0 2509 2509
mp 3875 3876 3891
subst 1750 0 1 3861 3892
mp 104 2509 3893
intro 3894
mp 2508 3789 3895
intro 3896
dne 3897
mp 104 2509 3898
intro 3899
imp 3288 191
imp 1515 3901
imp 3327 191
imp 2153 3903
all 3904
spec 1854 112 2509
spec 3905 17 3906
spec 3902 1 3907
mp 503 3908 2509
mp 2501 3909 2509
subst 3790 1 0 3910 3860
spec 3902 5 3907
mp 503 3912 2509
mp 584 3913 2509
subst 1750 0 1 3911 3914
mp 104 2509 3915
intro 3916
mp 3267 3900 3917
intro 3918
dne 3919
intro 3920
intro 3921
gen 3922
gen 3923
gen 3924
gen 3925
mp 2507 3266 3926
intro 3927
= 216 0
imp 3929 505
= 304 216
imp 3931 89
all 3932
imp 3933 89
+ 2379 1
= 3935 2380
imp 3936 89
imp 3118 3937
imp 3938 89
imp 3939 89
all 3940
imp 3941 89
imp 3934 3942
imp 3943 89
imp 3930 3944
imp 3945 89
= 217 2380
imp 3947 89
all 3948
imp 3949 89
= 217 2416
imp 3951 89
all 3952
imp 3953 89
imp 3929 1517
+ 2415 1
= 3956 2416
imp 3957 89
imp 3118 3958
imp 3959 89
imp 3960 89
all 3961
imp 3962 89
imp 3934 3963
imp 3964 89
imp 3955 3965
imp 3966 89
imp 2785 2531
imp 3968 89
imp 3969 89
all 3970
imp 3971 89
imp 2515 3972
imp 2378 3973
imp 3974 89
imp 3132 3975
imp 3976 89
imp 3977 89
imp 2765 3978
imp 3979 89
= 1567 2385
imp 3981 89
all 3982
imp 3983 89
imp 3984 89
imp 1566 3985
imp 3986 89
imp 3987 89
imp 2458 3988
imp 3989 89
imp 3990 89
all 3991
imp 3992 89
imp 945 3993
imp 2378 3994
imp 3995 89
imp 3275 3996
imp 3997 89
imp 3998 89
imp 2444 3999
imp 4000 89
imp 4001 2815
imp 3980 4002
imp 3967 4003
imp 3954 4004
imp 2378 4005
= 217 2517
imp 4007 89
all 4008
imp 4009 89
imp 3929 1971
+ 2516 1
= 4012 2517
imp 4013 89
imp 3118 4014
imp 4015 89
imp 4016 89
all 4017
imp 4018 89
imp 3934 4019
imp 4020 89
imp 4011 4021
imp 4022 89
imp 2595 2350
imp 2764 4024
imp 4023 4025
imp 4010 4026
imp 2378 4027
all 4028
= 217 2737
imp 4030 89
all 4031
imp 4032 89
= 3935 2737
imp 4034 89
imp 3118 4035
imp 4036 89
imp 4037 89
all 4038
imp 4039 89
imp 3934 4040
imp 4041 89
imp 3930 4042
imp 4043 89
imp 3064 2480
imp 4044 4045
imp 4033 4046
imp 2378 4047
all 4048
all 4049
= 3935 127
imp 4051 89
imp 3118 4052
imp 4053 89
imp 4054 89
all 4055
imp 4056 89
imp 3934 4057
imp 4058 89
imp 3930 4059
imp 4060 89
imp 2414 3988
imp 4062 89
imp 4063 89
all 4064
imp 4065 89
imp 945 4066
imp 2378 4067
imp 4068 89
imp 2285 4069
imp 4070 89
imp 4071 89
imp 2370 4072
imp 4073 89
imp 4074 2480
imp 4061 4075
imp 495 4076
imp 2378 4077
all 4078
all 4079
all 4080
spec 2359 216 2509
spec 4081 2372 4082
spec 4050 17 4083
spec 4029 5 4084
spec 4006 1 4085
mp 2378 4086 3122
* 216 51
+ 4088 1
= 4089 2380
imp 4090 89
all 4091
imp 4092 89
= 217 4088
imp 4094 89
all 4095
imp 4096 89
= 4089 5
imp 4098 89
all 4099
imp 4100 89
imp 4101 1253
imp 4097 4102
imp 108 1253
imp 303 4104
all 4105
spec 125 216 2509
spec 4106 4088 4107
spec 4103 2372 4108
= 216 4088
= 216 1
imp 4111 1253
spec 110 216 2509
spec 4112 4088 4113
= 1 4088
= 4088 1
* 3195 51
= 4117 1
* 51 51
+ 4119 4119
= 4120 1
+ 51 4119
= 4122 304
spec 56 51 2509
refl 4122
law 4125
subst 4123 4119 51 4124 4126
+ 1 4119
= 4120 4128
refl 4120
law 4130
subst 4129 4119 51 4124 4131
subst 4121 4122 3195 4127 4132
* 3195 1
+ 55 55
= 4134 4135
* 2658 1
+ 55 59
= 4137 4138
all 4139
spec 80 51 2509
spec 4140 51 4141
spec 4136 51 4142
subst 4118 4120 3195 4133 4143
= 4088 52
refl 4088
law 4146
subst 4145 216 3195 3216 4147
subst 4116 4117 3195 4144 4148
subst 4115 4088 3195 4149 4147
subst 4111 3195 4088 4150 3216
mp 4110 4114 4151
mp 4097 4109 4152
+ 2380 1
= 4154 2380
imp 4155 89
all 4156
imp 4157 89
= 4089 2416
imp 4159 89
all 4160
imp 4161 89
+ 2416 1
= 4163 5
imp 4164 89
all 4165
imp 4166 89
imp 4167 4101
imp 4162 4168
= 4089 17
imp 4170 89
all 4171
imp 4172 89
imp 108 4101
imp 4173 4174
all 4175
spec 125 4088 2509
spec 4176 2372 4177
spec 4169 2372 4178
all 3937
imp 4180 89
= 4089 2379
imp 4182 89
all 4183
imp 4184 89
= 4089 2415
imp 4186 89
all 4187
imp 4188 89
= 3956 5
imp 4190 89
all 4191
imp 4192 89
imp 4193 4101
imp 4189 4194
spec 4176 2371 4177
spec 4195 2372 4196
= 4089 1614
imp 4198 89
all 4199
imp 4200 89
imp 308 4201
imp 2378 4202
+ 2371 1
= 4204 1614
imp 4205 89
all 4206
imp 4207 89
imp 108 4208
imp 2378 4209
all 4210
= 4204 148
imp 4212 89
all 4213
imp 4214 89
imp 108 4215
imp 383 4216
all 4217
all 4218
spec 157 216 2509
spec 4219 216 4220
spec 4211 51 4221
spec 4203 17 4222
mp 2378 4223 3122
mp 499 4224 3779
mp 4185 4197 4225
+ 2379 0
+ 4227 1
= 4228 2380
imp 4229 89
all 4230
imp 4231 89
= 3935 4227
imp 4233 89
all 4234
imp 4235 89
+ 2415 0
= 3956 4237
imp 4238 89
all 4239
imp 4240 89
+ 4237 1
= 4242 5
imp 4243 89
all 4244
imp 4245 89
imp 4246 4193
imp 4241 4247
= 4012 17
imp 4249 89
all 4250
imp 4251 89
= 4012 5
imp 4253 89
all 4254
imp 4255 89
imp 108 4256
imp 4252 4257
all 4258
+ 2371 0
spec 125 2371 2509
spec 4259 4260 4261
spec 4248 2372 4262
= 2371 4260
= 2379 1
imp 4265 4193
spec 110 2371 2509
spec 4266 4260 4267
+ 17 17
= 1 4227
= 4227 1
+ 4269 0
add0 4269
law 4273
= 4227 2699
* 3195 17
* 3195 112
= 4277 1
* 51 17
+ 4279 4279
* 51 112
+ 4281 4281
= 4282 1
+ 17 4279
+ 112 4281
= 4285 113
spec 56 17 2509
refl 4284
law 4288
subst 4286 4279 17 4287 4289
+ 1 4281
= 4282 4291
refl 4280
law 4293
subst 4292 4279 17 4287 4294
subst 4283 4284 4269 4290 4295
spec 4136 17 4142
subst 4278 4280 4269 4296 4297
= 2379 798
refl 2371
law 4300
subst 4299 216 3195 3216 4301
subst 4265 4276 4269 4298 4302
refl 4260
law 4304
subst 4275 2371 4269 4303 4305
subst 4271 4272 4269 4274 4306
subst 4270 4260 4269 4307 4305
subst 4265 4269 4260 4308 4303
mp 4264 4268 4309
mp 4236 4263 4310
= 4242 2416
imp 4312 89
all 4313
imp 4314 89
imp 4167 4246
imp 4315 4316
+ 2516 0
+ 4318 1
= 4319 17
imp 4320 89
all 4321
imp 4322 89
= 4319 5
imp 4324 89
all 4325
imp 4326 89
imp 108 4327
imp 4323 4328
all 4329
spec 125 4260 2509
spec 4330 2372 4331
spec 4317 2372 4332
= 3935 2379
imp 4334 89
all 4335
imp 4336 89
= 3956 2415
imp 4338 89
all 4339
imp 4340 89
+ 2415 5
= 4242 4342
imp 4343 89
all 4344
imp 4345 89
imp 97 4346
imp 4341 4347
= 4012 2516
imp 4349 89
all 4350
imp 4351 89
+ 2516 17
+ 4353 1
+ 2516 5
= 4354 4355
imp 4356 89
all 4357
imp 4358 89
imp 108 4359
imp 4352 4360
all 4361
+ 2736 1
= 4363 112
imp 4364 89
all 4365
imp 4366 89
+ 2736 17
+ 4368 1
= 4369 135
imp 4370 89
all 4371
imp 4372 89
imp 108 4373
imp 4367 4374
all 4375
all 4376
spec 144 2371 2509
spec 4377 2371 4378
spec 4362 0 4379
spec 4348 112 4380
spec 92 2371 2509
mp 4337 4381 4382
mp 3169 4383 3176
mp 4232 4333 4384
= 2372 2372
imp 3154 4167
spec 110 2372 2509
spec 4387 2372 4388
refl 2372
law 4390
mp 4386 4389 4391
mp 4158 4385 4392
mp 4232 4311 4393
mp 4181 4226 4394
mp 4093 4179 4395
mp 4158 4396 4392
mp 4093 4153 4397
mp 3950 4087 4398
= 563 216
imp 4400 89
all 4401
imp 4402 89
imp 4386 89
imp 4403 4404
imp 4405 89
imp 3939 3967
+ 1614 1
= 4408 2416
imp 4409 89
imp 3118 4410
imp 4411 89
imp 3929 393
= 4204 2517
imp 4414 89
imp 3118 4415
imp 4416 89
imp 4417 89
all 4418
imp 4419 89
imp 3934 4420
imp 4421 89
imp 4413 4422
imp 4423 89
imp 4412 4424
all 4425
= 1677 2517
imp 4427 89
imp 1000 4428
imp 4429 89
= 1766 2737
imp 4431 89
imp 1765 4432
imp 4433 89
imp 4434 89
all 4435
imp 4436 89
imp 499 4437
imp 4438 89
imp 506 4439
imp 4440 89
imp 4430 4441
all 4442
all 4443
spec 2364 2372 2509
spec 4444 216 4445
spec 4426 17 4446
spec 4407 112 4447
= 1567 6
imp 4449 89
all 4450
imp 4451 89
imp 3158 4452
spec 175 112 2509
spec 4453 51 4454
mp 503 4455 2509
mp 4403 2509 4456
mp 4386 4457 4391
intro 4458
mp 4406 4448 4459
mp 3946 4399 4460
mp 2443 4461 2509
mp 2479 4462 2509
intro 4463
intro 4464
gen 4465
gen 4466
intro 4467
intro 4468
gen 4469
gen 4470
mp 2487 3928 4471
intro 4472
imp 308 3171
spec 189 0 2509
spec 4474 17 4475
imp 186 308
imp 1259 4477
imp 108 308
imp 387 4479
all 4480
spec 125 51 2509
spec 4481 193 4482
spec 4478 17 4483
imp 97 483
spec 175 0 2509
spec 4485 1 4486
spec 97 1 2509
mp 97 4487 4488
mp 483 4484 4489
mp 1000 2509 2509
intro 4491
intro 4492
mp 1680 2509 4493
intro 4494
dne 4495
mp 1000 4490 4496
mp 499 4476 4497
mp 3767 4498 3181
intro 4499
dne 4500
intro 4501
mp 506 2509 4502
spec 1771 1 2509
mp 1681 4504 2509
intro 4505
intro 4506
mp 1774 4503 4507
intro 4508
intro 4509
gen 4510
gen 4511
gen 4512
gen 4513
mp 2365 4473 4514
intro 4515
imp 499 384
imp 392 89
imp 4517 4518
imp 4519 89
imp 4520 89
all 4521
= 25 127
imp 4523 89
all 4524
imp 4525 89
imp 4526 448
= 128 17
imp 4528 89
all 4529
imp 4530 89
imp 4531 191
imp 4532 89
imp 4527 4533
imp 4534 89
imp 4535 89
all 4536
imp 4537 89
spec 1346 5 2509
spec 4538 51 4539
= 17 2603
= 2658 1
+ 17 51
= 1 4543
= 25 42
spec 15 5 2509
spec 4545 51 4546
refl 2603
law 4548
subst 4544 2603 2658 4547 4549
= 2658 304
imp 2226 2197
imp 4552 89
imp 4553 89
all 4554
imp 4555 89
imp 945 4556
imp 2158 4557
imp 4558 89
imp 2285 4559
imp 4560 89
imp 4561 89
imp 2211 4562
imp 4563 89
imp 2053 1971
= 7 400
imp 4566 89
all 4567
imp 4568 89
* 309 252
+ 4570 1
= 4571 395
imp 4572 89
imp 4569 4573
imp 4574 89
imp 4575 89
all 4576
imp 4577 89
imp 2058 4578
imp 4579 89
imp 4565 4580
imp 4581 89
imp 2882 505
imp 1455 1937
all 4584
all 4585
imp 4586 1551
imp 4587 89
imp 4588 89
imp 232 4589
imp 4590 89
imp 4591 89
all 4592
imp 4593 89
imp 4594 89
all 4595
imp 4596 89
= 2231 401
imp 4598 89
all 4599
imp 4600 89
imp 4601 89
imp 2230 4602
imp 4603 89
imp 4604 89
imp 4597 4605
imp 4606 89
imp 4607 89
all 4608
imp 4609 89
imp 1497 4610
imp 3392 4611
imp 4612 89
imp 2271 4613
imp 4614 89
imp 4615 89
imp 4583 4616
imp 4617 89
imp 945 496
imp 2488 89
imp 4619 4620
imp 4621 89
imp 4622 1750
imp 3448 4623
imp 4618 4624
imp 4582 4625
= 309 0
imp 4627 2127
= 304 400
imp 4629 89
all 4630
imp 4631 89
= 7 511
imp 4633 89
all 4634
imp 4635 89
* 400 395
+ 4637 1
= 4638 309
imp 4639 89
imp 4636 4640
imp 4641 89
imp 4642 89
all 4643
imp 4644 89
imp 4632 4645
imp 4646 89
imp 4628 4647
imp 4648 89
imp 1994 1517
imp 3397 2016
all 4651
all 4652
imp 4653 3416
imp 4654 89
imp 4655 89
imp 232 4656
imp 4657 89
imp 4658 89
all 4659
imp 4660 89
imp 4661 89
all 4662
imp 4663 89
= 1942 512
imp 4665 89
all 4666
imp 4667 89
imp 4668 89
imp 2610 4669
imp 4670 89
imp 4671 89
imp 4664 4672
imp 4673 89
imp 4674 89
all 4675
imp 4676 89
imp 2132 4677
imp 1999 4678
imp 4679 89
imp 2128 4680
imp 4681 89
imp 4682 89
imp 4650 4683
imp 4684 89
imp 2256 2983
imp 2098 4686
imp 4685 4687
imp 4649 4688
all 4689
= 400 0
imp 4691 2053
= 304 511
imp 4693 89
all 4694
imp 4695 89
= 7 1519
imp 4697 89
all 4698
imp 4699 89
* 511 309
+ 4701 1
= 4702 400
imp 4703 89
imp 4700 4704
imp 4705 89
imp 4706 89
all 4707
imp 4708 89
imp 4696 4709
imp 4710 89
imp 4692 4711
imp 4712 89
= 2077 1520
imp 4714 89
all 4715
imp 4716 89
imp 4717 89
imp 2076 4718
imp 4719 89
imp 4720 89
imp 3538 4721
imp 4722 89
imp 4723 89
all 4724
imp 4725 89
imp 2058 4726
imp 3501 4727
imp 4728 89
imp 3459 4729
imp 4730 89
imp 4731 89
imp 3507 4732
imp 4733 89
imp 3506 393
imp 4627 393
imp 510 3524
all 4737
all 4738
imp 4739 547
imp 4740 89
imp 4741 89
imp 232 4742
imp 4743 89
imp 4744 89
all 4745
imp 4746 89
imp 4747 89
all 4748
imp 4749 89
= 8 511
imp 4751 89
all 4752
imp 4753 89
s 511
+ 4755 1
= 4756 1520
imp 4757 89
all 4758
imp 4759 89
imp 4760 89
imp 4754 4761
imp 4762 89
imp 4763 89
imp 4750 4764
imp 4765 89
imp 4766 89
all 4767
imp 4768 89
imp 4632 4769
imp 3501 4770
imp 4771 89
imp 4736 4772
imp 4773 89
imp 4774 89
imp 4735 4775
imp 4776 89
imp 4777 2257
imp 4734 4778
imp 4713 4779
all 4780
all 4781
= 511 0
imp 4783 1517
= 304 1519
imp 4785 89
all 4786
imp 4787 89
= 7 2159
imp 4789 89
all 4790
imp 4791 89
* 1519 127
+ 4793 1
= 4794 511
imp 4795 89
imp 4792 4796
imp 4797 89
imp 4798 89
all 4799
imp 4800 89
imp 4788 4801
imp 4802 89
imp 4784 4803
imp 4804 89
+ 1519 1
= 4806 51
imp 4807 89
all 4808
imp 4809 89
imp 4810 505
= 217 1519
imp 4812 89
all 4813
imp 4814 89
v n15
* 5 4816
s 4817
+ 4818 1
= 4819 258
imp 4820 89
all 4821
imp 4822 89
+ 263 4817
= 127 4824
imp 4825 89
all 4826
imp 4827 89
imp 4828 89
imp 4823 4829
imp 4830 89
imp 251 4831
imp 1455 4832
all 4833
all 4834
imp 4835 1551
imp 4836 89
imp 4837 89
imp 232 4838
imp 4839 89
imp 4840 89
all 4841
imp 4842 89
imp 4843 89
all 4844
imp 4845 89
= 1567 2160
imp 4847 89
all 4848
imp 4849 89
imp 4850 89
imp 1566 4851
imp 4852 89
imp 4853 89
imp 4846 4854
imp 4855 89
imp 4856 89
all 4857
imp 4858 89
imp 945 4859
imp 4815 4860
imp 4861 89
imp 1518 4862
imp 4863 89
imp 4864 89
imp 4811 4865
imp 4866 89
imp 4810 393
imp 4691 393
imp 510 4832
all 4870
all 4871
imp 4872 547
imp 4873 89
imp 4874 89
imp 232 4875
imp 4876 89
imp 4877 89
all 4878
imp 4879 89
imp 4880 89
all 4881
imp 4882 89
= 8 1519
imp 4884 89
all 4885
imp 4886 89
s 1519
+ 4888 1
= 4889 2160
imp 4890 89
all 4891
imp 4892 89
imp 4893 89
imp 4887 4894
imp 4895 89
imp 4896 89
imp 4883 4897
imp 4898 89
imp 4899 89
all 4900
imp 4901 89
imp 4696 4902
imp 4815 4903
imp 4904 89
imp 4869 4905
imp 4906 89
imp 4907 89
imp 4868 4908
imp 4909 89
imp 4910 2257
imp 4867 4911
imp 4805 4912
all 4913
all 4914
all 4915
= 1519 0
imp 4917 1517
= 304 2159
imp 4919 89
all 4920
imp 4921 89
= 7 1921
imp 4923 89
all 4924
imp 4925 89
* 2159 127
+ 4927 1
= 4928 252
imp 4929 89
imp 4926 4930
imp 4931 89
imp 4932 89
all 4933
imp 4934 89
imp 4922 4935
imp 4936 89
imp 4918 4937
imp 4938 89
+ 2159 1
= 4940 51
imp 4941 89
all 4942
imp 4943 89
imp 4944 505
= 217 2159
imp 4946 89
all 4947
imp 4948 89
v n16
* 5 4950
s 4951
+ 4952 1
= 4953 258
imp 4954 89
all 4955
imp 4956 89
+ 263 4951
= 127 4958
imp 4959 89
all 4960
imp 4961 89
imp 4962 89
imp 4957 4963
imp 4964 89
imp 251 4965
imp 1455 4966
all 4967
all 4968
imp 4969 1551
imp 4970 89
imp 4971 89
imp 232 4972
imp 4973 89
imp 4974 89
all 4975
imp 4976 89
imp 4977 89
all 4978
imp 4979 89
= 1567 1922
imp 4981 89
all 4982
imp 4983 89
imp 4984 89
imp 1566 4985
imp 4986 89
imp 4987 89
imp 4980 4988
imp 4989 89
imp 4990 89
all 4991
imp 4992 89
imp 945 4993
imp 4949 4994
imp 4995 89
imp 1518 4996
imp 4997 89
imp 4998 89
imp 4945 4999
imp 5000 89
imp 4944 393
imp 510 4966
all 5003
all 5004
imp 5005 547
imp 5006 89
imp 5007 89
imp 232 5008
imp 5009 89
imp 5010 89
all 5011
imp 5012 89
imp 5013 89
all 5014
imp 5015 89
= 2231 1922
imp 5017 89
all 5018
imp 5019 89
imp 5020 89
imp 2230 5021
imp 5022 89
imp 5023 89
imp 5016 5024
imp 5025 89
imp 5026 89
all 5027
imp 5028 89
imp 1497 5029
imp 4949 5030
imp 5031 89
imp 2212 5032
imp 5033 89
imp 5034 89
imp 5002 5035
imp 5036 89
imp 5037 2257
imp 5001 5038
imp 4939 5039
all 5040
all 5041
all 5042
all 5043
spec 2265 252 2509
spec 5044 127 5045
spec 4916 112 5046
spec 4782 5 5047
spec 4690 17 5048
spec 4626 1 5049
mp 2149 5050 2509
mp 4564 5051 2509
mp 3379 5052 2509
mp 4520 5053 2509
subst 1710 5 1 5054 3000
refl 304
law 5056
subst 4551 1 5 5055 5057
subst 4542 2658 2603 4550 5058
= 1 2658
mp 4517 2509 2509
intro 5061
intro 5062
mp 4519 2509 5063
intro 5064
dne 5065
= 2099 252
imp 5067 89
all 5068
imp 5069 89
= 2878 395
imp 5071 89
all 5072
imp 5073 89
imp 2882 191
imp 3486 3435
imp 5076 89
imp 5077 89
all 5078
imp 5079 89
imp 2132 5080
imp 3392 5081
imp 5082 89
imp 2606 5083
imp 5084 89
imp 5085 89
imp 5075 5086
imp 5087 89
imp 5088 308
imp 5074 5089
imp 3392 5090
= 1990 17
imp 5092 89
all 5093
imp 5094 89
imp 1994 191
= 330 512
imp 5097 89
all 5098
imp 5099 89
imp 5100 89
imp 451 5101
imp 5102 89
imp 5103 89
imp 3573 5104
imp 5105 89
imp 5106 89
all 5107
imp 5108 89
imp 387 5109
imp 1999 5110
imp 5111 89
imp 394 5112
imp 5113 89
imp 5114 89
imp 5096 5115
imp 5116 89
imp 5117 308
imp 5095 5118
imp 1999 5119
all 5120
spec 1646 252 2509
spec 5121 127 5122
spec 5091 17 5123
mp 2158 5124 2509
mp 5070 5125 2509
mp 3379 5126 2509
mp 499 5066 5127
subst 5060 304 17 5128 5057
subst 2983 304 2603 5059 5129
mp 4541 2509 5130
intro 5131
gen 5132
mp 4522 4540 5133
intro 5134
dne 5135
intro 5136
intro 5137
intro 5138
intro 5139
intro 5140
gen 5141
gen 5142
gen 5143
gen 5144
gen 5145
mp 2360 4516 5146
intro 5147
imp 1610 1535
all 5149
all 5150
= 2077 1615
imp 5152 89
all 5153
imp 5154 89
+ 1620 400
= 17 5156
imp 5157 89
all 5158
imp 5159 89
imp 5160 89
imp 5155 5161
imp 5162 89
imp 5163 89
imp 5151 5164
imp 5165 89
imp 5166 89
imp 232 5167
imp 5168 89
imp 5169 89
all 5170
imp 5171 89
imp 5172 89
all 5173
imp 5174 89
imp 1610 2175
all 5176
all 5177
= 4756 1615
imp 5179 89
all 5180
imp 5181 89
+ 1620 511
= 17 5183
imp 5184 89
all 5185
imp 5186 89
imp 5187 89
imp 5182 5188
imp 5189 89
imp 5190 89
imp 5178 5191
imp 5192 89
imp 5193 89
imp 232 5194
imp 5195 89
imp 5196 89
all 5197
imp 5198 89
imp 5199 89
all 5200
imp 5201 89
imp 3427 4605
imp 5203 89
imp 5204 89
all 5205
imp 5206 89
imp 1497 5207
imp 3392 5208
imp 5209 89
imp 1972 5210
imp 5211 89
imp 5212 89
imp 3393 5213
imp 5214 89
imp 2127 505
imp 4597 3435
imp 5217 89
imp 5218 89
all 5219
imp 5220 89
imp 2132 5221
imp 3392 5222
imp 5223 89
imp 5216 5224
imp 5225 89
imp 5226 89
imp 4583 5227
imp 5228 89
imp 4520 2983
imp 5229 5230
imp 5215 5231
imp 4582 5232
imp 5202 5233
imp 1610 1937
all 5235
all 5236
= 4889 1615
imp 5238 89
all 5239
imp 5240 89
+ 1620 1519
= 17 5242
imp 5243 89
all 5244
imp 5245 89
imp 5246 89
imp 5241 5247
imp 5248 89
imp 5249 89
imp 5237 5250
imp 5251 89
imp 5252 89
imp 232 5253
imp 5254 89
imp 5255 89
all 5256
imp 5257 89
imp 5258 89
all 5259
imp 5260 89
imp 1994 1971
imp 1920 2016
all 5263
all 5264
imp 5265 3697
imp 5266 89
imp 5267 89
imp 232 5268
imp 5269 89
imp 5270 89
all 5271
imp 5272 89
imp 5273 89
all 5274
imp 5275 89
imp 5276 4672
imp 5277 89
imp 5278 89
all 5279
imp 5280 89
imp 2132 5281
imp 1999 5282
imp 5283 89
imp 3684 5284
imp 5285 89
imp 5286 89
imp 5262 5287
imp 5288 89
imp 2256 2600
imp 2098 5290
imp 5289 5291
imp 4649 5292
imp 5261 5293
all 5294
imp 1610 2016
all 5296
all 5297
s 2159
+ 5299 1
= 5300 1615
imp 5301 89
all 5302
imp 5303 89
+ 1620 2159
= 17 5305
imp 5306 89
all 5307
imp 5308 89
imp 5309 89
imp 5304 5310
imp 5311 89
imp 5312 89
imp 5298 5313
imp 5314 89
imp 5315 89
imp 232 5316
imp 5317 89
imp 5318 89
all 5319
imp 5320 89
imp 5321 89
all 5322
imp 5323 89
imp 5324 4780
all 5325
all 5326
imp 1610 3524
all 5328
all 5329
s 1921
+ 5331 1
= 5332 1615
imp 5333 89
all 5334
imp 5335 89
+ 1620 1921
= 17 5337
imp 5338 89
all 5339
imp 5340 89
imp 5341 89
imp 5336 5342
imp 5343 89
imp 5344 89
imp 5330 5345
imp 5346 89
imp 5347 89
imp 232 5348
imp 5349 89
imp 5350 89
all 5351
imp 5352 89
imp 5353 89
all 5354
imp 5355 89
imp 5356 4913
all 5357
all 5358
all 5359
imp 1610 4832
all 5361
all 5362
= 1942 1615
imp 5364 89
all 5365
imp 5366 89
+ 1620 309
= 17 5368
imp 5369 89
all 5370
imp 5371 89
imp 5372 89
imp 5367 5373
imp 5374 89
imp 5375 89
imp 5363 5376
imp 5377 89
imp 5378 89
imp 232 5379
imp 5380 89
imp 5381 89
all 5382
imp 5383 89
imp 5384 89
all 5385
imp 5386 89
= 1978 1519
imp 5388 89
imp 1976 5389
imp 5390 89
imp 5391 89
all 5392
imp 5393 89
imp 1497 5394
imp 5395 89
imp 1972 5396
imp 5397 89
imp 4783 393
= 8 2159
imp 5400 89
all 5401
imp 5402 89
= 5300 1922
imp 5404 89
all 5405
imp 5406 89
imp 5407 89
imp 5403 5408
imp 5409 89
imp 5410 89
imp 5016 5411
imp 5412 89
imp 5413 89
all 5414
imp 5415 89
imp 4788 5416
imp 4949 5417
imp 5418 89
imp 5399 5419
imp 5420 89
imp 5421 89
imp 5002 5422
imp 5423 89
imp 5424 2257
imp 5001 5425
imp 5398 5426
imp 5387 5427
all 5428
all 5429
all 5430
all 5431
imp 1920 4966
all 5433
all 5434
imp 5435 1959
imp 5436 89
imp 5437 89
imp 232 5438
imp 5439 89
imp 5440 89
all 5441
imp 5442 89
imp 5443 89
all 5444
imp 5445 89
= 1978 2159
imp 5447 89
imp 1976 5448
imp 5449 89
imp 5450 89
all 5451
imp 5452 89
imp 1497 5453
imp 5454 89
imp 1972 5455
imp 5456 89
+ 1921 1
= 5458 51
imp 5459 89
all 5460
imp 5461 89
imp 5462 505
= 217 1921
imp 5464 89
all 5465
imp 5466 89
v n17
* 5 5468
s 5469
+ 5470 1
= 5471 258
imp 5472 89
all 5473
imp 5474 89
+ 263 5469
= 127 5476
imp 5477 89
all 5478
imp 5479 89
imp 5480 89
imp 5475 5481
imp 5482 89
imp 251 5483
imp 1455 5484
all 5485
all 5486
imp 5487 1551
imp 5488 89
imp 5489 89
imp 232 5490
imp 5491 89
imp 5492 89
all 5493
imp 5494 89
imp 5495 89
all 5496
imp 5497 89
= 1567 2001
imp 5499 89
all 5500
imp 5501 89
imp 5502 89
imp 1566 5503
imp 5504 89
imp 5505 89
imp 5498 5506
imp 5507 89
imp 5508 89
all 5509
imp 5510 89
imp 945 5511
imp 5467 5512
imp 5513 89
imp 1518 5514
imp 5515 89
imp 5516 89
imp 5463 5517
imp 5518 89
imp 5462 393
imp 4917 393
imp 510 5484
all 5522
all 5523
imp 5524 547
imp 5525 89
imp 5526 89
imp 232 5527
imp 5528 89
imp 5529 89
all 5530
imp 5531 89
imp 5532 89
all 5533
imp 5534 89
= 8 1921
imp 5536 89
all 5537
imp 5538 89
= 5332 2001
imp 5540 89
all 5541
imp 5542 89
imp 5543 89
imp 5539 5544
imp 5545 89
imp 5546 89
imp 5535 5547
imp 5548 89
imp 5549 89
all 5550
imp 5551 89
imp 4922 5552
imp 5467 5553
imp 5554 89
imp 5521 5555
imp 5556 89
imp 5557 89
imp 5520 5558
imp 5559 89
imp 5560 2114
imp 5519 5561
imp 5457 5562
imp 5446 5563
all 5564
all 5565
all 5566
all 5567
all 5568
imp 1920 5484
all 5570
all 5571
imp 5572 1959
imp 5573 89
imp 5574 89
imp 232 5575
imp 5576 89
imp 5577 89
all 5578
imp 5579 89
imp 5580 89
all 5581
imp 5582 89
+ 2000 1
= 5584 51
imp 5585 89
all 5586
imp 5587 89
imp 5588 505
= 217 2000
imp 5590 89
all 5591
imp 5592 89
v n18
* 5 5594
s 5595
+ 5596 1
= 5597 258
imp 5598 89
all 5599
imp 5600 89
+ 263 5595
= 127 5602
imp 5603 89
all 5604
imp 5605 89
imp 5606 89
imp 5601 5607
imp 5608 89
imp 251 5609
imp 1455 5610
all 5611
all 5612
imp 5613 1551
imp 5614 89
imp 5615 89
imp 232 5616
imp 5617 89
imp 5618 89
all 5619
imp 5620 89
imp 5621 89
all 5622
imp 5623 89
= 1567 3509
imp 5625 89
all 5626
imp 5627 89
imp 5628 89
imp 1566 5629
imp 5630 89
imp 5631 89
imp 5624 5632
imp 5633 89
imp 5634 89
all 5635
imp 5636 89
imp 945 5637
imp 5593 5638
imp 5639 89
imp 1518 5640
imp 5641 89
imp 5642 89
imp 5589 5643
imp 5644 89
imp 5588 393
imp 510 5610
all 5647
all 5648
imp 5649 547
imp 5650 89
imp 5651 89
imp 232 5652
imp 5653 89
imp 5654 89
all 5655
imp 5656 89
imp 5657 89
all 5658
imp 5659 89
= 2077 3509
imp 5661 89
all 5662
imp 5663 89
imp 5664 89
imp 2076 5665
imp 5666 89
imp 5667 89
imp 5660 5668
imp 5669 89
imp 5670 89
all 5671
imp 5672 89
imp 2058 5673
imp 5593 5674
imp 5675 89
imp 2054 5676
imp 5677 89
imp 5678 89
imp 5646 5679
imp 5680 89
imp 5681 2114
imp 5645 5682
imp 1989 5683
imp 5583 5684
all 5685
all 5686
all 5687
all 5688
all 5689
all 5690
spec 2125 252 2509
spec 5691 127 5692
spec 5569 51 5693
spec 5432 252 5694
spec 5360 112 5695
spec 5327 17 5696
spec 5295 5 5697
spec 5234 1 5698
spec 1640 252 2509
mp 5175 5699 5700
mp 2149 5701 2509
mp 2210 5702 2509
mp 2252 5703 2509
mp 2256 5704 2509
intro 5705
intro 5706
intro 5707
intro 5708
gen 5709
gen 5710
gen 5711
gen 5712
gen 5713
gen 5714
mp 2266 5148 5715
intro 5716
imp 1994 89
imp 2053 89
imp 562 2983
imp 1117 5720
spec 214 17 2509
spec 5721 1 5722
imp 2030 89
all 5724
imp 399 3524
all 5726
all 5727
imp 5728 436
imp 5729 89
imp 5730 89
imp 232 5731
imp 5732 89
imp 5733 89
all 5734
imp 5735 89
imp 5736 89
all 5737
imp 5738 89
imp 5739 89
all 5740
imp 5741 89
spec 1359 309 2509
spec 5742 17 5743
+ 309 127
+ 5745 1
= 5746 112
imp 5747 89
all 5748
imp 5749 89
= 2878 112
imp 5751 89
all 5752
imp 5753 89
+ 395 5
= 5755 17
imp 5754 5756
= 113 309
imp 5758 89
all 5759
imp 5760 89
imp 5761 393
imp 5762 89
imp 5757 5763
imp 5764 89
= 1990 127
imp 5766 89
all 5767
imp 5768 89
+ 309 17
= 5770 112
imp 5769 5771
= 128 400
imp 5773 89
all 5774
imp 5775 89
imp 5776 505
imp 5777 89
imp 5772 5778
imp 5779 89
+ 400 5
+ 5781 1
= 5782 127
imp 5783 89
all 5784
imp 5785 89
imp 5786 451
imp 5780 5787
= 3502 252
imp 5789 89
all 5790
imp 5791 89
= 5781 127
imp 5792 5793
= 1511 511
imp 5795 89
all 5796
imp 5797 89
imp 5798 393
imp 5799 89
imp 5794 5800
imp 5801 89
+ 511 5
+ 5803 1
= 5804 252
imp 5805 89
all 5806
imp 5807 89
imp 5808 204
imp 5802 5809
all 5810
= 113 395
imp 5812 89
all 5813
imp 5814 89
= 18 252
imp 5815 5816
= 2099 112
imp 5818 89
all 5819
imp 5820 89
imp 5821 393
imp 5822 89
imp 5817 5823
imp 5824 89
= 159 395
imp 5826 89
all 5827
imp 5828 89
imp 5829 204
imp 5825 5830
all 5831
all 5832
spec 1666 17 2509
spec 5833 395 5834
spec 5811 5 5835
spec 5788 112 5836
mp 5765 5837 2509
* 395 5
+ 5839 1
= 5840 400
imp 5841 89
all 5842
imp 5843 89
+ 2159 400
= 169 5845
imp 5846 89
all 5847
imp 5848 89
imp 5849 2016
all 5850
all 5851
* 400 112
s 5853
+ 5854 1
+ 511 395
s 5856
* 5857 5
s 5858
= 5855 5859
imp 5860 89
all 5861
imp 5862 89
* 1 5859
+ 5864 5853
= 17 5865
imp 5866 89
all 5867
imp 5868 89
imp 5869 89
imp 5863 5870
imp 5871 89
imp 5872 89
imp 5852 5873
imp 5874 89
imp 5875 89
imp 232 5876
imp 5877 89
imp 5878 89
all 5879
imp 5880 89
imp 5881 89
all 5882
imp 5883 89
imp 4627 505
imp 3538 4764
imp 5886 89
imp 5887 89
all 5888
imp 5889 89
imp 4632 5890
imp 3501 5891
imp 5892 89
imp 5885 5893
imp 5894 89
imp 5895 89
imp 3507 5896
imp 5897 89
imp 4810 1517
imp 4691 1517
imp 3397 4832
all 5901
all 5902
imp 5903 3416
imp 5904 89
imp 5905 89
imp 232 5906
imp 5907 89
imp 5908 89
all 5909
imp 5910 89
imp 5911 89
all 5912
imp 5913 89
imp 5914 4897
imp 5915 89
imp 5916 89
all 5917
imp 5918 89
imp 4696 5919
imp 4815 5920
imp 5921 89
imp 5900 5922
imp 5923 89
imp 5924 89
imp 5899 5925
imp 5926 89
+ 1921 511
= 169 5928
imp 5929 89
all 5930
imp 5931 89
imp 5932 3524
all 5933
all 5934
+ 1519 309
s 5936
* 5937 5
s 5938
= 330 5939
imp 5940 89
all 5941
imp 5942 89
* 1 5939
+ 5944 112
= 17 5945
imp 5946 89
all 5947
imp 5948 89
imp 5949 89
imp 5943 5950
imp 5951 89
imp 5952 89
imp 5935 5953
imp 5954 89
imp 5955 89
imp 232 5956
imp 5957 89
imp 5958 89
all 5959
imp 5960 89
imp 5961 89
all 5962
imp 5963 89
+ 400 252
+ 5965 1
= 5966 127
imp 5967 89
all 5968
imp 5969 89
imp 4754 5970
imp 5964 5971
imp 5927 5972
imp 4815 5973
* 252 1
imp 4944 1971
imp 4783 1971
imp 5435 3697
imp 5978 89
imp 5979 89
imp 232 5980
imp 5981 89
imp 5982 89
all 5983
imp 5984 89
imp 5985 89
all 5986
imp 5987 89
imp 5988 5411
imp 5989 89
imp 5990 89
all 5991
imp 5992 89
imp 4788 5993
imp 4949 5994
imp 5995 89
imp 5977 5996
imp 5997 89
imp 5998 89
imp 5976 5999
imp 6000 89
imp 399 4832
all 6002
all 6003
imp 6004 436
imp 6005 89
imp 6006 89
imp 232 6007
imp 6008 89
imp 6009 89
all 6010
imp 6011 89
imp 6012 89
all 6013
imp 6014 89
= 25 252
imp 6016 89
all 6017
imp 6018 89
imp 4887 6019
imp 6015 6020
imp 6001 6021
imp 4949 6022
all 6023
+ 395 112
imp 4917 505
imp 5498 5547
imp 6027 89
imp 6028 89
all 6029
imp 6030 89
imp 4922 6031
imp 5467 6032
imp 6033 89
imp 6026 6034
imp 6035 89
imp 6036 89
imp 5463 6037
imp 6038 89
imp 399 4966
all 6040
all 6041
imp 6042 436
imp 6043 89
imp 6044 89
imp 232 6045
imp 6046 89
imp 6047 89
all 6048
imp 6049 89
imp 6050 89
all 6051
imp 6052 89
imp 5403 956
imp 6053 6054
imp 6039 6055
imp 5467 6056
all 6057
all 6058
imp 399 5484
all 6060
all 6061
imp 6062 436
imp 6063 89
imp 6064 89
imp 232 6065
imp 6066 89
imp 6067 89
all 6068
imp 6069 89
imp 6070 89
all 6071
imp 6072 89
imp 6073 1668
imp 5645 6074
imp 5593 6075
all 6076
all 6077
all 6078
spec 1675 400 2509
spec 6079 309 6080
spec 6059 17 6081
spec 6024 6025 6082
spec 5974 5975 6083
mp 3501 6084 2509
mp 5898 6085 2509
imp 3397 3524
all 6087
all 6088
imp 6089 3416
imp 6090 89
imp 6091 89
imp 232 6092
imp 6093 89
imp 6094 89
all 6095
imp 6096 89
imp 6097 89
all 6098
imp 6099 89
* 511 112
s 6101
+ 6102 1
= 6103 5939
imp 6104 89
all 6105
imp 6106 89
+ 5944 6101
= 17 6108
imp 6109 89
all 6110
imp 6111 89
imp 6112 89
imp 6107 6113
imp 6114 89
imp 6115 89
imp 5935 6116
imp 6117 89
imp 6118 89
imp 232 6119
imp 6120 89
imp 6121 89
all 6122
imp 6123 89
imp 6124 89
all 6125
imp 6126 89
imp 6100 6127
+ 2000 395
= 169 6129
imp 6130 89
all 6131
imp 6132 89
imp 6133 4832
all 6134
all 6135
* 1519 112
s 6137
+ 6138 1
+ 2159 127
s 6140
* 6141 5
s 6142
= 6139 6143
imp 6144 89
all 6145
imp 6146 89
* 1 6143
+ 6148 6137
= 17 6149
imp 6150 89
all 6151
imp 6152 89
imp 6153 89
imp 6147 6154
imp 6155 89
imp 6156 89
imp 6136 6157
imp 6158 89
imp 6159 89
imp 232 6160
imp 6161 89
imp 6162 89
all 6163
imp 6164 89
imp 6165 89
all 6166
imp 6167 89
imp 6015 6168
all 6169
= 169 2159
imp 6171 89
all 6172
imp 6173 89
imp 6174 2016
all 6175
all 6176
* 4755 5
s 6178
= 2077 6179
imp 6180 89
all 6181
imp 6182 89
* 1 6179
+ 6184 400
= 17 6185
imp 6186 89
all 6187
imp 6188 89
imp 6189 89
imp 6183 6190
imp 6191 89
imp 6192 89
imp 6177 6193
imp 6194 89
imp 6195 89
imp 232 6196
imp 6197 89
imp 6198 89
all 6199
imp 6200 89
imp 6201 89
all 6202
imp 6203 89
= 169 1921
imp 6205 89
all 6206
imp 6207 89
imp 6208 3524
all 6209
all 6210
* 4888 5
s 6212
= 330 6213
imp 6214 89
all 6215
imp 6216 89
* 1 6213
+ 6218 112
= 17 6219
imp 6220 89
all 6221
imp 6222 89
imp 6223 89
imp 6217 6224
imp 6225 89
imp 6226 89
imp 6211 6227
imp 6228 89
imp 6229 89
imp 232 6230
imp 6231 89
imp 6232 89
all 6233
imp 6234 89
imp 6235 89
all 6236
imp 6237 89
+ 3508 395
= 169 6239
imp 6240 89
all 6241
imp 6242 89
imp 6243 4966
all 6244
all 6245
+ 1921 127
s 6247
* 6248 5
s 6249
= 1415 6250
imp 6251 89
all 6252
imp 6253 89
* 1 6250
+ 6255 1413
= 17 6256
imp 6257 89
all 6258
imp 6259 89
imp 6260 89
imp 6254 6261
imp 6262 89
imp 6263 89
imp 6246 6264
imp 6265 89
imp 6266 89
imp 232 6267
imp 6268 89
imp 6269 89
all 6270
imp 6271 89
imp 6272 89
all 6273
imp 6274 89
imp 6053 6275
all 6276
all 6277
imp 6238 6278
imp 1409 5484
all 6280
all 6281
imp 6282 1433
imp 6283 89
imp 6284 89
imp 232 6285
imp 6286 89
imp 6287 89
all 6288
imp 6289 89
imp 6290 89
all 6291
imp 6292 89
imp 6073 6293
all 6294
all 6295
imp 6015 6296
all 6297
spec 1450 400 2509
spec 6298 395 6299
spec 6279 252 6300
mp 6204 6301 2509
spec 6170 112 6302
spec 6128 1 6303
mp 2030 6304 2509
mp 5884 6086 6305
imp 1566 5844
imp 5844 1566
imp 6308 89
imp 6307 6309
* 395 252
+ 6311 1
= 6312 400
imp 6313 89
imp 2136 6314
imp 6315 89
imp 6316 89
all 6317
imp 6318 89
imp 2132 6319
imp 6320 89
imp 3684 6321
imp 6322 89
imp 2053 2127
* 309 395
+ 6325 1
= 6326 511
imp 6327 89
imp 4569 6328
imp 6329 89
imp 6330 89
all 6331
imp 6332 89
imp 2058 6333
imp 6334 89
imp 6324 6335
imp 6336 89
* 309 5
+ 6338 1
= 6339 511
imp 6340 89
all 6341
imp 6342 89
imp 2230 6343
imp 6343 2230
imp 6345 89
imp 6344 6346
imp 6347 89
imp 6337 6348
imp 2058 6349
* 400 17
+ 6351 1
= 6352 1519
imp 6353 89
imp 4636 6354
imp 6355 89
imp 6356 89
all 6357
imp 6358 89
imp 4632 6359
imp 6360 89
imp 4736 6361
imp 6362 89
* 400 5
+ 6364 1
= 6365 1519
imp 6366 89
all 6367
imp 6368 89
imp 204 6369
imp 6369 204
imp 6371 89
imp 6370 6372
imp 6373 89
imp 6363 6374
imp 4632 6375
all 6376
= 1766 2159
imp 6378 89
imp 1765 6379
imp 6380 89
imp 6381 89
all 6382
imp 6383 89
imp 499 6384
imp 6385 89
imp 506 6386
imp 6387 89
= 1823 2159
imp 6389 89
all 6390
imp 6391 89
imp 204 6392
imp 6392 204
imp 6394 89
imp 6393 6395
imp 6396 89
imp 6388 6397
imp 499 6398
all 6399
all 6400
spec 1837 309 2509
spec 6401 252 6402
spec 6377 127 6403
spec 6350 1 6404
imp 6238 308
imp 6015 308
all 6407
spec 835 400 2509
imp 1253 308
imp 3934 6410
spec 4481 216 4482
spec 6411 400 6412
spec 102 51 2509
mp 3934 6413 6414
mp 3501 6415 2509
mp 4696 6409 6416
spec 6408 395 6417
spec 6406 252 6418
mp 6204 6419 2509
mp 2132 6405 6420
mp 6323 6421 2509
mp 6307 2509 2509
intro 6423
intro 6424
mp 6310 6422 6425
intro 6426
dne 6427
= 128 127
imp 6429 89
all 6430
imp 6431 89
imp 3506 1517
= 2231 1520
imp 6434 89
all 6435
imp 6436 89
imp 6437 89
imp 2230 6438
imp 6439 89
imp 6440 89
imp 6100 6441
imp 6442 89
imp 6443 89
all 6444
imp 6445 89
imp 1497 6446
imp 3501 6447
imp 6448 89
imp 1972 6449
imp 6450 89
imp 6451 89
imp 6433 6452
imp 6453 89
imp 4810 1971
imp 1920 4832
all 6456
all 6457
imp 6458 3697
imp 6459 89
imp 6460 89
imp 232 6461
imp 6462 89
imp 6463 89
all 6464
imp 6465 89
imp 6466 89
all 6467
imp 6468 89
= 1942 2160
imp 6470 89
all 6471
imp 6472 89
imp 6473 89
imp 2610 6474
imp 6475 89
imp 6476 89
imp 6469 6477
imp 6478 89
imp 6479 89
all 6480
imp 6481 89
imp 2132 6482
imp 4815 6483
imp 6484 89
imp 3684 6485
imp 6486 89
imp 6487 89
imp 6455 6488
imp 6489 89
= 1511 252
imp 6491 89
all 6492
imp 6493 89
imp 6100 2230
imp 6494 6495
imp 6490 6496
imp 2132 6497
imp 4944 2127
imp 6174 4966
all 6500
all 6501
= 330 6179
imp 6503 89
all 6504
imp 6505 89
+ 6184 112
= 17 6507
imp 6508 89
all 6509
imp 6510 89
imp 6511 89
imp 6506 6512
imp 6513 89
imp 6514 89
imp 6502 6515
imp 6516 89
imp 6517 89
imp 232 6518
imp 6519 89
imp 6520 89
all 6521
imp 6522 89
imp 6523 89
all 6524
imp 6525 89
= 2077 1922
imp 6527 89
all 6528
imp 6529 89
imp 6530 89
imp 2076 6531
imp 6532 89
imp 6533 89
imp 6526 6534
imp 6535 89
imp 6536 89
all 6537
imp 6538 89
imp 2058 6539
imp 4949 6540
imp 6541 89
imp 6324 6542
imp 6543 89
imp 6544 89
imp 6499 6545
imp 6546 89
imp 6015 2610
imp 2109 6548
imp 6547 6549
imp 2058 6550
all 6551
= 4756 2001
imp 6553 89
all 6554
imp 6555 89
imp 6556 89
imp 4754 6557
imp 6558 89
imp 6559 89
imp 5498 6560
imp 6561 89
imp 6562 89
all 6563
imp 6564 89
imp 4632 6565
imp 5467 6566
imp 6567 89
imp 5885 6568
imp 6569 89
imp 6570 89
imp 5463 6571
imp 6572 89
imp 6053 2076
imp 956 6574
imp 6573 6575
imp 4632 6576
all 6577
all 6578
imp 6073 562
imp 956 6580
imp 5645 6581
imp 945 6582
all 6583
all 6584
all 6585
spec 1859 400 2509
spec 6586 127 6587
spec 6579 112 6588
spec 6552 112 6589
spec 6498 1 6590
= 0 127
imp 6592 89
= 2 252
imp 6594 89
all 6595
imp 6596 89
spec 3173 127 3174
spec 97 127 2509
mp 6597 6598 6599
imp 297 1517
= 304 1520
imp 6602 89
all 6603
imp 6604 89
imp 6605 89
imp 1306 6606
imp 6607 89
imp 6608 89
imp 6100 6609
imp 6610 89
imp 6611 89
all 6612
imp 6613 89
imp 1302 6614
imp 3501 6615
imp 6616 89
imp 6601 6617
imp 6618 89
imp 6619 89
imp 6433 6620
imp 6621 89
imp 4810 191
= 304 2160
imp 6624 89
all 6625
imp 6626 89
imp 6627 89
imp 1306 6628
imp 6629 89
imp 6630 89
imp 6015 6631
imp 6632 89
imp 6633 89
all 6634
imp 6635 89
imp 1302 6636
imp 4815 6637
imp 6638 89
imp 1862 6639
imp 6640 89
imp 6641 89
imp 6623 6642
imp 6643 89
imp 6644 191
spec 1885 400 2509
spec 6645 112 6646
imp 191 1971
= 169 2160
imp 6649 89
all 6650
imp 6651 89
imp 6652 89
imp 204 6653
imp 6654 89
imp 6655 89
imp 6469 6656
imp 6657 89
imp 6658 89
all 6659
imp 6660 89
imp 308 6661
imp 4815 6662
imp 6663 89
imp 6648 6664
imp 6665 89
imp 6666 89
imp 6455 6667
imp 6668 89
subst 6669 127 0 2509 2509
mp 6622 6647 6670
mp 1517 2509 6671
intro 6672
subst 191 0 127 2509 3230
mp 1971 6673 6674
intro 6675
mp 6593 6600 6676
mp 1497 6591 6677
mp 6454 6678 2509
spec 92 112 2509
mp 6432 6679 6680
mp 2030 6681 2509
mp 1566 6428 6682
mp 5844 6306 6683
mp 5750 5838 6684
mp 4531 2509 6685
intro 6686
gen 6687
mp 5725 5744 6688
intro 6689
dne 6690
mp 121 2509 6691
intro 6692
subst 204 0 17 3181 4488
mp 121 2509 6694
intro 6695
mp 2508 6693 6696
intro 6697
dne 6698
mp 121 5723 6699
imp 3573 89
all 6701
spec 5742 1 5743
= 113 252
imp 6704 89
all 6705
imp 6706 89
imp 2230 6707
imp 4750 6708
imp 6490 6709
imp 4815 6710
imp 2610 2109
imp 6015 6712
imp 6547 6713
imp 4949 6714
all 6715
imp 2076 956
imp 6053 6717
imp 6573 6718
imp 5467 6719
all 6720
all 6721
spec 6079 127 6080
spec 6722 112 6723
spec 6716 5 6724
spec 6711 1 6725
mp 3501 6726 2509
mp 6454 6727 2509
mp 3573 6728 2509
mp 6308 2509 2509
intro 6730
intro 6731
mp 6310 6422 6732
intro 6733
dne 6734
= 5855 533
imp 6736 89
all 6737
imp 6738 89
+ 538 5853
= 17 6740
imp 6741 89
all 6742
imp 6743 89
imp 6744 89
imp 6739 6745
imp 6746 89
imp 6747 89
imp 2061 6748
imp 6749 89
imp 6750 89
imp 232 6751
imp 6752 89
imp 6753 89
all 6754
imp 6755 89
imp 6756 89
all 6757
imp 6758 89
= 113 112
imp 6760 89
all 6761
imp 6762 89
imp 3538 4754
imp 6432 6764
imp 5927 6765
imp 4696 6766
imp 6015 4887
imp 6019 6768
imp 6001 6769
imp 4788 6770
all 6771
imp 6053 5403
imp 956 6773
imp 6039 6774
imp 4922 6775
all 6776
all 6777
spec 6586 309 6587
spec 6778 17 6779
spec 6772 17 6780
spec 6767 5975 6781
= 0 309
imp 6783 89
= 2 400
imp 6785 89
all 6786
imp 6787 89
spec 3173 309 3174
spec 97 309 2509
mp 6788 6789 6790
subst 191 0 309 2509 3230
mp 4627 2509 6792
intro 6793
mp 6784 6791 6794
mp 4632 6782 6795
mp 5898 6796 2509
spec 92 17 2509
mp 6763 6797 6798
imp 1069 3524
all 6800
all 6801
* 511 127
s 6803
+ 6804 1
* 329 5
s 6806
= 6805 6807
imp 6808 89
all 6809
imp 6810 89
* 1 6807
+ 6812 6803
= 17 6813
imp 6814 89
all 6815
imp 6816 89
imp 6817 89
imp 6811 6818
imp 6819 89
imp 6820 89
imp 6802 6821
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
mp 5757 2509 2509
intro 6833
intro 6834
mp 5764 2509 6835
intro 6836
dne 6837
imp 5761 89
imp 1117 89
imp 6840 562
spec 206 17 2509
spec 6841 395 6842
mp 5762 2509 2509
intro 6844
intro 6845
mp 5764 2509 6846
intro 6847
dne 6848
mp 5761 6849 2509
mp 393 2509 6850
intro 6851
mp 6839 6843 6852
mp 5754 6838 6853
+ 1921 309
= 169 6855
imp 6856 89
all 6857
imp 6858 89
imp 6859 3524
all 6860
all 6861
+ 1519 252
s 6863
* 6864 5
s 6865
= 6103 6866
imp 6867 89
all 6868
imp 6869 89
* 1 6866
+ 6871 6101
= 17 6872
imp 6873 89
all 6874
imp 6875 89
imp 6876 89
imp 6870 6877
imp 6878 89
imp 6879 89
imp 6862 6880
imp 6881 89
imp 6882 89
imp 232 6883
imp 6884 89
imp 6885 89
all 6886
imp 6887 89
imp 6888 89
all 6889
imp 6890 89
imp 4750 6891
spec 6170 5 6302
spec 6892 1 6893
mp 3573 6894 2509
subst 6832 5755 17 6854 6895
mp 6759 6799 6896
mp 5844 6735 6897
mp 1566 6729 6898
mp 4526 2509 6899
intro 6900
gen 6901
mp 6702 6703 6902
intro 6903
dne 6904
mp 451 2509 6905
intro 6906
subst 3790 1 0 2509 3860
subst 562 0 1 6908 3774
mp 451 2509 6909
intro 6910
mp 192 6907 6911
intro 6912
dne 6913
mp 451 6700 6914
intro 6915
= 3502 5
imp 6917 89
all 6918
imp 6919 89
imp 6920 89
imp 6921 4636
spec 486 309 2509
spec 6922 51 6923
mp 5718 6924 2509
mp 1999 6916 6925
mp 1750 2509 6926
intro 6927
mp 2110 2509 2509
intro 6929
intro 6930
mp 2112 2509 6931
intro 6932
dne 6933
= 304 512
imp 6935 89
all 6936
imp 6937 89
imp 6938 89
imp 1306 6939
imp 6940 89
imp 6941 89
imp 2072 6942
imp 6943 89
imp 6944 89
all 6945
imp 6946 89
imp 1302 6947
imp 1999 6948
imp 6949 89
imp 3862 6950
imp 6951 89
imp 6952 89
imp 2052 6953
imp 6954 89
imp 3506 191
imp 5739 6609
imp 6957 89
imp 6958 89
all 6959
imp 6960 89
imp 1302 6961
imp 3501 6962
imp 6963 89
imp 1862 6964
imp 6965 89
imp 6966 89
imp 6956 6967
imp 6968 89
imp 6969 191
spec 1885 309 2509
spec 6970 5 6971
= 169 1520
imp 6973 89
all 6974
imp 6975 89
imp 6976 89
imp 204 6977
imp 6978 89
imp 6979 89
imp 3538 6980
imp 6981 89
imp 6982 89
all 6983
imp 6984 89
imp 308 6985
imp 3501 6986
imp 6987 89
imp 3877 6988
imp 6989 89
imp 6990 89
imp 3507 6991
imp 6992 89
subst 6993 395 0 2509 2509
mp 6955 6972 6994
subst 1710 5 0 6995 3000
spec 97 252 2509
subst 2610 0 5 6996 6997
mp 2109 6934 6998
subst 3790 1 0 6999 3860
imp 297 505
imp 2030 6942
imp 7002 89
imp 7003 89
all 7004
imp 7005 89
imp 1302 7006
imp 1999 7007
imp 7008 89
imp 7001 7009
imp 7010 89
imp 7011 89
imp 1995 7012
imp 7013 89
spec 6970 17 6971
imp 191 1517
imp 6100 6980
imp 7017 89
imp 7018 89
all 7019
imp 7020 89
imp 308 7021
imp 3501 7022
imp 7023 89
imp 7016 7024
imp 7025 89
imp 7026 89
imp 6433 7027
imp 7028 89
= 1978 0
imp 7030 89
imp 1976 7031
imp 7032 89
imp 7033 89
all 7034
imp 7035 89
imp 1497 7036
imp 7037 89
imp 1972 7038
imp 7039 89
= 5840 0
imp 7041 89
imp 2136 7042
imp 7043 89
imp 7044 89
all 7045
imp 7046 89
imp 2132 7047
imp 7048 89
imp 2606 7049
imp 7050 89
imp 7051 191
spec 1915 127 2509
spec 7052 112 7053
= 6312 5
imp 7055 89
imp 2136 7056
imp 7057 89
imp 7058 89
all 7059
imp 7060 89
imp 2132 7061
imp 7062 89
imp 3684 7063
imp 7064 89
subst 7065 395 0 2509 2509
mp 7040 7054 7066
subst 7029 112 0 7067 2509
mp 7014 7015 7068
subst 2983 0 1 7000 7069
mp 1750 2509 7070
intro 7071
mp 5719 6928 7072
intro 7073
dne 7074
mp 1750 2509 7075
intro 7076
imp 4627 191
imp 5739 4764
imp 7079 89
imp 7080 89
all 7081
imp 7082 89
imp 4632 7083
imp 3501 7084
imp 7085 89
imp 7078 7086
imp 7087 89
imp 7088 89
imp 6956 7089
imp 7090 89
imp 7091 191
imp 3506 7092
= 330 2160
imp 7094 89
all 7095
imp 7096 89
imp 7097 89
imp 451 7098
imp 7099 89
imp 7100 89
imp 6015 7101
imp 7102 89
imp 7103 89
all 7104
imp 7105 89
imp 387 7106
imp 4815 7107
imp 7108 89
imp 394 7109
imp 7110 89
imp 7111 89
imp 6623 7112
imp 7113 89
imp 7114 191
imp 4810 7115
all 7116
spec 1854 309 2509
spec 7117 395 7118
spec 7093 5 7119
mp 1994 7120 2509
mp 2098 7121 2509
subst 1710 5 0 7122 3000
subst 2610 0 5 7123 6997
mp 2109 6934 7124
subst 3790 1 0 7125 3860
imp 5739 6441
imp 7127 89
imp 7128 89
all 7129
imp 7130 89
imp 1497 7131
imp 3501 7132
imp 7133 89
imp 2574 7134
imp 7135 89
imp 7136 89
imp 6956 7137
imp 7138 89
imp 7139 191
imp 3506 7140
spec 7117 112 7118
spec 7141 17 7142
mp 1994 7143 2509
mp 2051 7144 2509
subst 2983 0 1 7126 7145
mp 1750 2509 7146
intro 7147
mp 5718 7077 7148
intro 7149
dne 7150
intro 7151
intro 7152
intro 7153
intro 7154
intro 7155
gen 7156
gen 7157
gen 7158
gen 7159
gen 7160
gen 7161
gen 7162
gen 7163
mp 2126 5717 7164
intro 7165
imp 393 297
* 17 0
+ 7168 1
= 7169 0
imp 7170 89
imp 1000 7171
imp 7172 89
imp 7173 89
all 7174
imp 7175 89
imp 387 7176
imp 7177 89
imp 7167 7178
imp 7179 89
= 1766 0
imp 7181 89
imp 1765 7182
imp 7183 89
imp 7184 89
all 7185
imp 7186 89
imp 499 7187
imp 7188 89
imp 506 7189
imp 7190 89
= 1823 0
imp 7192 89
imp 1765 7193
imp 7194 89
imp 7195 89
all 7196
imp 7197 89
imp 499 7198
imp 7199 89
imp 1887 7200
imp 7201 89
imp 7202 104
imp 7191 7203
= 147 0
imp 7205 89
imp 1742 7206
imp 7207 89
imp 7208 89
all 7209
imp 7210 89
imp 945 7211
imp 7212 89
imp 2285 7213
imp 7214 89
= 1744 0
imp 7216 89
imp 1742 7217
imp 7218 89
imp 7219 89
all 7220
imp 7221 89
imp 945 7222
imp 7223 89
imp 3275 7224
imp 7225 89
imp 7226 104
imp 7215 7227
all 7228
all 7204
all 7230
spec 1901 0 2509
spec 7231 5 7232
spec 7229 1 7233
spec 7204 0 7234
mp 1913 7235 2509
intro 3230
mp 7167 2509 7237
* 5 0
+ 7239 0
= 7240 0
imp 7241 89
imp 387 7242
imp 7243 89
spec 7174 0 2509
mp 387 2509 2509
+ 7168 0
= 7247 1
= 7247 2699
mul0 5
law 7250
refl 7240
law 7252
subst 7249 7239 0 7251 7253
subst 7248 3190 0 3192 7254
mp 7241 7246 7255
intro 7256
mp 7244 7245 7257
intro 7258
intro 7259
mp 7177 7238 7260
intro 7261
mp 7180 7236 7262
intro 7263
gen 7264
gen 7265
mp 1916 7166 7266
intro 7267
mp 1774 2509 2509
intro 7269
intro 7270
mp 1776 2509 7271
intro 7272
dne 7273
mp 499 7274 3779
= 147 252
imp 7276 89
imp 1742 7277
imp 7278 89
imp 7279 89
all 7280
imp 7281 89
imp 945 7282
imp 7283 89
imp 2285 7284
mp 7283 2509 2509
intro 7286
intro 7287
mp 7285 2509 7288
intro 7289
dne 7290
mp 1517 2509 3231
intro 7292
mp 3165 3177 7293
mp 945 7291 7294
= 112 17
imp 7296 187
+ 1733 5
= 7298 252
imp 7299 89
imp 1069 7300
imp 7301 89
= 330 395
imp 7303 89
all 7304
imp 7305 89
+ 1977 17
= 7307 395
imp 7308 89
imp 7306 7309
imp 7310 89
= 2272 395
imp 7312 89
imp 1976 7313
imp 7314 89
= 127 112
imp 7316 1751
imp 7317 89
imp 7315 7318
imp 7311 7319
= 563 309
imp 7321 89
all 7322
imp 7323 89
+ 6311 112
= 7325 309
imp 7326 89
imp 7324 7327
imp 7328 89
= 5840 309
imp 7330 89
imp 2136 7331
imp 7332 89
= 252 5
imp 2983 89
imp 7334 7335
imp 7336 89
imp 7333 7337
imp 7329 7338
all 7339
= 330 400
imp 7341 89
all 7342
imp 7343 89
+ 6325 17
= 7345 400
imp 7346 89
imp 7344 7347
imp 7348 89
= 6339 400
imp 7350 89
imp 4569 7351
imp 7352 89
= 395 5
imp 7354 1751
imp 7355 89
imp 7353 7356
imp 7349 7357
all 7358
all 7359
= 330 511
imp 7361 89
all 7362
imp 7363 89
+ 5853 17
= 7365 511
imp 7366 89
imp 7364 7367
imp 7368 89
= 6365 511
imp 7370 89
imp 4636 7371
imp 7372 89
imp 7373 1753
imp 7369 7374
all 7375
all 7376
all 7377
= 1734 1519
imp 7379 89
imp 1732 7380
imp 7381 89
= 1744 1519
imp 7383 89
imp 1742 7384
imp 7385 89
imp 7386 1753
imp 7382 7387
all 7388
all 7389
all 7390
all 7391
spec 1760 252 2509
spec 7392 127 7393
spec 7378 112 7394
spec 7360 5 7395
spec 7340 17 7396
spec 7320 1 7397
mp 7302 7398 2509
mp 7279 7399 2509
mp 7296 2509 2509
intro 7401
intro 7402
mp 7297 7400 7403
intro 7404
dne 7405
intro 7406
mp 7276 2509 2509
intro 7408
intro 7409
mp 7278 2509 7410
intro 7411
dne 7412
mp 7276 7407 7413
intro 7414
mp 1742 2509 2509
intro 7416
intro 7417
mp 7278 2509 7418
intro 7419
dne 7420
mp 1742 7415 7421
intro 7422
mp 7279 7423 2509
mp 7296 2509 7424
intro 7425
gen 7426
mp 7281 7295 7427
intro 7428
dne 7429
intro 7430
mp 1767 2509 2509
intro 7432
intro 7433
mp 1769 2509 7434
intro 7435
dne 7436
mp 1767 7431 7437
intro 7438
mp 1765 2509 2509
intro 7440
intro 7441
mp 1769 2509 7442
intro 7443
dne 7444
mp 1765 7439 7445
intro 7446
mp 1770 7447 2509
mp 37 2509 7448
intro 7449
gen 7450
mp 1772 7275 7451
intro 7452
dne 7453
mp 104 2509 7454
intro 7455
mp 1887 2509 2509
intro 7457
intro 7458
mp 1895 2509 7459
intro 7460
dne 7461
mp 505 7462 2509
subst 3790 1 0 7463 3860
mp 506 2509 2509
intro 7465
intro 7466
mp 1776 2509 7467
intro 7468
dne 7469
mp 505 7470 2509
subst 1750 0 1 7464 7471
mp 104 2509 7472
intro 7473
mp 2508 7456 7474
intro 7475
dne 7476
intro 7477
intro 7478
gen 7479
gen 7480
gen 7481
gen 7482
mp 1902 7268 7483
intro 7484
mp 1880 2509 2509
intro 7486
intro 7487
mp 1882 2509 7488
intro 7489
dne 7490
mp 1862 2509 2509
intro 7492
intro 7493
mp 1879 7491 7494
intro 7495
dne 7496
mp 297 7497 3230
intro 7498
gen 7499
gen 7500
mp 1886 7485 7501
intro 7502
imp 1515 89
imp 2299 1566
imp 1651 7505
imp 3677 7506
imp 1497 7507
imp 2158 7508
imp 3306 2230
imp 6019 7510
imp 3721 7511
imp 2132 7512
imp 3392 7513
all 7514
imp 3486 2610
imp 956 7516
imp 3472 7517
imp 2058 7518
imp 1999 7519
all 7520
all 7521
imp 3573 562
imp 956 7523
imp 3559 7524
imp 945 7525
imp 3501 7526
all 7527
all 7528
all 7529
spec 1847 127 2509
spec 7530 112 7531
spec 7522 17 7532
spec 7515 5 7533
spec 7509 1 7534
= 2099 5
imp 7536 89
all 7537
imp 7538 89
imp 7539 89
imp 7540 1976
spec 486 127 2509
spec 7541 51 7542
mp 7504 7543 2509
mp 1510 7535 7544
mp 945 7545 2509
mp 1588 7546 2509
mp 956 7547 2509
mp 1404 7548 2509
mp 562 2509 7549
intro 7550
imp 236 527
all 7552
all 7553
imp 7554 343
imp 7555 89
imp 7556 89
imp 232 7557
imp 7558 89
imp 7559 89
all 7560
imp 7561 89
imp 7562 89
all 7563
imp 7564 89
imp 236 1535
all 7566
all 7567
imp 7568 343
imp 7569 89
imp 7570 89
imp 232 7571
imp 7572 89
imp 7573 89
all 7574
imp 7575 89
imp 7576 89
all 7577
imp 7578 89
imp 7579 721
spec 723 127 2509
spec 7580 1 7581
imp 1069 1535
all 7583
all 7584
= 563 6807
imp 7586 89
all 7587
imp 7588 89
+ 6812 127
= 17 7590
imp 7591 89
all 7592
imp 7593 89
imp 7594 89
imp 7589 7595
imp 7596 89
imp 7597 89
imp 7585 7598
imp 7599 89
imp 7600 89
imp 232 7601
imp 7602 89
imp 7603 89
all 7604
imp 7605 89
imp 7606 89
all 7607
imp 7608 89
= 25 0
imp 7610 89
all 7611
imp 7612 89
spec 1849 5 2509
imp 3306 2239
imp 7615 89
imp 7616 89
all 7617
imp 7618 89
imp 1497 7619
imp 2158 7620
imp 7621 89
imp 2574 7622
imp 7623 89
imp 7624 89
imp 3292 7625
imp 7626 89
imp 7627 191
imp 2153 7628
= 330 401
imp 7630 89
all 7631
imp 7632 89
imp 7633 89
imp 451 7634
imp 7635 89
imp 7636 89
imp 3486 7637
imp 7638 89
imp 7639 89
all 7640
imp 7641 89
imp 387 7642
imp 3392 7643
imp 7644 89
imp 394 7645
imp 7646 89
imp 7647 89
imp 5075 7648
imp 7649 89
imp 7650 191
imp 2882 7651
all 7652
spec 1854 127 2509
spec 7653 112 7654
spec 7629 17 7655
mp 1515 7656 2509
mp 1588 7657 2509
subst 121 17 0 7658 2509
mp 7613 7614 7659
subst 7609 5 0 7660 2509
mp 7565 7582 7661
subst 3790 1 51 7662 3860
subst 1566 51 1 7663 2509
mp 562 2509 7664
intro 7665
mp 7504 7551 7666
intro 7667
dne 7668
intro 7669
intro 7670
intro 7671
intro 7672
gen 7673
gen 7674
gen 7675
gen 7676
gen 7677
mp 1860 7503 7678
intro 7679
mp 392 2509 2509
intro 7681
intro 7682
mp 472 2509 7683
intro 7684
dne 7685
mp 391 7686 2509
intro 7687
intro 7688
gen 7689
gen 7690
gen 7691
mp 1855 7680 7692
intro 7693
spec 214 1 2509
spec 213 0 7695
mp 1306 7696 2509
mp 97 7697 4488
intro 7698
gen 7699
mp 1850 7694 7700
intro 7701
imp 7627 7619
imp 1497 7703
imp 2158 7704
imp 7650 7642
imp 387 7706
imp 3392 7707
all 7708
spec 478 127 2509
spec 7709 112 7710
spec 7705 17 7711
mp 1510 7712 2509
mp 945 7713 2509
mp 1588 7714 2509
imp 108 1117
imp 4531 7716
all 7717
spec 125 5 2509
spec 7718 1 7719
spec 123 127 7720
imp 2288 1373
imp 7722 89
imp 7723 89
imp 232 7724
imp 7725 89
imp 7726 89
all 7727
imp 7728 89
imp 7729 89
all 7730
imp 7731 89
= 128 252
imp 7733 89
all 7734
imp 7735 89
= 1567 1460
imp 7737 89
all 7738
imp 7739 89
+ 1465 252
= 17 7741
imp 7742 89
all 7743
imp 7744 89
imp 7745 89
imp 7740 7746
imp 7747 89
imp 7748 89
imp 2178 7749
imp 7750 89
imp 7751 89
imp 232 7752
imp 7753 89
imp 7754 89
all 7755
imp 7756 89
imp 7757 89
all 7758
imp 7759 89
imp 3664 121
imp 7760 7761
imp 7736 7762
imp 2058 7763
= 1511 395
imp 7765 89
all 7766
imp 7767 89
= 563 3402
imp 7769 89
all 7770
imp 7771 89
+ 3407 127
= 17 7773
imp 7774 89
all 7775
imp 7776 89
imp 7777 89
imp 7772 7778
imp 7779 89
imp 7780 89
imp 3400 7781
imp 7782 89
imp 7783 89
imp 232 7784
imp 7785 89
imp 7786 89
all 7787
imp 7788 89
imp 7789 89
all 7790
imp 7791 89
imp 3708 108
imp 7792 7793
imp 7768 7794
imp 4632 7795
all 7796
= 563 1945
imp 7798 89
all 7799
imp 7800 89
+ 1950 127
= 17 7802
imp 7803 89
all 7804
imp 7805 89
imp 7806 89
imp 7801 7807
imp 7808 89
imp 7809 89
imp 5265 7810
imp 7811 89
imp 7812 89
imp 232 7813
imp 7814 89
imp 7815 89
all 7816
imp 7817 89
imp 7818 89
all 7819
imp 7820 89
imp 2072 108
imp 7821 7822
imp 5821 7823
imp 4696 7824
all 7825
all 7826
imp 3527 1474
imp 7828 89
imp 7829 89
imp 232 7830
imp 7831 89
imp 7832 89
all 7833
imp 7834 89
imp 7835 89
all 7836
imp 7837 89
imp 4750 108
imp 7838 7839
imp 132 7840
imp 4788 7841
all 7842
all 7843
all 7844
spec 1505 252 2509
spec 7845 17 7846
spec 7827 112 7847
spec 7797 5 7848
spec 7764 1 7849
spec 6411 252 6412
mp 3934 7851 6414
mp 2158 7852 2509
mp 2132 7850 7853
mp 1651 7854 2509
mp 7732 7855 2509
mp 1562 7856 2509
mp 108 7721 7857
mp 1566 7858 2509
intro 7859
mp 1571 2509 2509
intro 7861
intro 7862
mp 1573 2509 7863
intro 7864
dne 7865
mp 1571 7860 7866
intro 7867
mp 1566 2509 2509
intro 7869
intro 7870
mp 1573 2509 7871
intro 7872
dne 7873
mp 1566 7868 7874
intro 7875
mp 1574 2509 2509
intro 7877
intro 7878
mp 1576 2509 7879
intro 7880
dne 7881
mp 1574 7876 7882
intro 7883
mp 1562 2509 2509
intro 7885
intro 7886
mp 1576 2509 7887
intro 7888
dne 7889
mp 1562 7884 7890
intro 7891
mp 1577 7892 2509
mp 6019 2509 7893
intro 7894
gen 7895
mp 1579 7715 7896
intro 7897
dne 7898
intro 7899
intro 7900
intro 7901
intro 7902
intro 7903
gen 7904
gen 7905
gen 7906
gen 7907
gen 7908
mp 1848 7702 7909
intro 7910
all 1768
imp 7912 89
= 1823 934
imp 7914 89
all 7915
imp 7916 89
= 147 1733
imp 7918 89
all 7919
imp 7920 89
+ 1733 1
= 7922 5
imp 7923 89
all 7924
imp 7925 89
= 147 5
imp 7927 89
all 7928
imp 7929 89
imp 7926 7930
imp 7921 7931
= 2272 17
imp 7933 89
all 7934
imp 7935 89
= 2272 5
imp 7937 89
all 7938
imp 7939 89
imp 108 7940
imp 7936 7941
all 7942
spec 125 70 2509
spec 7943 69 7944
spec 7932 112 7945
= 147 1743
imp 7947 89
all 7948
imp 7949 89
imp 108 7950
imp 6432 7951
* 252 17
+ 7953 1
* 252 5
= 7954 7955
imp 7956 89
all 7957
imp 7958 89
imp 108 7959
imp 6494 7960
all 7961
* 395 17
+ 7963 1
= 7964 148
imp 7965 89
all 7966
imp 7967 89
imp 108 7968
imp 5821 7969
all 7970
all 7971
spec 157 17 2509
spec 7972 17 7973
spec 7962 1 7974
spec 7952 5 7975
mp 6763 7976 6798
mp 204 7977 2509
mp 7917 7946 7978
imp 1748 89
all 7980
imp 7981 89
imp 945 7982
imp 7983 89
imp 3275 7984
imp 7985 89
all 1746
imp 7987 89
imp 7986 7988
= 1677 395
imp 7990 89
imp 1000 7991
imp 7992 89
imp 7993 89
all 7994
imp 7995 89
imp 387 7996
imp 7997 89
imp 394 7998
imp 7999 89
all 7991
imp 8001 89
imp 8000 8002
all 8003
spec 1799 112 2509
spec 8004 17 8005
spec 7989 5 8006
mp 1777 8007 2509
mp 7913 7979 8008
intro 8009
mp 1828 2509 8010
= 563 148
imp 8012 89
all 8013
imp 8014 89
= 1567 146
imp 8016 89
all 8017
imp 8018 89
imp 7930 3350
imp 8019 8020
spec 3363 70 3364
spec 8021 112 8022
* 112 168
+ 8024 1
= 8025 148
imp 8026 89
all 8027
imp 8028 89
= 563 8024
imp 8030 89
all 8031
imp 8032 89
* 127 329
= 1567 8034
imp 8035 89
all 8036
imp 8037 89
+ 8034 1
= 8039 5
imp 8040 89
all 8041
imp 8042 89
imp 8043 3350
imp 8038 8044
spec 3363 1813 3364
spec 8045 70 8046
* 127 6
= 1567 8048
imp 8049 89
all 8050
imp 8051 89
imp 7986 8052
imp 945 8053
= 2231 1813
imp 8055 89
all 8056
imp 8057 89
imp 8000 8058
imp 387 8059
all 8060
spec 1821 112 2509
spec 8061 17 8062
spec 8054 5 8063
mp 499 8064 2509
mp 1777 8065 2509
mp 8033 8047 8066
= 8039 1743
imp 8068 89
all 8069
imp 8070 89
imp 3641 8071
imp 6432 8072
spec 7962 6 7974
spec 8073 1 8074
mp 6763 8075 6798
imp 204 89
spec 486 1 2509
spec 485 5 8078
mp 8077 8079 2509
mp 186 8076 8080
mp 8029 8067 8081
mp 8015 8023 8082
mp 1827 8083 2509
mp 3341 3342 8084
intro 8085
dne 8086
intro 8087
mp 1829 8011 8088
intro 8089
intro 8090
intro 8091
gen 8092
gen 8093
gen 8094
gen 8095
mp 1838 7911 8096
intro 8097
mp 1791 2509 2509
intro 8099
intro 8100
mp 1793 2509 8101
intro 8102
dne 8103
mp 387 8104 2509
+ 5 934
s 8106
+ 8107 1
= 8108 8024
imp 8109 89
all 8110
imp 8111 89
= 563 8107
imp 8113 89
all 8114
imp 8115 89
+ 17 1733
s 8117
= 1567 8118
imp 8119 89
all 8120
imp 8121 89
+ 8118 1
= 8123 5
imp 8124 89
all 8125
imp 8126 89
imp 8127 3350
imp 8122 8128
+ 1 69
s 8130
spec 3363 8131 3364
spec 8129 1813 8132
= 329 8131
= 420 1
imp 8135 3350
spec 110 329 2509
spec 8136 8131 8137
= 420 193
= 1020 1
+ 1 1307
= 1 8106
= 8106 8
= 882 798
spec 66 17 2509
spec 8144 5 8145
refl 8130
law 8147
subst 8143 69 1307 8146 8148
subst 8142 8130 8141 8149 8148
+ 1307 1
* 17 112
+ 8152 1
+ 1 8152
= 8153 8154
spec 15 1307 2509
spec 8155 1 8156
= 1020 13
refl 1677
law 8159
subst 8158 69 1307 8146 8160
subst 8140 8151 8141 8157 8161
subst 8140 8141 8130 8150 8162
= 1 1020
subst 8164 1677 112 2509 8160
subst 2600 1677 8130 8163 8165
refl 329
law 8167
subst 8139 112 8130 8166 8168
mp 8134 8138 8169
mp 8116 8133 8170
+ 112 934
+ 8172 1
= 8173 8024
imp 8174 89
all 8175
imp 8176 89
= 8108 8172
imp 8178 89
all 8179
imp 8180 89
+ 127 1733
= 8123 8182
imp 8183 89
all 8184
imp 8185 89
+ 8182 1
= 8187 5
imp 8188 89
all 8189
imp 8190 89
imp 8191 8127
imp 8186 8192
+ 112 1977
s 8194
+ 8195 1
= 8196 17
imp 8197 89
all 8198
imp 8199 89
= 8196 5
imp 8201 89
all 8202
imp 8203 89
imp 108 8204
imp 8200 8205
all 8206
+ 17 69
spec 125 8131 2509
spec 8207 8208 8209
spec 8193 1813 8210
= 1766 934
imp 8212 89
all 8213
imp 8214 89
= 169 127
imp 8216 89
all 8217
imp 8218 89
+ 127 5
= 8123 8220
imp 8221 89
all 8222
imp 8223 89
imp 7926 8224
imp 8219 8225
+ 112 17
s 8227
+ 8228 1
= 8229 1037
imp 8230 89
all 8231
imp 8232 89
imp 108 8233
imp 1732 8234
all 8235
spec 1811 1 2509
spec 1810 17 8237
spec 8236 69 8238
spec 8226 69 8239
mp 1000 8240 2509
spec 92 69 2509
mp 8215 8241 8242
mp 8181 8211 8243
= 8208 1813
= 8172 1
imp 8246 8191
spec 110 8208 2509
spec 8247 1813 8248
+ 1307 17
= 1 8024
= 8024 1
* 17 2658
+ 51 17
* 112 8254
= 8255 1
+ 17 1307
+ 1 112
= 113 8258
spec 15 17 2509
spec 8259 1307 8260
* 17 51
+ 8262 69
* 112 51
+ 8264 934
= 8265 1
= 8172 113
refl 8208
law 8268
subst 8267 69 1307 8146 8269
+ 1 934
= 8265 8271
spec 53 17 2509
refl 8263
law 8274
subst 8272 8262 17 8273 8275
subst 8266 8208 8257 8270 8276
* 112 304
+ 8264 882
= 8278 8279
* 127 8
* 127 1
+ 1743 8282
= 8281 8283
all 8284
spec 74 17 2509
spec 8285 51 8286
spec 8280 5 8287
subst 8256 8263 8257 8277 8288
subst 8256 8257 8250 8261 8289
= 8024 882
= 4543 1
+ 17 0
s 8293
= 8294 193
add0 5
law 8296
refl 2702
law 8298
subst 8295 2701 5 8297 8299
addS 5 0
law 8301
subst 8292 2702 6 8300 8302
subst 4544 2603 6 8303 4549
subst 2601 2603 2658 4547 8304
refl 1813
law 8306
subst 8291 6 2658 8305 8307
subst 8252 8253 8250 8290 8308
subst 8251 1813 8250 8309 8307
subst 8246 8257 8250 8261 8270
subst 8246 8250 1813 8310 8311
mp 8245 8249 8312
mp 8177 8244 8313
mp 8112 8171 8314
intro 8315
mp 1678 2509 2509
intro 8317
intro 8318
mp 1680 2509 8319
intro 8320
dne 8321
mp 1678 8316 8322
intro 8323
mp 1000 8324 4496
intro 8325
mp 1681 8326 2509
mp 8033 2509 8327
intro 8328
gen 8329
mp 1683 8105 8330
intro 8331
dne 8332
intro 8333
intro 8334
gen 8335
gen 8336
gen 8337
mp 1822 8098 8338
intro 8339
+ 420 17
+ 8341 1
= 8342 135
imp 8343 89
all 8344
imp 8345 89
= 1802 8341
imp 8347 89
all 8348
imp 8349 89
+ 252 112
s 8351
+ 8352 1
+ 531 112
= 8353 8354
imp 8355 89
all 8356
imp 8357 89
+ 8354 1
= 8359 5
imp 8360 89
all 8361
imp 8362 89
= 8353 5
imp 8364 89
all 8365
imp 8366 89
imp 8363 8367
imp 8358 8368
+ 1417 1
= 8370 17
imp 8371 89
all 8372
imp 8373 89
= 8370 5
imp 8375 89
all 8376
imp 8377 89
imp 108 8378
imp 8374 8379
all 8380
+ 329 5
s 135
spec 125 8383 2509
spec 8381 8382 8384
spec 8369 25 8385
= 8383 8382
= 1801 1
imp 8388 8367
spec 110 8383 2509
spec 8389 8382 8390
= 1 8341
s 128
= 563 8393
spec 11 112 2509
spec 8394 5 8395
refl 8382
law 8397
subst 8392 8382 8383 8396 8398
mp 8387 8391 8399
mp 8350 8386 8400
= 1567 127
imp 8402 89
all 8403
imp 8404 89
= 8359 8220
imp 8406 89
all 8407
imp 8408 89
imp 121 8409
imp 8405 8410
= 2231 252
imp 8412 89
all 8413
imp 8414 89
+ 748 17
+ 8416 1
= 8417 1037
imp 8418 89
all 8419
imp 8420 89
imp 108 8421
imp 8415 8422
all 8423
= 1942 112
imp 8425 89
all 8426
imp 8427 89
+ 1941 17
+ 8429 1
= 8430 135
imp 8431 89
all 8432
imp 8433 89
imp 108 8434
imp 8428 8435
all 8436
all 8437
spec 144 329 2509
spec 8438 17 8439
spec 8424 5 8440
spec 8411 1 8441
mp 840 8442 2509
mp 108 8443 2509
mp 8346 8401 8444
intro 8445
intro 8446
gen 8447
gen 8448
gen 8449
gen 8450
mp 1812 8340 8451
intro 8452
imp 1704 89
all 8454
imp 393 3155
= 1712 252
imp 8457 89
all 8458
imp 8459 89
imp 8460 89
imp 292 8461
imp 8462 89
imp 387 8463
imp 8464 89
imp 8456 8465
imp 8466 89
imp 8467 89
all 8468
imp 8469 89
spec 1727 17 2509
spec 8470 5 8471
spec 1768 1 2509
= 7922 252
imp 8474 89
imp 1742 8475
imp 8476 89
imp 8477 89
all 8478
imp 8479 89
imp 945 8480
imp 8481 89
imp 1518 8482
imp 8483 89
imp 1517 3155
+ 8282 5
= 8486 252
imp 8487 89
all 8488
imp 8489 89
imp 8490 89
imp 1765 8491
imp 8492 89
imp 945 8493
imp 8494 89
imp 8485 8495
imp 8496 89
imp 8497 1767
imp 8484 8498
= 7954 395
imp 8500 89
imp 1976 8501
imp 8502 89
imp 8503 89
all 8504
imp 8505 89
imp 1497 8506
imp 8507 89
imp 2212 8508
imp 8509 89
= 1 252
imp 1971 8511
+ 5975 5
= 8513 395
imp 8514 89
all 8515
imp 8516 89
imp 8517 89
imp 1742 8518
imp 8519 89
imp 1497 8520
imp 8521 89
imp 8512 8522
imp 8523 89
imp 8524 1745
imp 8510 8525
all 8526
= 1766 309
imp 8528 89
imp 1765 8529
imp 8530 89
imp 8531 89
all 8532
imp 8533 89
imp 499 8534
imp 8535 89
imp 506 8536
imp 8537 89
= 1 395
imp 505 8539
= 1693 309
imp 8541 89
all 8542
imp 8543 89
imp 8544 89
imp 1000 8545
imp 8546 89
imp 499 8547
imp 8548 89
imp 8540 8549
imp 8550 89
imp 8551 7990
imp 8538 8552
all 8553
all 8554
spec 1789 112 2509
spec 8555 17 8556
spec 8527 5 8557
spec 8499 1 8558
mp 1777 8559 2509
mp 1704 8560 2509
mp 1678 8473 8561
intro 8562
mp 7913 2509 8563
intro 8564
gen 8565
mp 8455 8472 8566
intro 8567
dne 8568
intro 8569
gen 8570
gen 8571
gen 8572
mp 1800 8453 8573
intro 8574
imp 8497 1770
imp 8484 8576
imp 945 8577
imp 8524 1748
imp 8510 8579
imp 1497 8580
all 8581
imp 8551 7993
imp 8538 8583
imp 499 8584
all 8585
all 8586
spec 1783 112 2509
spec 8587 17 8588
spec 8582 5 8589
spec 8578 1 8590
mp 499 8591 3779
mp 1777 8592 2509
mp 1704 8593 2509
mp 1680 8594 8319
intro 8595
dne 8596
mp 1678 2509 8597
intro 8598
mp 1692 2509 2509
intro 8600
intro 8601
mp 1703 2509 8602
intro 8603
dne 8604
mp 505 8605 2509
spec 3 1 2509
= 934 1
* 0 5
spec 49 5 2509
* 1 17
= 934 8611
refl 69
law 8613
subst 8612 17 0 2509 8614
subst 8608 8609 0 8610 8615
subst 8158 69 0 8616 8160
subst 8140 2 1 8607 8617
subst 8140 1 112 8606 8618
mp 1678 2509 8619
intro 8620
mp 2508 8599 8621
intro 8622
dne 8623
intro 8624
intro 8625
gen 8626
gen 8627
gen 8628
gen 8629
mp 1790 8575 8630
intro 8631
mp 499 7274 2509
= 1020 127
imp 8634 89
imp 8219 8635
imp 8636 89
+ 8282 17
= 8638 252
imp 8639 89
all 8640
imp 8641 89
imp 8642 89
imp 8219 8643
imp 8644 89
imp 1732 8640
imp 8646 89
= 1978 395
imp 8648 89
imp 1976 8649
imp 8650 89
= 5 17
imp 8652 89
imp 2983 8653
+ 7955 1
= 8655 395
imp 8656 89
imp 1976 8657
imp 8658 89
= 127 5
imp 8660 1751
imp 8661 89
imp 8659 8662
imp 7311 8663
spec 7340 1 7396
spec 8664 17 8665
mp 7302 8666 2509
mp 8647 8667 2509
mp 8652 2509 2509
intro 8669
intro 8670
mp 8654 8668 8671
intro 8672
dne 8673
subst 8651 5 17 8674 2509
intro 8675
mp 1732 2509 2509
mp 8639 8677 2509
intro 8678
mp 8647 8676 8679
mp 1738 2509 8680
intro 8681
gen 8682
mp 8641 2509 8683
intro 8684
dne 8685
intro 8686
mp 8642 2509 2509
intro 8688
intro 8689
mp 8644 2509 8690
intro 8691
dne 8692
mp 8642 8687 8693
intro 8694
mp 8219 2509 2509
intro 8696
intro 8697
mp 8644 2509 8698
intro 8699
dne 8700
mp 8219 8695 8701
intro 8702
= 5 127
imp 1517 8704
imp 945 8645
imp 8706 89
imp 8705 8707
mp 8706 2509 2509
intro 8709
intro 8710
mp 8708 2509 8711
intro 8712
dne 8713
mp 945 8714 2509
mp 8645 8703 8715
intro 8716
mp 1767 8717 7437
intro 8718
mp 1765 8719 7445
intro 8720
mp 1770 8721 2509
mp 8637 2509 8722
intro 8723
gen 8724
mp 1772 8633 8725
intro 8726
dne 8727
intro 8728
intro 8729
intro 8730
gen 8731
gen 8732
gen 8733
gen 8734
mp 1784 8632 8735
intro 8736
= 252 193
imp 8738 89
all 8739
spec 923 127 2509
= 304 329
imp 8742 89
all 8743
imp 8744 89
= 304 420
imp 8746 89
all 8747
imp 8748 89
imp 1596 308
imp 8749 8750
spec 4481 168 4482
spec 8751 127 8752
spec 4485 17 4486
mp 3772 8754 3774
mp 8745 8753 8755
intro 8677
intro 8757
mp 1737 2509 8758
intro 8759
dne 8760
mp 1732 8756 8761
mp 1497 8741 8762
= 127 17
imp 1749 89
imp 8764 8765
imp 8766 89
= 563 6
imp 8768 89
all 8769
imp 8770 89
* 193 127
+ 8772 112
= 8773 395
imp 8774 89
imp 8771 8775
imp 8776 89
* 193 17
+ 8778 5
= 8779 395
imp 8780 89
imp 173 8781
imp 8782 89
= 1511 112
imp 8784 89
all 8785
imp 8786 89
= 252 1
imp 2230 8788
imp 7539 8789
spec 214 127 2509
spec 8790 17 8791
= 330 168
imp 8793 89
all 8794
imp 8795 89
* 6 112
+ 8797 17
= 8798 309
+ 58 127
= 8800 309
imp 8801 562
imp 8799 8802
imp 8796 8803
= 563 329
imp 8805 89
all 8806
imp 8807 89
* 168 5
+ 8809 112
= 8810 400
* 168 1
+ 8812 252
= 8813 400
imp 8814 204
imp 8811 8815
imp 8808 8816
all 8817
= 1567 420
imp 8819 89
all 8820
imp 8821 89
+ 6806 127
= 8823 511
= 617 511
imp 8825 204
imp 8824 8826
imp 8822 8827
all 8828
all 8829
= 598 1519
= 601 1519
imp 8832 204
imp 8831 8833
imp 597 8834
all 8835
all 8836
all 8837
= 598 2159
= 601 2159
imp 8840 204
imp 8839 8841
imp 597 8842
all 8843
all 8844
all 8845
all 8846
spec 610 395 2509
spec 8847 1 8848
spec 8838 5 8849
spec 8830 112 8850
spec 8818 17 8851
spec 8804 127 8852
mp 173 8853 2509
mp 8780 8854 2509
mp 8774 8855 2509
mp 8787 8792 8856
= 1567 168
imp 8858 89
all 8859
imp 8860 89
* 6 252
+ 8862 127
= 8863 309
+ 58 17
= 8865 309
imp 8866 2230
imp 8864 8867
imp 8861 8868
= 2231 329
imp 8870 89
all 8871
imp 8872 89
+ 8809 252
= 8874 400
+ 8812 112
= 8876 400
imp 8877 204
imp 8875 8878
imp 8873 8879
all 8880
= 1942 420
imp 8882 89
all 8883
imp 8884 89
+ 6806 395
= 8886 511
imp 8887 8826
imp 8885 8888
all 8889
all 8890
spec 8838 112 8849
spec 8891 5 8892
spec 8881 127 8893
spec 8869 17 8894
mp 8771 8895 2509
mp 8774 8896 2509
mp 8780 8897 2509
mp 6707 8857 8898
mp 8764 2509 8899
+ 8772 5
= 8773 8901
= 3243 42
imp 8903 8764
+ 1 252
= 8905 13
imp 8906 7334
all 8907
spec 46 112 2509
spec 8908 5 8909
spec 8904 8772 8910
= 8863 1
= 309 1
= 8798 8865
refl 127
law 8915
subst 8511 127 17 8899 8916
refl 8779
law 8918
subst 8914 17 127 8917 8919
= 1 8798
subst 8921 8779 395 2509 8919
subst 8913 8779 8901 8920 8922
subst 8912 395 8901 8923 2509
mp 8902 8911 8924
mp 1749 8900 8925
intro 8926
intro 8927
mp 8780 2509 2509
intro 8929
intro 8930
mp 8782 2509 8931
intro 8932
dne 8933
mp 8780 8928 8934
intro 8935
mp 173 2509 2509
intro 8937
intro 8938
mp 8782 2509 8939
intro 8940
dne 8941
mp 173 8936 8942
intro 8943
+ 798 17
= 8945 309
imp 8946 89
imp 3641 8947
imp 8948 89
subst 8949 252 193 2509 2509
mp 8783 8944 8950
intro 8951
mp 8774 2509 2509
intro 8953
intro 8954
mp 8776 2509 8955
intro 8956
dne 8957
mp 8774 8952 8958
intro 8959
mp 8771 2509 2509
intro 8961
intro 8962
mp 8776 2509 8963
intro 8964
dne 8965
mp 8771 8960 8966
intro 8967
* 1 252
+ 8969 127
= 8970 309
imp 8971 89
imp 3350 8972
imp 8973 89
subst 8974 252 193 2509 2509
mp 8777 8968 8975
mp 8767 2509 8976
intro 8977
gen 8978
mp 8740 8763 8979
intro 8980
dne 8981
intro 8982
intro 8983
gen 8984
gen 8985
gen 8986
gen 8987
gen 8988
gen 8989
mp 1761 8737 8990
intro 8991
= 1677 127
imp 8993 89
imp 1000 8994
imp 8995 89
imp 8996 89
all 8997
imp 8998 89
imp 8999 89
all 9000
imp 9001 89
imp 308 9002
spec 1689 5 2509
spec 9003 1 9004
spec 3173 1 3174
mp 97 9006 4488
subst 191 0 1 2509 3230
mp 191 2509 9008
intro 9009
mp 3171 9007 9010
mp 308 9005 9011
imp 8455 89
imp 8497 89
all 9014
imp 9015 89
spec 9014 1 2509
imp 1770 8497
imp 1748 8524
all 9019
imp 7993 8551
all 9021
all 9022
spec 1708 112 2509
spec 9023 17 9024
spec 9020 5 9025
spec 9018 1 9026
mp 1681 9027 2509
mp 1704 9017 9028
intro 9029
mp 9016 2509 9030
intro 9031
gen 9032
mp 1683 2509 9033
intro 9034
dne 9035
mp 9013 2509 9036
intro 9037
gen 9038
mp 1686 9012 9039
intro 9040
dne 9041
mp 1726 2509 9042
intro 9043
= 5 5
imp 191 9045
+ 59 17
= 9047 17
imp 9048 89
all 9049
imp 9050 89
imp 9051 89
imp 186 9052
imp 9053 89
imp 308 9054
imp 9055 89
imp 9046 9056
imp 9057 89
spec 1724 5 2509
intro 3000
mp 9046 2509 9060
spec 4474 1 4475
mp 308 9062 2509
mp 3170 9063 6908
intro 9064
dne 9065
intro 9066
mp 9055 9061 9067
intro 9068
mp 9058 9059 9069
intro 9070
mp 1726 2509 9071
intro 9072
mp 192 9044 9073
intro 9074
dne 9075
gen 9076
gen 9077
mp 1728 8992 9078
intro 9079
mp 1692 2509 4502
mp 1000 2509 4496
spec 1695 5 2509
mp 1678 9083 8322
intro 9084
mp 1697 9082 9085
intro 9086
intro 9087
mp 1701 9081 9088
intro 9089
intro 9090
gen 9091
gen 9092
gen 9093
gen 9094
mp 1709 9080 9095
intro 9096
spec 923 1 2509
mp 308 9098 2509
imp 1892 89
all 9100
imp 9101 89
= 1677 252
imp 9103 89
imp 1000 9104
imp 9105 89
imp 9106 89
all 9107
imp 9108 89
imp 9109 89
all 9110
imp 9111 89
subst 1710 5 193 2509 3000
= 7 168
imp 9114 89
all 9115
imp 9116 89
+ 8812 5
= 9118 127
imp 9119 89
all 9120
imp 9121 89
imp 9122 89
imp 9117 9123
imp 9124 89
imp 9125 89
all 9126
spec 735 1 2509
spec 734 17 9128
= 7 420
imp 9130 89
all 9131
imp 9132 89
+ 6806 1
= 9134 252
imp 9135 89
imp 9133 9136
imp 9137 89
imp 9138 89
all 9139
imp 9140 89
imp 9141 89
all 9142
imp 9143 89
= 7 531
imp 9145 89
all 9146
imp 9147 89
+ 421 1
= 9149 395
imp 9150 89
imp 9148 9151
imp 9152 89
imp 9153 89
all 9154
imp 9155 89
imp 9156 89
all 9157
imp 9158 89
spec 9157 1 2509
imp 615 9120
imp 9161 89
spec 9139 5 2509
mp 615 2509 2509
mp 9119 9164 2509
intro 9165
mp 9162 9163 9166
intro 9167
mp 9141 9160 9168
intro 9169
mp 9159 2509 9170
intro 9171
gen 9172
mp 9121 2509 9173
intro 9174
dne 9175
intro 9176
mp 9122 2509 2509
intro 9178
intro 9179
mp 9124 2509 9180
intro 9181
dne 9182
mp 9122 9177 9183
intro 9184
mp 9117 2509 2509
intro 9186
intro 9187
mp 9124 2509 9188
intro 9189
dne 9190
mp 9117 9185 9191
intro 9192
mp 9125 9193 2509
mp 9144 2509 9194
intro 9195
gen 9196
mp 9127 9129 9197
intro 9198
dne 9199
subst 9112 193 5 9113 9200
mp 9102 2509 9201
intro 9202
gen 9203
mp 196 9099 9204
intro 9205
dne 9206
intro 9207
gen 9208
gen 9209
mp 1690 9097 9210
intro 9211
imp 1592 89
imp 1596 89
imp 9214 562
spec 490 17 2509
spec 9215 5 9216
spec 4481 1 4482
spec 4480 112 9218
imp 2299 308
imp 3306 308
all 9221
spec 835 127 2509
spec 6411 127 6412
mp 3934 9224 6414
mp 1510 9225 2509
mp 1497 9223 9226
spec 9222 5 9227
spec 9220 1 9228
mp 1404 9229 2509
mp 308 9219 9230
mp 562 9231 2509
mp 945 3730 9232
mp 1588 9233 2509
mp 1592 9234 2509
mp 1404 9235 2509
mp 1596 3366 9236
mp 562 9237 2509
mp 3341 3342 9238
intro 9239
mp 9213 9217 9240
intro 9241
intro 9242
intro 9243
intro 9244
gen 9245
gen 9246
gen 9247
gen 9248
gen 9249
mp 1676 9212 9250
intro 9251
+ 5 112
+ 9253 1
+ 17 112
= 9254 9255
imp 9256 89
all 9257
imp 9258 89
= 19 135
imp 9260 89
all 9261
imp 9262 89
imp 9263 956
spec 166 1 2509
spec 165 5 9265
spec 9264 17 9266
= 159 9255
imp 9268 89
all 9269
imp 9270 89
= 9254 135
imp 9272 89
all 9273
imp 9274 89
+ 17 127
+ 9276 1
= 9277 133
imp 9278 89
all 9279
imp 9280 89
= 134 5
imp 9282 89
all 9283
imp 9284 89
= 9277 5
imp 9286 89
all 9287
imp 9288 89
imp 9285 9289
imp 9281 9290
+ 5 17
+ 112 252
+ 9293 1
= 9294 17
imp 9295 89
all 9296
imp 9297 89
= 9294 5
imp 9299 89
all 9300
imp 9301 89
imp 108 9302
imp 9298 9303
all 9304
spec 125 42 2509
spec 9305 25 9306
spec 9291 9292 9307
= 42 25
= 9253 1
imp 9310 9289
spec 110 42 2509
spec 9311 25 9312
= 1 135
spec 8259 1 8260
refl 25
law 9316
subst 9314 25 42 9315 9317
mp 9309 9313 9318
mp 9275 9308 9319
= 128 9255
imp 9321 89
all 9322
imp 9323 89
= 134 252
imp 9325 89
all 9326
imp 9327 89
imp 3158 9285
imp 9328 9329
+ 8351 1
= 9331 17
imp 9332 89
all 9333
imp 9334 89
= 9331 5
imp 9336 89
all 9337
imp 9338 89
imp 108 9339
imp 9335 9340
all 9341
spec 125 25 2509
spec 9342 112 9343
spec 9330 9292 9344
mp 1661 9345 2509
= 112 9292
imp 2600 3158
spec 110 112 2509
spec 9348 9292 9349
spec 8259 5 8260
= 1 8227
mp 1653 2509 2509
intro 9353
intro 9354
mp 1656 2509 9355
intro 9356
dne 9357
= 113 135
imp 9359 89
all 9360
imp 9361 89
= 128 133
imp 9363 89
all 9364
imp 9365 89
imp 9285 1117
imp 9366 9367
= 1511 17
imp 9369 89
all 9370
imp 9371 89
imp 108 3158
imp 9372 9373
all 9374
spec 125 17 2509
spec 9375 25 9376
spec 9368 112 9377
= 25 25
spec 9360 1 2509
mp 9379 9380 9317
intro 9381
mp 9362 9378 9382
mp 1661 9383 2509
mp 1651 9358 9384
refl 18
law 9386
subst 9352 18 112 9385 9387
subst 2600 18 9292 9351 9388
mp 9347 9350 9389
mp 9324 9346 9390
mp 9271 9320 9391
mp 9259 9267 9392
intro 9393
intro 9394
gen 9395
gen 9396
gen 9397
gen 9398
mp 1667 9252 9399
intro 9400
imp 1306 89
spec 485 0 8078
= 169 17
imp 9404 89
all 9405
imp 9406 89
spec 181 5 2509
imp 1117 3641
imp 3383 9409
imp 108 1596
imp 3452 9411
all 9412
spec 125 6 2509
spec 9413 17 9414
spec 9410 5 9415
imp 1610 325
all 9417
all 9418
= 1567 1615
imp 9420 89
all 9421
imp 9422 89
+ 1620 252
= 17 9424
imp 9425 89
all 9426
imp 9427 89
imp 9428 89
imp 9423 9429
imp 9430 89
imp 9431 89
imp 9419 9432
imp 9433 89
imp 9434 89
imp 232 9435
imp 9436 89
imp 9437 89
all 9438
imp 9439 89
imp 9440 89
all 9441
imp 9442 89
= 7 51
imp 9444 89
all 9445
imp 9446 89
imp 1610 416
all 9448
all 9449
imp 9450 1629
imp 9451 89
imp 9452 89
imp 232 9453
imp 9454 89
imp 9455 89
all 9456
imp 9457 89
imp 9458 89
all 9459
imp 9460 89
imp 9461 3641
imp 1610 9462
imp 584 9463
imp 499 9464
imp 495 9465
imp 2327 3350
imp 1592 9467
imp 3379 9468
imp 1497 9469
imp 2158 9470
all 9471
all 9472
= 1567 401
imp 9474 89
all 9475
imp 9476 89
imp 9477 89
imp 1566 9478
imp 9479 89
imp 9480 89
imp 4597 9481
imp 9482 89
imp 9483 89
all 9484
imp 9485 89
imp 945 9486
imp 3392 9487
imp 9488 89
imp 1518 9489
imp 9490 89
imp 9491 89
imp 4583 9492
imp 9493 89
imp 3306 1596
imp 1592 9495
imp 9494 9496
imp 945 9497
imp 3392 9498
all 9499
all 9500
all 9501
spec 1605 17 2509
spec 9502 5 9503
spec 9473 1 9504
spec 1602 51 9505
spec 9466 17 9506
mp 383 9507 2509
imp 1117 308
imp 945 9509
spec 4481 17 4482
spec 9510 5 9511
spec 6411 17 6412
mp 3934 9513 6414
mp 383 9514 2509
mp 499 9512 9515
mp 117 9516 2509
mp 387 9508 9517
mp 473 9518 2509
spec 175 1 2509
spec 174 0 9520
mp 1306 9521 2509
mp 9447 9519 9522
spec 1640 17 2509
mp 9443 9523 9524
mp 1201 9416 9525
mp 117 9526 2509
mp 9407 9408 9527
intro 9528
mp 9402 9403 9529
intro 9530
intro 9531
intro 9532
gen 9533
gen 9534
gen 9535
mp 1647 9401 9536
intro 9537
imp 1610 706
all 9539
all 9540
imp 9541 1629
imp 9542 89
imp 9543 89
imp 232 9544
imp 9545 89
imp 9546 89
all 9547
imp 9548 89
imp 9549 89
all 9550
imp 9551 89
spec 56 1 2509
* 112 127
s 9554
+ 9555 1
= 9556 1615
imp 9557 89
all 9558
imp 9559 89
+ 1620 9554
= 17 9561
imp 9562 89
all 9563
imp 9564 89
imp 9565 89
imp 9560 9566
imp 9567 89
imp 9568 89
imp 9541 9569
imp 9570 89
imp 9571 89
imp 232 9572
imp 9573 89
imp 9574 89
all 9575
imp 9576 89
imp 9577 89
all 9578
imp 9579 89
imp 720 9580
spec 1248 1 2509
spec 1247 0 9582
spec 9581 51 9583
spec 287 1 2509
mp 287 9584 9585
subst 9552 55 1 9553 9586
gen 9587
mp 1641 9538 9588
intro 9589
+ 691 1
= 9591 17
imp 9592 89
all 9593
imp 9594 89
* 17 309
= 2231 9596
imp 9597 89
all 9598
imp 9599 89
+ 9596 1
= 9601 5
imp 9602 89
all 9603
imp 9604 89
imp 9605 3360
imp 9600 9606
= 1942 17
imp 9608 89
all 9609
imp 9610 89
imp 108 3490
imp 9611 9612
all 9613
spec 125 420 2509
spec 9614 8969 9615
spec 9607 5 9616
mp 1571 9617 2509
= 169 1943
imp 9619 89
all 9620
imp 9621 89
imp 9622 1535
all 9623
all 9624
* 112 400
s 9626
+ 9627 1
s 748
* 9629 5
s 9630
= 9628 9631
imp 9632 89
all 9633
imp 9634 89
* 1 9631
+ 9636 9626
= 17 9637
imp 9638 89
all 9639
imp 9640 89
imp 9641 89
imp 9635 9642
imp 9643 89
imp 9644 89
imp 9625 9645
imp 9646 89
imp 9647 89
imp 232 9648
imp 9649 89
imp 9650 89
all 9651
imp 9652 89
imp 9653 89
all 9654
imp 9655 89
= 169 4755
imp 9657 89
all 9658
imp 9659 89
imp 9660 2175
all 9661
all 9662
* 127 511
s 9664
+ 9665 1
s 1941
* 9667 5
s 9668
= 9666 9669
imp 9670 89
all 9671
imp 9672 89
* 1 9669
+ 9674 9664
= 17 9675
imp 9676 89
all 9677
imp 9678 89
imp 9679 89
imp 9673 9680
imp 9681 89
imp 9682 89
imp 9663 9683
imp 9684 89
imp 9685 89
imp 232 9686
imp 9687 89
imp 9688 89
all 9689
imp 9690 89
imp 9691 89
all 9692
imp 9693 89
imp 2189 9605
imp 9694 9695
imp 8405 9696
imp 2058 9697
= 169 4888
imp 9699 89
all 9700
imp 9701 89
imp 9702 1937
all 9703
all 9704
s 1943
* 9706 5
s 9707
= 563 9708
imp 9709 89
all 9710
imp 9711 89
* 1 9708
+ 9713 127
= 17 9714
imp 9715 89
all 9716
imp 9717 89
imp 9718 89
imp 9712 9719
imp 9720 89
imp 9721 89
imp 9705 9722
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
imp 3427 108
imp 9733 9734
imp 8415 9735
imp 4632 9736
all 9737
= 169 5299
imp 9739 89
all 9740
imp 9741 89
imp 9742 2016
all 9743
all 9744
s 4755
* 9746 5
s 9747
= 563 9748
imp 9749 89
all 9750
imp 9751 89
* 1 9748
+ 9753 127
= 17 9754
imp 9755 89
all 9756
imp 9757 89
imp 9758 89
imp 9752 9759
imp 9760 89
imp 9761 89
imp 9745 9762
imp 9763 89
imp 9764 89
imp 232 9765
imp 9766 89
imp 9767 89
all 9768
imp 9769 89
imp 9770 89
all 9771
imp 9772 89
imp 9773 7822
imp 8428 9774
imp 4696 9775
all 9776
all 9777
spec 7845 329 7846
spec 9778 17 9779
spec 9738 8969 9780
spec 9698 5 9781
mp 2132 9782 7853
mp 840 9783 2509
* 112 511
s 9785
+ 9786 1
= 9787 9669
imp 9788 89
all 9789
imp 9790 89
+ 9674 9785
= 17 9792
imp 9793 89
all 9794
imp 9795 89
imp 9796 89
imp 9791 9797
imp 9798 89
imp 9799 89
imp 9663 9800
imp 9801 89
imp 9802 89
imp 232 9803
imp 9804 89
imp 9805 89
all 9806
imp 9807 89
imp 9808 89
all 9809
imp 9810 89
imp 3664 9811
imp 752 1937
all 9813
all 9814
* 112 1519
s 9816
+ 9817 1
= 9818 758
imp 9819 89
all 9820
imp 9821 89
+ 763 9816
= 17 9823
imp 9824 89
all 9825
imp 9826 89
imp 9827 89
imp 9822 9828
imp 9829 89
imp 9830 89
imp 9815 9831
imp 9832 89
imp 9833 89
imp 232 9834
imp 9835 89
imp 9836 89
all 9837
imp 9838 89
imp 9839 89
all 9840
imp 9841 89
imp 3486 9842
all 9843
spec 1248 252 2509
spec 9844 112 9845
spec 9812 1 9846
mp 1562 9847 2509
mp 9656 9784 9848
mp 7732 9849 2509
mp 9595 9618 9850
intro 9851
mp 1571 9852 7866
intro 9853
mp 1566 9854 7874
intro 9855
mp 1574 9856 7882
intro 9857
mp 1562 9858 7890
intro 9859
mp 1577 9860 2509
mp 3346 2509 9861
intro 9862
gen 9863
mp 1579 7715 9864
intro 9865
dne 9866
intro 9867
intro 9868
intro 9869
intro 9870
intro 9871
gen 9872
gen 9873
gen 9874
gen 9875
gen 9876
mp 1606 9590 9877
intro 9878
= 882 5
imp 9880 89
all 9881
imp 9882 89
imp 192 121
imp 9883 9884
spec 1354 5 2509
spec 9885 1 9886
imp 3397 1535
all 9888
all 9889
= 1567 3402
imp 9891 89
all 9892
imp 9893 89
+ 3407 252
= 17 9895
imp 9896 89
all 9897
imp 9898 89
imp 9899 89
imp 9894 9900
imp 9901 89
imp 9902 89
imp 9890 9903
imp 9904 89
imp 9905 89
imp 232 9906
imp 9907 89
imp 9908 89
all 9909
imp 9910 89
imp 9911 89
all 9912
imp 9913 89
imp 1562 9883
imp 9914 9915
imp 2270 9916
imp 1920 2175
all 9918
all 9919
imp 9920 7810
imp 9921 89
imp 9922 89
imp 232 9923
imp 9924 89
imp 9925 89
all 9926
imp 9927 89
imp 9928 89
all 9929
imp 9930 89
imp 3664 1351
imp 9931 9932
imp 5070 9933
all 9934
imp 6174 1937
all 9936
all 9937
= 563 6179
imp 9939 89
all 9940
imp 9941 89
+ 6184 127
= 17 9943
imp 9944 89
all 9945
imp 9946 89
imp 9947 89
imp 9942 9948
imp 9949 89
imp 9950 89
imp 9938 9951
imp 9952 89
imp 9953 89
imp 232 9954
imp 9955 89
imp 9956 89
all 9957
imp 9958 89
imp 9959 89
all 9960
imp 9961 89
imp 510 1937
all 9963
all 9964
imp 9965 547
imp 9966 89
imp 9967 89
imp 232 9968
imp 9969 89
imp 9970 89
all 9971
imp 9972 89
imp 9973 89
all 9974
imp 9975 89
imp 9976 1351
imp 9962 9977
imp 5754 9978
all 9979
all 9980
imp 2019 1474
imp 9982 89
imp 9983 89
imp 232 9984
imp 9985 89
imp 9986 89
all 9987
imp 9988 89
imp 9989 89
all 9990
imp 9991 89
imp 2072 1351
imp 9992 9993
imp 132 9994
all 9995
all 9996
all 9997
spec 1492 127 2509
spec 9998 112 9999
spec 9981 17 10000
spec 9935 5 10001
spec 9917 1 10002
mp 132 10003 2509
mp 1485 10004 2509
mp 558 10005 2509
mp 1351 9887 10006
imp 1562 308
mp 1497 9223 2509
spec 9222 17 10009
spec 10008 1 10010
mp 558 10011 2509
mp 308 9062 10012
mp 3170 10013 6908
intro 10014
mp 192 10007 10015
intro 10016
intro 10017
intro 10018
intro 10019
gen 10020
gen 10021
gen 10022
gen 10023
gen 10024
mp 1506 9879 10025
intro 10026
imp 3306 89
all 10028
imp 3486 89
all 10030
imp 10031 89
spec 1359 252 2509
spec 10032 1 10033
= 8282 112
imp 10035 89
all 10036
imp 10037 89
= 5975 5
imp 10039 89
all 10040
imp 10041 89
imp 3653 9903
imp 10043 89
imp 10044 89
imp 232 10045
imp 10046 89
imp 10047 89
all 10048
imp 10049 89
imp 10050 89
all 10051
imp 10052 89
* 395 112
s 10054
+ 10055 1
= 10056 3402
imp 10057 89
all 10058
imp 10059 89
+ 3407 10054
= 17 10061
imp 10062 89
all 10063
imp 10064 89
imp 10065 89
imp 10060 10066
imp 10067 89
imp 10068 89
imp 3653 10069
imp 10070 89
imp 10071 89
imp 232 10072
imp 10073 89
imp 10074 89
all 10075
imp 10076 89
imp 10077 89
all 10078
imp 10079 89
* 309 127
s 10081
+ 10082 1
= 10083 1945
imp 10084 89
all 10085
imp 10086 89
+ 1950 10081
= 17 10088
imp 10089 89
all 10090
imp 10091 89
imp 10092 89
imp 10087 10093
imp 10094 89
imp 10095 89
imp 1940 10096
imp 10097 89
imp 10098 89
imp 232 10099
imp 10100 89
imp 10101 89
all 10102
imp 10103 89
imp 10104 89
all 10105
imp 10106 89
= 1743 1
imp 3708 10108
imp 10107 10109
imp 6177 9951
imp 10111 89
imp 10112 89
imp 232 10113
imp 10114 89
imp 10115 89
all 10116
imp 10117 89
imp 10118 89
all 10119
imp 10120 89
imp 6177 6515
imp 10122 89
imp 10123 89
imp 232 10124
imp 10125 89
imp 10126 89
all 10127
imp 10128 89
imp 10129 89
all 10130
imp 10131 89
imp 10132 104
imp 10121 10133
all 10134
imp 4739 1373
imp 10136 89
imp 10137 89
imp 232 10138
imp 10139 89
imp 10140 89
all 10141
imp 10142 89
imp 10143 89
all 10144
imp 10145 89
imp 4750 104
imp 10146 10147
all 10148
all 10149
spec 1389 395 2509
spec 10150 127 10151
spec 10135 882 10152
spec 10110 17 10153
imp 1069 1937
all 10155
all 10156
= 10083 6807
imp 10158 89
all 10159
imp 10160 89
+ 6812 10081
= 17 10162
imp 10163 89
all 10164
imp 10165 89
imp 10166 89
imp 10161 10167
imp 10168 89
imp 10169 89
imp 10157 10170
imp 10171 89
imp 10172 89
imp 232 10173
imp 10174 89
imp 10175 89
all 10176
imp 10177 89
imp 10178 89
all 10179
imp 10180 89
+ 2159 309
= 169 10182
imp 10183 89
all 10184
imp 10185 89
imp 10186 1937
all 10187
all 10188
* 309 112
s 10190
+ 10191 1
+ 511 252
s 10193
* 10194 5
s 10195
= 10192 10196
imp 10197 89
all 10198
imp 10199 89
* 1 10196
+ 10201 10190
= 17 10202
imp 10203 89
all 10204
imp 10205 89
imp 10206 89
imp 10200 10207
imp 10208 89
imp 10209 89
imp 10189 10210
imp 10211 89
imp 10212 89
imp 232 10213
imp 10214 89
imp 10215 89
all 10216
imp 10217 89
imp 10218 89
all 10219
imp 10220 89
imp 9976 10221
+ 1921 395
= 169 10223
imp 10224 89
all 10225
imp 10226 89
imp 10227 2016
all 10228
all 10229
+ 1519 127
s 10231
* 10232 5
s 10233
= 5855 10234
imp 10235 89
all 10236
imp 10237 89
* 1 10234
+ 10239 5853
= 17 10240
imp 10241 89
all 10242
imp 10243 89
imp 10244 89
imp 10238 10245
imp 10246 89
imp 10247 89
imp 10230 10248
imp 10249 89
imp 10250 89
imp 232 10251
imp 10252 89
imp 10253 89
all 10254
imp 10255 89
imp 10256 89
all 10257
imp 10258 89
imp 3573 10259
all 10260
= 2231 1945
imp 10262 89
all 10263
imp 10264 89
+ 1950 395
= 17 10266
imp 10267 89
all 10268
imp 10269 89
imp 10270 89
imp 10265 10271
imp 10272 89
imp 10273 89
imp 9920 10274
imp 10275 89
imp 10276 89
imp 232 10277
imp 10278 89
imp 10279 89
all 10280
imp 10281 89
imp 10282 89
all 10283
imp 10284 89
imp 9938 6515
imp 10286 89
imp 10287 89
imp 232 10288
imp 10289 89
imp 10290 89
all 10291
imp 10292 89
imp 10293 89
all 10294
imp 10295 89
imp 6133 3524
all 10297
all 10298
= 1415 6143
imp 10300 89
all 10301
imp 10302 89
+ 6148 1413
= 17 10304
imp 10305 89
all 10306
imp 10307 89
imp 10308 89
imp 10303 10309
imp 10310 89
imp 10311 89
imp 10299 10312
imp 10313 89
imp 10314 89
imp 232 10315
imp 10316 89
imp 10317 89
all 10318
imp 10319 89
imp 10320 89
all 10321
imp 10322 89
imp 5739 10323
all 10324
all 10325
imp 10296 10326
imp 1409 4832
all 10328
all 10329
imp 10330 1433
imp 10331 89
imp 10332 89
imp 232 10333
imp 10334 89
imp 10335 89
all 10336
imp 10337 89
imp 10338 89
all 10339
imp 10340 89
imp 6015 10341
all 10342
all 10343
imp 3573 10344
all 10345
spec 1450 395 2509
spec 10346 252 10347
spec 10327 112 10348
mp 10285 10349 2509
spec 10261 5 10350
spec 10222 1 10351
mp 3306 10352 2509
subst 10181 1037 127 2509 10353
mp 10080 10154 10354
mp 10053 10355 2509
= 882 882
= 8282 1743
imp 10358 89
spec 10359 1 2509
refl 882
law 10361
mp 10357 10360 10362
intro 10363
subst 10042 882 17 10356 10364
mp 10038 2509 10365
intro 10366
gen 10367
mp 10029 10034 10368
intro 10369
dne 10370
mp 886 2509 10371
intro 10372
gen 10373
mp 131 2509 10374
intro 10375
dne 10376
intro 10377
intro 10378
intro 10379
gen 10380
gen 10381
gen 10382
gen 10383
gen 10384
mp 1493 10027 10385
intro 10386
imp 752 527
all 10388
all 10389
imp 10390 772
imp 10391 89
imp 10392 89
imp 232 10393
imp 10394 89
imp 10395 89
all 10396
imp 10397 89
imp 10398 89
all 10399
imp 10400 89
+ 400 748
= 169 10402
imp 10403 89
all 10404
imp 10405 89
imp 10406 527
all 10407
all 10408
+ 395 420
s 10410
* 10411 5
s 10412
= 1415 10413
imp 10414 89
all 10415
imp 10416 89
* 1 10413
+ 10418 1413
= 17 10419
imp 10420 89
all 10421
imp 10422 89
imp 10423 89
imp 10417 10424
imp 10425 89
imp 10426 89
imp 10409 10427
imp 10428 89
imp 10429 89
imp 232 10430
imp 10431 89
imp 10432 89
all 10433
imp 10434 89
imp 10435 89
all 10436
imp 10437 89
imp 10401 10438
all 10439
imp 1446 10440
all 10441
imp 236 416
all 10443
all 10444
imp 10445 343
imp 10446 89
imp 10447 89
imp 232 10448
imp 10449 89
imp 10450 89
all 10451
imp 10452 89
imp 10453 89
all 10454
imp 10455 89
+ 309 0
= 169 10457
imp 10458 89
all 10459
imp 10460 89
imp 10461 416
all 10462
all 10463
s 1733
+ 10465 1
+ 252 0
s 10467
* 10468 5
s 10469
= 10466 10470
imp 10471 89
all 10472
imp 10473 89
* 1 10470
+ 10475 1733
= 17 10476
imp 10477 89
all 10478
imp 10479 89
imp 10480 89
imp 10474 10481
imp 10482 89
imp 10483 89
imp 10464 10484
imp 10485 89
imp 10486 89
imp 232 10487
imp 10488 89
imp 10489 89
all 10490
imp 10491 89
imp 10492 89
all 10493
imp 10494 89
imp 10456 10495
all 10496
ind 1446
+ 400 0
= 169 10499
imp 10500 89
all 10501
imp 10502 89
imp 10503 527
all 10504
all 10505
+ 395 0
s 10507
* 10508 5
s 10509
= 330 10510
imp 10511 89
all 10512
imp 10513 89
* 1 10510
+ 10515 112
= 17 10516
imp 10517 89
all 10518
imp 10519 89
imp 10520 89
imp 10514 10521
imp 10522 89
imp 10523 89
imp 10506 10524
imp 10525 89
imp 10526 89
imp 232 10527
imp 10528 89
imp 10529 89
all 10530
imp 10531 89
imp 10532 89
all 10533
imp 10534 89
= 1 69
= 70 17
imp 7565 721
spec 723 112 2509
spec 10538 1 10539
mp 10456 10540 2509
subst 3790 1 51 10541 3860
spec 53 5 2509
subst 10537 51 1 10542 10543
refl 59
law 10545
subst 10536 59 5 10544 10546
imp 1069 527
all 10548
all 10549
= 1567 6807
imp 10551 89
all 10552
imp 10553 89
+ 6812 252
= 17 10555
imp 10556 89
all 10557
imp 10558 89
imp 10559 89
imp 10554 10560
imp 10561 89
imp 10562 89
imp 10550 10563
imp 10564 89
imp 10565 89
imp 232 10566
imp 10567 89
imp 10568 89
all 10569
imp 10570 89
imp 10571 89
all 10572
imp 10573 89
+ 112 0
= 1 10575
add0 17
law 10577
refl 8293
law 10579
subst 10576 8293 17 10578 10580
subst 10574 17 8293 10581 2509
subst 10535 5 59 10547 10582
intro 10583
gen 10584
mp 10497 10498 10585
= 5 8969
imp 10587 89
imp 2299 10588
imp 10589 89
imp 10590 89
all 10591
= 169 1941
imp 10593 89
all 10594
imp 10595 89
imp 10596 1535
all 10597
all 10598
s 531
* 10600 5
s 10601
= 330 10602
imp 10603 89
all 10604
imp 10605 89
* 1 10602
+ 10607 112
= 17 10608
imp 10609 89
all 10610
imp 10611 89
imp 10612 89
imp 10606 10613
imp 10614 89
imp 10615 89
imp 10599 10616
imp 10617 89
imp 10618 89
imp 232 10619
imp 10620 89
imp 10621 89
all 10622
imp 10623 89
imp 10624 89
all 10625
imp 10626 89
* 1 395
= 5 10628
imp 10629 89
imp 2189 10630
imp 10631 89
imp 10632 89
all 10633
imp 10634 89
imp 10627 10635
imp 752 2175
all 10637
all 10638
imp 10639 772
imp 10640 89
imp 10641 89
imp 232 10642
imp 10643 89
imp 10644 89
all 10645
imp 10646 89
imp 10647 89
all 10648
imp 10649 89
* 1 309
= 5 10651
imp 10652 89
imp 9976 10653
imp 10654 89
imp 10655 89
all 10656
imp 10657 89
imp 10650 10658
all 10659
spec 808 127 2509
spec 10660 5 10661
spec 10636 1 10662
mp 10401 10663 2509
+ 511 1941
= 169 10665
imp 10666 89
all 10667
imp 10668 89
imp 10669 1535
all 10670
all 10671
s 2137
+ 10673 1
+ 309 531
s 10675
* 10676 5
s 10677
= 10674 10678
imp 10679 89
all 10680
imp 10681 89
* 1 10678
+ 10683 2137
= 17 10684
imp 10685 89
all 10686
imp 10687 89
imp 10688 89
imp 10682 10689
imp 10690 89
imp 10691 89
imp 10672 10692
imp 10693 89
imp 10694 89
imp 232 10695
imp 10696 89
imp 10697 89
all 10698
imp 10699 89
imp 10700 89
all 10701
imp 10702 89
+ 1519 1943
= 169 10704
imp 10705 89
all 10706
imp 10707 89
imp 10708 2175
all 10709
all 10710
s 10402
* 10712 5
s 10713
= 330 10714
imp 10715 89
all 10716
imp 10717 89
* 1 10714
+ 10719 112
= 17 10720
imp 10721 89
all 10722
imp 10723 89
imp 10724 89
imp 10718 10725
imp 10726 89
imp 10727 89
imp 10711 10728
imp 10729 89
imp 10730 89
imp 232 10731
imp 10732 89
imp 10733 89
all 10734
imp 10735 89
imp 10736 89
all 10737
imp 10738 89
* 882 252
* 1743 395
= 10741 1
* 112 8969
* 127 691
= 10744 8282
subst 1710 5 8969 2509 3000
refl 10743
law 10747
subst 10745 8969 5 10746 10748
* 1 1219
= 1 10744
= 10744 1
* 798 252
* 452 1
* 5 8282
= 10754 10755
spec 86 1 2509
spec 85 112 10757
spec 10756 252 10758
= 10741 10628
* 1 127
= 8282 10761
spec 66 112 2509
spec 10762 1 10763
refl 10740
law 10765
subst 10760 882 798 10764 10766
= 1 10741
* 1743 1
* 127 59
= 10769 10770
* 7955 1
* 252 59
= 10772 10773
all 10774
spec 86 112 2509
spec 10775 1 10776
spec 10771 252 10777
subst 10768 10740 10743 10778 10766
subst 10752 10740 10753 10767 10779
subst 10752 10753 10750 10759 10780
subst 10751 10743 10750 10781 10748
subst 10742 10753 10750 10759 10767
subst 10742 10750 10743 10782 10783
subst 10742 10743 148 10749 10784
imp 1069 2175
all 10786
all 10787
* 10081 511
s 10789
+ 10790 1
= 10791 6807
imp 10792 89
all 10793
imp 10794 89
+ 6812 10789
= 17 10796
imp 10797 89
all 10798
imp 10799 89
imp 10800 89
imp 10795 10801
imp 10802 89
imp 10803 89
imp 10788 10804
imp 10805 89
imp 10806 89
imp 232 10807
imp 10808 89
imp 10809 89
all 10810
imp 10811 89
imp 10812 89
all 10813
imp 10814 89
+ 127 168
= 8352 1
+ 51 9276
+ 252 329
= 1 10819
= 10819 1
+ 127 8254
+ 51 112
+ 252 10823
= 10824 1
+ 51 133
+ 51 8351
= 10827 304
= 1511 8905
spec 15 127 2509
spec 10829 17 10830
refl 10826
law 10832
subst 10828 133 9276 10831 10833
+ 252 304
+ 51 1511
= 10835 10836
+ 395 8
+ 5 2099
= 10838 10839
all 10840
spec 34 127 2509
spec 10841 51 10842
spec 10837 17 10843
subst 10825 10826 10818 10834 10844
= 10819 1511
= 329 1
spec 8259 51 8260
+ 112 51
= 1 10849
= 10849 1
s 10575
= 10852 193
refl 8294
law 10854
subst 10853 8293 17 10578 10855
addS 17 0
law 10857
subst 10851 8294 168 10856 10858
refl 4543
law 10860
subst 10850 4543 168 10859 10861
subst 10847 4543 8254 10848 10862
refl 10816
law 10864
subst 10846 168 8254 10863 10865
subst 10821 10822 10818 10845 10866
subst 10820 10816 10818 10867 10865
+ 9276 51
+ 9293 51
= 10870 1
+ 51 127
+ 17 10872
+ 112 304
+ 51 113
= 10874 10875
+ 127 8
+ 5 128
= 10877 10878
all 10879
spec 34 17 2509
spec 10880 51 10881
spec 10876 127 10882
+ 127 51
+ 17 10884
+ 252 51
+ 112 10886
= 10887 113
spec 10829 51 10830
refl 10885
law 10890
subst 10888 10884 10872 10889 10891
+ 112 1511
= 9294 10893
+ 8220 1
= 10895 10877
all 10896
spec 23 17 2509
spec 10897 127 10898
spec 10894 51 10899
subst 10871 10885 10873 10892 10900
subst 10871 10873 10818 10883 10901
s 9276
= 1 10870
+ 9276 0
s 10905
+ 9293 0
s 10907
= 10908 193
add0 9276
law 10910
refl 10906
law 10912
subst 10909 10905 9276 10911 10913
addS 9276 0
law 10915
subst 10871 10906 10903 10914 10916
refl 10869
law 10918
subst 10904 10869 10903 10917 10919
= 8352 193
refl 1801
law 10922
subst 10921 133 9276 10831 10923
subst 10817 10903 10869 10920 10924
subst 10817 10869 10818 10902 10925
subst 10817 10818 10816 10868 10926
+ 511 309
= 169 10928
imp 10929 89
all 10930
imp 10931 89
imp 10932 1535
all 10933
all 10934
+ 309 252
s 10936
* 10937 5
s 10938
= 10056 10939
imp 10940 89
all 10941
imp 10942 89
* 1 10939
+ 10944 10054
= 17 10945
imp 10946 89
all 10947
imp 10948 89
imp 10949 89
imp 10943 10950
imp 10951 89
imp 10952 89
imp 10935 10953
imp 10954 89
imp 10955 89
imp 232 10956
imp 10957 89
imp 10958 89
all 10959
imp 10960 89
imp 10961 89
all 10962
imp 10963 89
+ 1519 400
= 169 10965
imp 10966 89
all 10967
imp 10968 89
imp 10969 2175
all 10970
all 10971
s 1405
* 10973 5
s 10974
= 330 10975
imp 10976 89
all 10977
imp 10978 89
* 1 10975
+ 10980 112
= 17 10981
imp 10982 89
all 10983
imp 10984 89
imp 10985 89
imp 10979 10986
imp 10987 89
imp 10988 89
imp 10972 10989
imp 10990 89
imp 10991 89
imp 232 10992
imp 10993 89
imp 10994 89
all 10995
imp 10996 89
imp 10997 89
all 10998
imp 10999 89
s 10965
= 169 11001
imp 11002 89
all 11003
imp 11004 89
imp 11005 2175
all 11006
all 11007
s 10973
* 11009 5
s 11010
= 9787 11011
imp 11012 89
all 11013
imp 11014 89
* 1 11011
+ 11016 9785
= 17 11017
imp 11018 89
all 11019
imp 11020 89
imp 11021 89
imp 11015 11022
imp 11023 89
imp 11024 89
imp 11008 11025
imp 11026 89
imp 11027 89
imp 232 11028
imp 11029 89
imp 11030 89
all 11031
imp 11032 89
imp 11033 89
all 11034
imp 11035 89
imp 11000 11036
spec 9844 133 9845
spec 11037 882 11038
= 10192 10975
imp 11040 89
all 11041
imp 11042 89
+ 10980 10190
= 17 11044
imp 11045 89
all 11046
imp 11047 89
imp 11048 89
imp 11043 11049
imp 11050 89
imp 11051 89
imp 10972 11052
imp 11053 89
imp 11054 89
imp 232 11055
imp 11056 89
imp 11057 89
all 11058
imp 11059 89
imp 11060 89
all 11061
imp 11062 89
imp 2189 11063
spec 11064 1 2509
mp 2299 11065 2509
mp 10964 11039 11066
subst 10815 1801 10816 10927 11067
subst 10739 10740 148 10785 11068
intro 11069
mp 10587 2509 2509
intro 11071
intro 11072
mp 10589 2509 11073
intro 11074
dne 11075
mp 10587 11070 11076
intro 11077
mp 2299 2509 2509
intro 11079
intro 11080
mp 10589 2509 11081
intro 11082
dne 11083
mp 2299 11078 11084
intro 11085
mp 10590 11086 2509
mp 10703 2509 11087
intro 11088
gen 11089
mp 10592 10664 11090
intro 11091
dne 11092
intro 11093
gen 11094
intro 11095
gen 11096
mp 10442 10586 11097
intro 11098
gen 11099
gen 11100
gen 11101
mp 1451 10387 11102
intro 11103
imp 10596 416
all 11105
all 11106
= 563 10602
imp 11108 89
all 11109
imp 11110 89
+ 10607 127
= 17 11112
imp 11113 89
all 11114
imp 11115 89
imp 11116 89
imp 11111 11117
imp 11118 89
imp 11119 89
imp 11107 11120
imp 11121 89
imp 11122 89
imp 232 11123
imp 11124 89
imp 11125 89
all 11126
imp 11127 89
imp 11128 89
all 11129
imp 11130 89
imp 11107 10616
imp 11132 89
imp 11133 89
imp 232 11134
imp 11135 89
imp 11136 89
all 11137
imp 11138 89
imp 11139 89
all 11140
imp 11141 89
imp 11142 104
imp 11131 11143
all 11144
all 11145
imp 1388 11146
all 11147
= 563 219
imp 11149 89
all 11150
imp 11151 89
+ 224 127
= 17 11153
imp 11154 89
all 11155
imp 11156 89
imp 11157 89
imp 11152 11158
imp 11159 89
imp 11160 89
imp 328 11161
imp 11162 89
imp 11163 89
imp 232 11164
imp 11165 89
imp 11166 89
all 11167
imp 11168 89
imp 11169 89
all 11170
imp 11171 89
imp 354 104
imp 11172 11173
all 11174
all 11175
ind 1388
imp 10456 721
spec 723 17 2509
spec 11178 1 11179
mp 354 11180 2509
subst 3790 1 51 11181 3860
spec 11178 5 11179
mp 11172 11183 2509
subst 1750 51 1 11182 11184
intro 11185
intro 11186
gen 11187
gen 11188
mp 11176 11177 11189
imp 1458 1551
imp 11191 89
imp 11192 89
imp 232 11193
imp 11194 89
imp 11195 89
all 11196
imp 11197 89
imp 11198 89
all 11199
imp 11200 89
= 17 10761
imp 11202 89
imp 11201 11203
imp 11204 89
imp 11205 89
all 11206
imp 9622 527
all 11208
all 11209
= 330 9631
imp 11211 89
all 11212
imp 11213 89
+ 9636 112
= 17 11215
imp 11216 89
all 11217
imp 11218 89
imp 11219 89
imp 11214 11220
imp 11221 89
imp 11222 89
imp 11210 11223
imp 11224 89
imp 11225 89
imp 232 11226
imp 11227 89
imp 11228 89
all 11229
imp 11230 89
imp 11231 89
all 11232
imp 11233 89
imp 9890 3416
imp 11235 89
imp 11236 89
imp 232 11237
imp 11238 89
imp 11239 89
all 11240
imp 11241 89
imp 11242 89
all 11243
imp 11244 89
imp 11245 10588
imp 11246 89
imp 11247 89
all 11248
imp 11249 89
imp 11234 11250
imp 752 1535
all 11252
all 11253
imp 11254 772
imp 11255 89
imp 11256 89
imp 232 11257
imp 11258 89
imp 11259 89
all 11260
imp 11261 89
imp 11262 89
all 11263
imp 11264 89
imp 2226 10630
imp 11266 89
imp 11267 89
all 11268
imp 11269 89
imp 11265 11270
all 11271
spec 808 112 2509
spec 11272 17 11273
spec 11251 5 11274
mp 11131 11275 2509
= 17 8969
imp 11277 89
imp 11245 11278
imp 11279 89
imp 11280 89
all 11281
= 563 9631
imp 11283 89
all 11284
imp 11285 89
+ 9636 127
= 17 11287
imp 11288 89
all 11289
imp 11290 89
imp 11291 89
imp 11286 11292
imp 11293 89
imp 11294 89
imp 11210 11295
imp 11296 89
imp 11297 89
imp 232 11298
imp 11299 89
imp 11300 89
all 11301
imp 11302 89
imp 11303 89
all 11304
imp 11305 89
imp 9660 1535
all 11307
all 11308
= 330 9669
imp 11310 89
all 11311
imp 11312 89
+ 9674 112
= 17 11314
imp 11315 89
all 11316
imp 11317 89
imp 11318 89
imp 11313 11319
imp 11320 89
imp 11321 89
imp 11309 11322
imp 11323 89
imp 11324 89
imp 232 11325
imp 11326 89
imp 11327 89
all 11328
imp 11329 89
imp 11330 89
all 11331
imp 11332 89
imp 9920 3697
imp 11334 89
imp 11335 89
imp 232 11336
imp 11337 89
imp 11338 89
all 11339
imp 11340 89
imp 11341 89
all 11342
imp 11343 89
imp 11344 10630
imp 11345 89
imp 11346 89
all 11347
imp 11348 89
imp 11333 11349
spec 10660 112 10661
spec 11350 5 11351
mp 11306 11352 2509
* 17 395
= 11354 1
mp 11277 2509 2509
intro 11356
intro 11357
mp 11279 2509 11358
intro 11359
dne 11360
subst 1691 17 8969 11361 2649
= 11354 10628
imp 9890 7781
imp 11364 89
imp 11365 89
imp 232 11366
imp 11367 89
imp 11368 89
all 11369
imp 11370 89
imp 11371 89
all 11372
imp 11373 89
= 1567 1945
imp 11375 89
all 11376
imp 11377 89
+ 1950 252
= 17 11379
imp 11380 89
all 11381
imp 11382 89
imp 11383 89
imp 11378 11384
imp 11385 89
imp 11386 89
imp 9920 11387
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
imp 11344 1750
imp 11398 11399
imp 10296 104
imp 9962 11401
all 11402
spec 11403 5 2509
spec 11400 1 11404
= 112 253
imp 11406 89
imp 11374 11407
mp 11374 2509 2509
intro 11409
intro 11410
mp 11408 2509 11411
intro 11412
dne 11413
mp 11374 11405 11414
mp 11245 2509 2509
intro 11416
intro 11417
mp 11279 2509 11418
intro 11419
dne 11420
mp 11245 11415 11421
refl 253
law 11423
subst 11363 5 1 11422 11424
subst 11355 8969 17 11362 11425
mp 11406 2509 2509
intro 11427
intro 11428
mp 11408 2509 11429
intro 11430
dne 11431
subst 2600 253 17 11426 11432
mp 7296 2509 11433
intro 11434
gen 11435
mp 11282 11353 11436
intro 11437
dne 11438
mp 37 2509 11439
intro 11440
gen 11441
mp 11207 11276 11442
intro 11443
dne 11444
intro 11445
intro 11446
gen 11447
gen 11448
intro 11449
gen 11450
mp 11148 11190 11451
gen 11452
mp 1390 11104 11453
intro 11454
imp 783 89
all 11456
imp 11457 89
imp 1358 11458
all 11459
imp 720 89
all 11461
imp 11462 89
ind 1358
spec 11461 51 2509
mp 287 11465 9585
intro 11466
mp 11463 11464 11467
imp 11142 89
all 11469
imp 11470 89
spec 11469 8611 2509
* 112 395
s 11473
+ 11474 1
= 11475 10602
imp 11476 89
all 11477
imp 11478 89
+ 10607 11473
= 17 11480
imp 11481 89
all 11482
imp 11483 89
imp 11484 89
imp 11479 11485
imp 11486 89
imp 11487 89
imp 11107 11488
imp 11489 89
imp 11490 89
imp 232 11491
imp 11492 89
imp 11493 89
all 11494
imp 11495 89
imp 11496 89
all 11497
imp 11498 89
imp 797 11499
* 112 309
s 11501
+ 11502 1
= 11503 758
imp 11504 89
all 11505
imp 11506 89
+ 763 11501
= 17 11508
imp 11509 89
all 11510
imp 11511 89
imp 11512 89
imp 11507 11513
imp 11514 89
imp 11515 89
imp 10390 11516
imp 11517 89
imp 11518 89
imp 232 11519
imp 11520 89
imp 11521 89
all 11522
imp 11523 89
imp 11524 89
all 11525
imp 11526 89
imp 1404 11527
all 11528
spec 1248 17 2509
spec 11529 5 11530
spec 11500 1 11531
mp 831 11532 2509
mp 1245 11472 11533
intro 11534
mp 11471 2509 11535
intro 11536
gen 11537
mp 1357 2509 11538
intro 11539
dne 11540
intro 11541
gen 11542
mp 11460 11468 11543
gen 11544
mp 1360 11455 11545
intro 11546
= 1823 17
imp 11548 89
all 11549
imp 11550 89
= 113 148
imp 11552 89
all 11553
imp 11554 89
= 128 146
imp 11556 89
all 11557
imp 11558 89
imp 7930 1117
imp 11559 11560
spec 9375 70 9376
spec 11561 5 11562
= 128 1743
imp 11564 89
all 11565
imp 11566 89
imp 308 11567
spec 903 17 2509
spec 11568 1 11569
mp 308 11570 9011
mp 11555 11563 11571
= 148 1
imp 11573 7930
spec 110 70 2509
spec 11574 5 11575
mp 1348 11576 2509
mp 11551 11572 11577
intro 11578
mul0 17
law 11580
= 148 882
refl 70
law 11583
subst 11582 1 0 2509 11584
subst 11573 7168 0 11581 11585
= 1 148
subst 11587 70 5 2509 11584
subst 1750 70 0 11586 11588
mp 393 2509 11589
intro 11590
mp 192 11579 11591
mp 117 2509 11592
intro 11593
gen 11594
mp 1350 2509 11595
intro 11596
dne 11597
intro 11598
intro 11599
gen 11600
gen 11601
mp 1355 11547 11602
intro 11603
imp 912 451
spec 206 5 2509
spec 11605 1 11606
mp 200 11607 2509
imp 1651 953
imp 132 191
imp 11610 89
imp 11609 11611
imp 11612 89
imp 11613 89
all 11614
imp 11615 89
spec 11614 1 2509
intro 2509
mp 1338 2509 11618
mp 117 2509 2509
intro 11620
dne 11621
intro 11622
mp 1339 11619 11623
intro 11624
mp 1342 11617 11625
intro 11626
mp 11616 2509 11627
intro 11628
gen 11629
mp 203 11608 11630
intro 11631
dne 11632
mp 1345 2509 11633
intro 11634
= 2699 5
imp 204 11636
imp 108 297
imp 11638 89
imp 11637 11639
imp 11640 89
spec 1343 0 2509
= 2701 1
spec 213 5 7695
mp 204 11644 2509
mp 108 11645 2509
subst 11643 1 5 11646 2705
intro 11647
mp 11637 2509 11648
mp 11638 11649 7237
intro 11650
mp 11641 11642 11651
intro 11652
mp 1345 2509 11653
intro 11654
mp 200 11635 11655
intro 11656
dne 11657
gen 11658
gen 11659
mp 1347 11604 11660
intro 11661
imp 296 89
spec 198 1 2509
mp 192 11664 2509
imp 2501 89
all 11666
imp 11667 89
= 330 691
imp 11669 89
all 11670
imp 11671 89
imp 11672 89
imp 451 11673
imp 11674 89
imp 11675 89
imp 2327 11676
imp 11677 89
imp 11678 89
all 11679
imp 11680 89
imp 387 11681
imp 1510 11682
imp 11683 89
imp 394 11684
imp 11685 89
imp 11686 89
imp 2313 11687
imp 11688 89
imp 11689 89
all 11690
imp 11691 89
= 1265 691
imp 11693 89
all 11694
imp 11695 89
imp 11696 89
imp 1263 11697
imp 11698 89
imp 11699 89
imp 2327 11700
imp 11701 89
imp 11702 89
all 11703
imp 11704 89
imp 1259 11705
imp 1510 11706
imp 11707 89
imp 1255 11708
imp 11709 89
imp 11710 89
imp 2313 11711
imp 11712 89
imp 11713 89
all 11714
imp 11715 89
spec 1291 17 2509
imp 391 89
imp 6840 1765
spec 486 17 2509
spec 11719 51 11720
mp 11718 11721 2509
mp 383 11717 11722
spec 11716 1 11723
subst 11692 193 5 9113 11724
mp 11668 2509 11725
intro 11726
gen 11727
mp 196 11665 11728
intro 11729
dne 11730
mp 1335 2509 11731
intro 11732
spec 1333 0 2509
imp 391 297
imp 10456 863
imp 11736 89
imp 11737 89
all 11738
imp 11739 89
imp 308 11740
imp 383 11741
imp 11742 89
imp 299 11743
imp 11744 89
imp 11745 89
imp 11735 11746
imp 11747 89
spec 1328 5 2509
subst 11748 0 1 6908 11749
mp 376 11734 11750
intro 11751
mp 1335 2509 11752
intro 11753
mp 192 11733 11754
intro 11755
dne 11756
mp 1335 2509 11757
intro 11758
imp 391 11748
spec 1331 5 2509
spec 11760 1 11761
mp 296 11762 2509
mp 376 11734 11763
intro 11764
mp 1335 2509 11765
intro 11766
mp 11663 11759 11767
intro 11768
dne 11769
gen 11770
gen 11771
mp 1337 11662 11772
intro 11773
mp 298 2509 7237
mp 299 2509 7237
spec 181 51 2509
imp 121 1253
imp 383 11778
spec 4106 5 4107
spec 11779 51 11780
mp 303 11781 2509
mp 296 11782 2509
mp 2369 11777 11783
intro 11784
dne 11785
intro 11786
intro 11787
mp 370 11776 11788
intro 11789
mp 373 11775 11790
intro 11791
intro 11792
gen 11793
gen 11794
mp 1332 11774 11795
intro 11796
mp 1297 2509 7237
mp 1298 2509 7237
spec 181 0 2509
= 2 0
imp 11801 89
all 11802
imp 11803 89
imp 97 308
imp 1302 11805
spec 4481 0 4482
spec 11806 0 11807
mp 1302 11808 2509
spec 92 0 2509
mp 11804 11809 11810
mp 1302 11800 11811
intro 11812
dne 11813
intro 11814
intro 11815
mp 1322 11799 11816
intro 11817
mp 1325 11798 11818
intro 11819
gen 11820
mp 1329 11797 11821
intro 11822
= 2654 0
imp 11824 191
= 304 256
imp 11826 89
all 11827
imp 11828 89
= 8 1264
imp 11830 89
all 11831
imp 11832 89
s 1264
+ 11834 1
= 11835 452
imp 11836 89
all 11837
imp 11838 89
imp 11839 89
imp 11833 11840
imp 11841 89
imp 11842 89
imp 447 11843
imp 11844 89
imp 11845 89
all 11846
imp 11847 89
imp 11829 11848
imp 383 11849
imp 11850 89
imp 11825 11851
imp 11852 89
imp 11853 89
imp 392 11854
imp 11855 89
imp 11856 89
all 11857
imp 11858 89
imp 1289 11859
all 11860
= 51 0
imp 11862 191
= 304 51
imp 11864 89
all 11865
imp 11866 89
= 217 355
imp 11868 89
all 11869
imp 11870 89
imp 11871 89
imp 1296 11872
imp 11873 89
imp 11874 89
imp 831 11875
imp 11876 89
imp 11877 89
all 11878
imp 11879 89
imp 11867 11880
imp 303 11881
imp 11882 89
imp 11863 11883
imp 11884 89
imp 11885 89
imp 1861 11886
imp 11887 89
imp 11888 89
all 11889
imp 11890 89
ind 1289
imp 11862 297
= 217 1307
imp 11894 89
all 11895
imp 11896 89
imp 11897 89
imp 1296 11898
imp 11899 89
imp 11900 89
imp 720 11901
imp 11902 89
imp 11903 89
all 11904
imp 11905 89
imp 11867 11906
imp 1253 11907
imp 11908 89
imp 11893 11909
imp 11910 89
imp 11911 89
imp 1297 11912
imp 11913 89
spec 11889 0 2509
spec 378 1 2509
spec 377 51 11916
mp 1253 11917 2509
mp 11914 11915 11918
intro 11919
mp 11891 11892 11920
= 256 0
imp 11922 191
= 304 1264
imp 11924 89
all 11925
imp 11926 89
= 8 756
imp 11928 89
all 11929
imp 11930 89
s 756
+ 11932 1
= 11933 253
imp 11934 89
all 11935
imp 11936 89
imp 11937 89
imp 11931 11938
imp 11939 89
imp 11940 89
imp 1404 11941
imp 11942 89
imp 11943 89
all 11944
imp 11945 89
imp 11927 11946
imp 495 11947
imp 11948 89
imp 11923 11949
imp 11950 89
imp 11951 89
imp 2488 11952
imp 11953 89
imp 11954 89
all 11955
imp 11956 89
= 168 0
imp 11958 191
= 8 420
imp 11960 89
all 11961
imp 11962 89
+ 756 1
= 11964 253
imp 11965 89
all 11966
imp 11967 89
imp 11968 89
imp 11963 11969
imp 11970 89
imp 11971 89
imp 1404 11972
imp 11973 89
imp 11974 89
all 11975
imp 11976 89
imp 8745 11977
imp 495 11978
imp 11979 89
imp 11959 11980
imp 11981 89
imp 11982 89
imp 2488 11983
imp 11984 89
imp 11985 11977
imp 8745 11986
imp 495 11987
imp 11689 11681
imp 387 11989
imp 1510 11990
all 11991
spec 478 17 2509
spec 11992 6 11993
spec 11988 1 11994
mp 383 11995 2509
spec 483 5 2509
mp 1259 11996 11997
mp 1286 11998 2509
= 1264 0
imp 12000 191
= 304 756
imp 12002 89
all 12003
imp 12004 89
= 8 10600
imp 12006 89
all 12007
imp 12008 89
s 10600
+ 12010 1
= 12011 691
imp 12012 89
all 12013
imp 12014 89
imp 12015 89
imp 12009 12016
imp 12017 89
imp 12018 89
imp 2327 12019
imp 12020 89
imp 12021 89
all 12022
imp 12023 89
imp 12005 12024
imp 1510 12025
imp 12026 89
imp 12001 12027
imp 12028 89
imp 12029 89
imp 2313 12030
imp 12031 89
imp 12032 89
all 12033
imp 12034 89
imp 503 1254
imp 11922 1254
imp 10596 527
all 12038
all 12039
imp 12040 10616
imp 12041 89
imp 12042 89
imp 232 12043
imp 12044 89
imp 12045 89
all 12046
imp 12047 89
imp 12048 89
all 12049
imp 12050 89
imp 12051 11941
imp 12052 89
imp 12053 89
all 12054
imp 12055 89
imp 11927 12056
imp 495 12057
imp 12058 89
imp 12037 12059
imp 12060 89
imp 12061 89
imp 12036 12062
imp 12063 89
spec 12033 6 2509
imp 1515 11958
imp 191 11958
imp 9625 11223
imp 12068 89
imp 12069 89
imp 232 12070
imp 12071 89
imp 12072 89
all 12073
imp 12074 89
imp 12075 89
all 12076
imp 12077 89
imp 12078 3843
imp 12079 89
imp 12080 89
all 12081
imp 12082 89
imp 308 12083
imp 1510 12084
imp 12085 89
imp 12067 12086
imp 12087 89
imp 12088 89
imp 12066 12089
imp 12090 89
+ 452 1
= 12092 1264
imp 12093 89
all 12094
imp 12095 89
* 17 252
+ 12097 1
= 12098 5
imp 12099 89
all 12100
imp 12101 89
= 8 12097
imp 12103 89
all 12104
imp 12105 89
= 452 1
imp 12106 12107
imp 12102 12108
spec 214 798 2509
spec 12109 256 12110
= 11933 5
imp 12112 89
all 12113
imp 12114 89
imp 12115 89
imp 12116 11931
spec 490 256 2509
spec 12117 798 12118
mp 11840 12119 2509
mp 12096 12111 12120
mp 1269 12121 2509
imp 752 416
all 12123
all 12124
= 11475 758
imp 12126 89
all 12127
imp 12128 89
+ 763 11473
= 17 12130
imp 12131 89
all 12132
imp 12133 89
imp 12134 89
imp 12129 12135
imp 12136 89
imp 12137 89
imp 12125 12138
imp 12139 89
imp 12140 89
imp 232 12141
imp 12142 89
imp 12143 89
all 12144
imp 12145 89
imp 12146 89
all 12147
imp 12148 89
imp 12051 12091
imp 1510 12150
= 169 310
imp 12152 89
all 12153
imp 12154 89
imp 12155 89
imp 204 12156
imp 12157 89
imp 12158 89
imp 2226 12159
imp 12160 89
imp 12161 89
all 12162
imp 12163 89
imp 308 12164
imp 2158 12165
imp 12166 89
imp 855 12167
imp 12168 89
imp 12169 89
imp 2211 12170
imp 12171 89
imp 2327 12172
imp 2158 12173
all 12174
spec 880 112 2509
spec 12175 6 12176
spec 12151 798 12177
mp 495 12178 2509
= 11503 10602
imp 12180 89
all 12181
imp 12182 89
+ 10607 11501
= 17 12184
imp 12185 89
all 12186
imp 12187 89
imp 12188 89
imp 12183 12189
imp 12190 89
imp 12191 89
imp 12040 12192
imp 12193 89
imp 12194 89
imp 232 12195
imp 12196 89
imp 12197 89
all 12198
imp 12199 89
imp 12200 89
all 12201
imp 12202 89
imp 558 12203
= 9628 758
imp 12205 89
all 12206
imp 12207 89
+ 763 9626
= 17 12209
imp 12210 89
all 12211
imp 12212 89
imp 12213 89
imp 12208 12214
imp 12215 89
imp 12216 89
imp 11254 12217
imp 12218 89
imp 12219 89
imp 232 12220
imp 12221 89
imp 12222 89
all 12223
imp 12224 89
imp 12225 89
all 12226
imp 12227 89
imp 2327 12228
all 12229
spec 1248 112 2509
spec 12230 5 12231
spec 12204 1 12232
mp 447 12233 2509
mp 12149 12179 12234
subst 12091 798 256 12122 12235
mp 12064 12065 12236
intro 12237
mp 12035 2509 12238
intro 12239
imp 11922 393
imp 558 11941
imp 12242 89
imp 12243 89
all 12244
imp 12245 89
imp 11927 12246
imp 495 12247
imp 12248 89
imp 12241 12249
imp 12250 89
imp 12251 89
imp 504 12252
imp 12253 89
spec 12033 5 2509
imp 12000 505
imp 1562 12019
imp 12257 89
imp 12258 89
all 12259
imp 12260 89
imp 12005 12261
imp 1510 12262
imp 12263 89
imp 12256 12264
imp 12265 89
imp 12266 89
imp 1516 12267
imp 12268 89
imp 11937 12269
imp 11931 12270
imp 558 12271
imp 12005 12272
imp 1510 12273
= 304 10600
imp 12275 89
all 12276
imp 12277 89
= 756 0
imp 12279 393
= 8 9629
imp 12281 89
all 12282
imp 12283 89
s 9629
+ 12285 1
= 12286 310
imp 12287 89
all 12288
imp 12289 89
imp 12290 89
imp 12284 12291
imp 12292 89
imp 12293 89
imp 2226 12294
imp 12295 89
imp 12296 89
all 12297
imp 12298 89
imp 12278 12299
imp 2158 12300
imp 12301 89
imp 12280 12302
imp 12303 89
imp 12304 89
imp 2211 12305
imp 12306 89
imp 12015 12307
imp 12009 12308
imp 2327 12309
imp 12278 12310
imp 2158 12311
all 12312
imp 2882 393
= 563 401
imp 12315 89
all 12316
imp 12317 89
imp 12318 89
imp 562 12319
imp 12320 89
imp 12321 89
imp 9976 12322
imp 12323 89
imp 12324 89
all 12325
imp 12326 89
imp 499 12327
imp 3392 12328
imp 12329 89
imp 506 12330
imp 12331 89
imp 12332 89
imp 12314 12333
imp 12334 89
imp 3310 12335
imp 451 12336
imp 3306 12337
imp 499 12338
imp 3392 12339
all 12340
all 12341
spec 592 112 2509
spec 12342 256 12343
spec 12313 5 12344
spec 12274 1 12345
mp 495 12346 2509
spec 483 168 2509
mp 11927 12347 12348
mp 447 12349 2509
= 330 1264
imp 12351 89
all 12352
imp 12353 89
= 25 420
imp 12355 89
all 12356
imp 12357 89
imp 1596 108
imp 12358 12359
spec 125 1 2509
spec 124 168 12361
spec 12360 256 12362
mp 1263 12363 2509
spec 102 168 2509
mp 12354 12364 12365
mp 11833 12350 12366
mp 11839 12367 2509
mp 12254 12255 12368
intro 12369
mp 12035 2509 12370
intro 12371
mp 11840 12240 12372
intro 12373
dne 12374
intro 12375
mp 1269 2509 2509
intro 12377
intro 12378
mp 1271 2509 12379
intro 12380
dne 12381
mp 1269 12376 12382
intro 12383
mp 1263 2509 2509
intro 12385
intro 12386
mp 1271 2509 12387
intro 12388
dne 12389
mp 1263 12384 12390
intro 12391
mp 1272 2509 2509
intro 12393
intro 12394
mp 1274 2509 12395
intro 12396
dne 12397
mp 1272 12392 12398
intro 12399
mp 447 2509 2509
intro 12401
intro 12402
mp 1274 2509 12403
intro 12404
dne 12405
mp 447 12400 12406
intro 12407
mp 1275 12408 2509
mp 12035 2509 12409
intro 12410
gen 12411
mp 1277 11999 12412
intro 12413
dne 12414
mp 11957 2509 12415
intro 12416
gen 12417
mp 1288 2509 12418
intro 12419
dne 12420
intro 12421
gen 12422
mp 11861 11921 12423
intro 12424
gen 12425
mp 1292 11823 12426
intro 12427
* 127 395
s 12429
+ 12430 1
= 12431 10602
imp 12432 89
all 12433
imp 12434 89
+ 10607 12429
= 17 12436
imp 12437 89
all 12438
imp 12439 89
imp 12440 89
imp 12435 12441
imp 12442 89
imp 12443 89
imp 11107 12444
imp 12445 89
imp 12446 89
imp 232 12447
imp 12448 89
imp 12449 89
all 12450
imp 12451 89
imp 12452 89
all 12453
imp 12454 89
* 252 309
s 12456
+ 12457 1
= 12458 9631
imp 12459 89
all 12460
imp 12461 89
+ 9636 12456
= 17 12463
imp 12464 89
all 12465
imp 12466 89
imp 12467 89
imp 12462 12468
imp 12469 89
imp 12470 89
imp 11210 12471
imp 12472 89
imp 12473 89
imp 232 12474
imp 12475 89
imp 12476 89
all 12477
imp 12478 89
imp 12479 89
all 12480
imp 12481 89
= 7 958
imp 12483 89
all 12484
imp 12485 89
* 1 958
+ 12487 5
= 395 12488
imp 12489 89
all 12490
imp 12491 89
imp 12492 89
imp 12486 12493
imp 12494 89
imp 12495 251
imp 9622 12496
all 12497
all 12498
imp 12499 89
imp 12470 12500
imp 12501 89
imp 12502 89
all 12503
imp 12504 89
imp 12505 89
all 12506
imp 1084 251
imp 9660 12508
all 12509
all 12510
imp 12511 89
imp 11321 12512
imp 12513 89
imp 12514 89
all 12515
imp 12516 89
imp 12517 89
all 12518
imp 12519 89
* 17 127
= 511 1154
imp 12522 89
all 12523
imp 12524 89
imp 12525 89
imp 1152 12526
imp 12527 89
imp 12528 251
imp 399 12529
all 12530
all 12531
imp 12532 89
imp 435 12533
imp 12534 89
imp 12535 89
all 12536
imp 12537 89
imp 12538 89
all 12539
imp 12540 89
all 12541
all 12542
spec 1177 5 2509
spec 12543 1 12544
spec 1175 329 12545
spec 12520 12521 12546
* 395 400
s 12548
+ 12549 1
= 12550 9669
imp 12551 89
all 12552
imp 12553 89
+ 9674 12548
= 17 12555
imp 12556 89
all 12557
imp 12558 89
imp 12559 89
imp 12554 12560
imp 12561 89
imp 12562 89
imp 11309 12563
imp 12564 89
imp 12565 89
imp 232 12566
imp 12567 89
imp 12568 89
all 12569
imp 12570 89
imp 12571 89
all 12572
imp 12573 89
imp 9702 2175
all 12575
all 12576
* 309 511
s 12578
+ 12579 1
= 12580 9708
imp 12581 89
all 12582
imp 12583 89
+ 9713 12578
= 17 12585
imp 12586 89
all 12587
imp 12588 89
imp 12589 89
imp 12584 12590
imp 12591 89
imp 12592 89
imp 12577 12593
imp 12594 89
imp 12595 89
imp 232 12596
imp 12597 89
imp 12598 89
all 12599
imp 12600 89
imp 12601 89
all 12602
imp 12603 89
= 112 225
imp 12605 89
all 12606
imp 12607 89
imp 12608 89
imp 223 12609
imp 12610 89
= 252 244
imp 12612 89
all 12613
imp 12614 89
imp 12615 89
imp 242 12616
imp 12617 89
= 252 1527
imp 12619 89
all 12620
imp 12621 89
imp 12622 89
imp 1526 12623
imp 12624 89
imp 12618 12625
imp 9660 12626
all 12627
all 12628
= 112 12555
imp 12630 89
all 12631
imp 12632 89
imp 12633 89
imp 12554 12634
imp 12635 89
imp 12636 89
imp 12629 12637
imp 12638 89
imp 12639 89
imp 12611 12640
imp 12641 89
imp 12642 89
all 12643
imp 12644 89
spec 12602 5 2509
spec 12643 1 2509
s 4281
= 217 12648
imp 12649 89
all 12650
imp 12651 89
* 1 12648
+ 12653 51
= 127 12654
imp 12655 89
all 12656
imp 12657 89
imp 12658 89
imp 12652 12659
imp 12660 89
= 304 748
imp 12662 89
all 12663
imp 12664 89
= 304 1941
imp 12666 89
all 12667
imp 12668 89
* 51 127
s 12670
= 7 12671
imp 12672 89
all 12673
imp 12674 89
* 1 12671
+ 12676 5
= 252 12677
imp 12678 89
all 12679
imp 12680 89
imp 12681 89
imp 12675 12682
imp 12683 89
s 4279
= 7 12685
imp 12686 89
all 12687
imp 12688 89
* 1 12685
+ 12690 5
= 112 12691
imp 12692 89
all 12693
imp 12694 89
imp 12695 89
imp 12689 12696
imp 12697 89
imp 12684 12698
imp 12669 12699
spec 12498 0 2509
spec 12700 51 12701
spec 483 252 2509
mp 12665 12702 12703
mp 12661 12704 2509
mp 232 2509 12705
= 5 309
imp 12707 89
* 256 252
s 12709
= 514 12710
imp 12711 89
all 12712
imp 12713 89
* 1 12710
+ 12715 512
= 395 12716
imp 12717 89
all 12718
imp 12719 89
imp 12720 89
imp 12714 12721
imp 12722 89
+ 256 1
= 12724 1943
imp 12725 89
all 12726
imp 12727 89
= 1265 4755
imp 12729 89
all 12730
imp 12731 89
* 1264 395
s 12733
= 7 12734
imp 12735 89
all 12736
imp 12737 89
* 1 12734
+ 12739 5
= 309 12740
imp 12741 89
all 12742
imp 12743 89
imp 12744 89
imp 12738 12745
imp 12746 89
* 1264 127
s 12748
= 7 12749
imp 12750 89
all 12751
imp 12752 89
* 1 12749
+ 12754 5
= 252 12755
imp 12756 89
all 12757
imp 12758 89
imp 12759 89
imp 12753 12760
imp 12761 89
imp 12747 12762
imp 12732 12763
* 1 400
imp 1161 12495
imp 9702 12766
all 12767
spec 12768 6 2509
spec 12764 12765 12769
= 1265 6
imp 12771 89
all 12772
imp 12773 89
imp 3641 12774
spec 175 6 2509
spec 12775 309 12776
mp 1455 12777 2509
mp 12728 12770 12778
* 329 395
s 12780
= 7 12781
imp 12782 89
all 12783
imp 12784 89
* 1 12781
+ 12786 5
= 309 12787
imp 12788 89
all 12789
imp 12790 89
imp 12791 89
imp 12785 12792
imp 12793 89
= 1522 12734
imp 12795 89
all 12796
imp 12797 89
+ 12739 1520
= 309 12799
imp 12800 89
all 12801
imp 12802 89
imp 12803 89
imp 12798 12804
imp 12805 89
imp 12794 12806
imp 7364 12807
* 256 309
s 12809
= 2162 12810
imp 12811 89
all 12812
imp 12813 89
* 1 12810
+ 12815 2160
= 400 12816
imp 12817 89
all 12818
imp 12819 89
imp 12820 89
imp 12814 12821
imp 12822 89
imp 1161 12823
imp 1920 12824
all 12825
spec 12826 5 2509
spec 12808 1 12827
mp 1455 12828 2509
all 12768
imp 9742 1194
all 12831
all 12832
= 330 4755
imp 12834 89
all 12835
imp 12836 89
imp 683 12794
imp 12837 12838
imp 12833 12839
= 169 5331
imp 12841 89
all 12842
imp 12843 89
* 168 511
s 12845
= 7 12846
imp 12847 89
all 12848
imp 12849 89
* 1 12846
+ 12851 5
= 1519 12852
imp 12853 89
all 12854
imp 12855 89
imp 12856 89
imp 12850 12857
imp 12858 89
imp 12859 1161
imp 12844 12860
all 12861
all 12862
imp 12495 1161
imp 9702 12864
imp 12863 12865
all 12866
* 168 1519
s 12868
= 7 12869
imp 12870 89
all 12871
imp 12872 89
* 1 12869
+ 12874 5
= 2159 12875
imp 12876 89
all 12877
imp 12878 89
imp 12879 89
imp 12873 12880
imp 12881 89
imp 12882 1193
imp 1069 12883
all 12884
all 12885
imp 1084 1193
imp 1201 12887
imp 12886 12888
all 12889
all 12890
* 168 2159
s 12892
= 7 12893
imp 12894 89
all 12895
imp 12896 89
* 1 12893
+ 12898 5
= 1921 12899
imp 12900 89
all 12901
imp 12902 89
imp 12903 89
imp 12897 12904
imp 12905 89
= 1519 1077
imp 12907 89
all 12908
imp 12909 89
imp 12910 89
imp 1075 12911
imp 12912 89
imp 12906 12913
imp 1069 12914
all 12915
all 12916
= 400 1125
imp 12918 89
all 12919
imp 12920 89
imp 12921 89
imp 1123 12922
imp 12923 89
imp 12924 12859
imp 1201 12925
imp 12917 12926
all 12927
all 12928
all 12929
* 168 1921
s 12931
= 7 12932
imp 12933 89
all 12934
imp 12935 89
* 1 12932
+ 12937 5
= 2000 12938
imp 12939 89
all 12940
imp 12941 89
imp 12942 89
imp 12936 12943
imp 12944 89
imp 12945 1084
imp 1069 12946
all 12947
all 12948
imp 1208 12882
imp 1201 12950
imp 12949 12951
all 12952
all 12953
all 12954
all 12955
= 3508 1186
imp 12957 89
all 12958
imp 12959 89
imp 12960 89
imp 1184 12961
imp 12962 89
imp 12963 1084
imp 1069 12964
all 12965
all 12966
= 1921 1077
imp 12968 89
all 12969
imp 12970 89
imp 12971 89
imp 1075 12972
imp 12973 89
imp 1208 12974
imp 1201 12975
imp 12967 12976
all 12977
all 12978
all 12979
all 12980
all 12981
spec 1217 252 2509
spec 12982 127 12983
spec 12956 112 12984
spec 12930 17 12985
spec 12891 1941 12986
spec 12867 5 12987
spec 12840 1 12988
mp 12830 12989 2509
mp 9622 12990 2509
mp 251 12991 2509
mp 12495 12829 12992
mp 12723 12779 12993
intro 12994
= 25 400
imp 12996 89
all 12997
imp 12998 89
imp 1751 3641
imp 121 13000
spec 210 5 2509
spec 13001 309 13002
= 330 6
imp 13004 89
all 13005
imp 13006 89
imp 13007 121
spec 896 5 2509
spec 13008 309 13009
mp 9622 13010 2509
mp 12999 13003 13011
mp 12708 13012 2509
mp 1455 12995 13013
mp 526 2509 13014
intro 13015
* 17 1519
s 13017
+ 13018 1
* 2654 127
s 13020
= 13019 13021
imp 13022 89
all 13023
imp 13024 89
* 1 13021
+ 13026 13017
= 252 13027
imp 13028 89
all 13029
imp 13030 89
imp 13031 89
imp 13025 13032
imp 13033 89
subst 1710 5 309 2509 3000
* 9746 127
s 13036
= 1522 13037
imp 13038 89
all 13039
imp 13040 89
* 1 13037
+ 13042 1520
= 252 13043
imp 13044 89
all 13045
imp 13046 89
imp 13047 89
imp 13041 13048
imp 13049 89
* 1943 112
s 13051
= 7 13052
imp 13053 89
all 13054
imp 13055 89
* 1 13052
+ 13057 5
= 127 13058
imp 13059 89
all 13060
imp 13061 89
imp 13062 89
imp 13056 13063
imp 13064 89
= 1942 13052
imp 13066 89
all 13067
imp 13068 89
+ 13057 309
= 127 13070
imp 13071 89
all 13072
imp 13073 89
imp 13074 89
imp 13069 13075
imp 13076 89
* 4755 127
s 13078
= 2077 13079
imp 13080 89
all 13081
imp 13082 89
* 1 13079
+ 13084 400
= 252 13085
imp 13086 89
all 13087
imp 13088 89
imp 13089 89
imp 13083 13090
imp 13091 89
= 7 13079
imp 13093 89
all 13094
imp 13095 89
+ 13084 5
= 252 13097
imp 13098 89
all 13099
imp 13100 89
imp 13101 89
imp 13096 13102
imp 13103 89
imp 13104 8913
imp 13092 13105
* 4888 252
s 13107
= 169 13108
imp 13109 89
all 13110
imp 13111 89
* 1 13108
+ 13113 17
= 395 13114
imp 13115 89
all 13116
imp 13117 89
imp 13118 89
imp 13112 13119
imp 13120 89
= 7 13108
imp 13122 89
all 13123
imp 13124 89
+ 13113 5
= 395 13126
imp 13127 89
all 13128
imp 13129 89
imp 13130 89
imp 13125 13131
imp 13132 89
imp 13133 104
imp 13121 13134
all 13135
= 169 12781
imp 13137 89
all 13138
imp 13139 89
+ 12786 17
= 309 13141
imp 13142 89
all 13143
imp 13144 89
imp 13145 89
imp 13140 13146
imp 13147 89
imp 12794 104
imp 13148 13149
all 13150
all 13151
= 400 664
imp 13153 89
all 13154
imp 13155 89
imp 13156 89
imp 662 13157
imp 13158 89
= 400 676
imp 13160 89
all 13161
imp 13162 89
imp 13163 89
imp 675 13164
imp 13165 89
imp 13166 104
imp 13159 13167
all 13168
all 13169
all 13170
spec 689 112 2509
spec 13171 17 13172
spec 13152 309 13173
spec 13136 395 13174
spec 13106 1 13175
* 1943 252
s 13177
= 1942 13178
imp 13179 89
all 13180
imp 13181 89
* 1 13178
+ 13183 309
= 395 13184
imp 13185 89
all 13186
imp 13187 89
imp 13188 89
imp 13182 13189
imp 13190 89
= 2077 1943
imp 13192 89
all 13193
imp 13194 89
= 4756 4755
imp 13196 89
all 13197
imp 13198 89
* 4755 395
s 13200
= 7 13201
imp 13202 89
all 13203
imp 13204 89
* 1 13201
+ 13206 5
= 309 13207
imp 13208 89
all 13209
imp 13210 89
imp 13211 89
imp 13205 13212
imp 13213 89
imp 13214 13104
imp 13199 13215
spec 12768 309 2509
spec 13216 395 13217
spec 92 1941 2509
mp 13195 13218 13219
mp 13191 13220 2509
mp 13077 13176 13221
= 169 1002
imp 13223 89
all 13224
imp 13225 89
* 1 1002
+ 13227 17
= 252 13228
imp 13229 89
all 13230
imp 13231 89
imp 13232 89
imp 13226 13233
imp 13234 89
subst 13235 5 309 2509 2509
mp 13065 13222 13236
subst 13050 395 1 13237 2509
subst 13034 309 5 13035 13238
mp 526 2509 13239
intro 13240
mp 12708 13016 13241
intro 13242
dne 13243
intro 13244
intro 13245
gen 13246
gen 13247
mp 11210 2509 13248
mp 12470 13249 2509
intro 13250
mp 12473 12706 13251
intro 13252
mp 12476 12647 13253
intro 13254
mp 12645 12646 13255
intro 13256
intro 13257
mp 12499 2509 2509
intro 13259
intro 13260
mp 12501 2509 13261
intro 13262
dne 13263
mp 12499 13258 13264
intro 13265
mp 12470 2509 2509
intro 13267
intro 13268
mp 12501 2509 13269
intro 13270
dne 13271
mp 12470 13266 13272
intro 13273
mp 12502 13274 2509
mp 12604 2509 13275
intro 13276
gen 13277
mp 12504 2509 13278
intro 13279
dne 13280
mp 12574 2509 13281
intro 13282
gen 13283
mp 12507 12547 13284
intro 13285
dne 13286
intro 13287
mp 435 2509 2509
intro 13289
intro 13290
mp 821 2509 13291
intro 13292
dne 13293
mp 435 13288 13294
intro 13295
mp 820 2509 2509
intro 13297
intro 13298
mp 821 2509 13299
intro 13300
dne 13301
mp 820 13296 13302
intro 13303
mp 822 2509 2509
intro 13305
intro 13306
mp 824 2509 13307
intro 13308
dne 13309
mp 822 13304 13310
intro 13311
mp 232 2509 2509
intro 13313
intro 13314
mp 824 2509 13315
intro 13316
dne 13317
mp 232 13312 13318
intro 13319
mp 825 13320 2509
mp 12482 2509 13321
intro 13322
gen 13323
mp 827 2509 13324
intro 13325
dne 13326
mp 12455 2509 13327
intro 13328
gen 13329
mp 830 2509 13330
intro 13331
dne 13332
intro 13333
gen 13334
gen 13335
gen 13336
mp 1249 12428 13337
intro 13338
* 329 309
s 13340
= 7 13341
imp 13342 89
all 13343
imp 13344 89
* 1 13341
+ 13346 5
= 400 13347
imp 13348 89
all 13349
imp 13350 89
imp 13351 89
imp 13345 13352
imp 13353 89
imp 13354 89
all 13355
imp 1193 89
all 13357
imp 13358 89
= 1519 244
imp 13360 89
all 13361
imp 13362 89
imp 13363 89
imp 242 13364
imp 13365 89
imp 13366 89
all 13367
imp 13368 89
all 13369
spec 746 395 2509
spec 13370 252 13371
spec 13359 5 13372
= 169 13341
imp 13374 89
all 13375
imp 13376 89
+ 13346 17
= 400 13378
imp 13379 89
all 13380
imp 13381 89
imp 13382 89
imp 13377 13383
imp 13384 89
* 420 400
s 13386
= 7 13387
imp 13388 89
all 13389
imp 13390 89
* 1 13387
+ 13392 5
= 511 13393
imp 13394 89
all 13395
imp 13396 89
imp 13397 89
imp 13391 13398
imp 13399 89
= 169 961
imp 13401 89
all 13402
imp 13403 89
* 1 961
+ 13405 17
= 395 13406
imp 13407 89
all 13408
imp 13409 89
imp 13410 89
imp 13404 13411
imp 13412 89
= 7 961
imp 13414 89
all 13415
imp 13416 89
+ 13405 5
= 395 13418
imp 13419 89
all 13420
imp 13421 89
imp 13422 89
imp 13417 13423
imp 13424 89
* 420 395
s 13426
= 169 13427
imp 13428 89
all 13429
imp 13430 89
* 1 13427
+ 13432 17
= 309 13433
imp 13434 89
all 13435
imp 13436 89
imp 13437 89
imp 13431 13438
imp 13439 89
= 7 13427
imp 13441 89
all 13442
imp 13443 89
+ 13432 5
= 309 13445
imp 13446 89
all 13447
imp 13448 89
imp 13449 89
imp 13444 13450
imp 13451 89
imp 13452 104
imp 13440 13453
* 531 309
s 13455
= 169 13456
imp 13457 89
all 13458
imp 13459 89
* 1 13456
+ 13461 17
= 400 13462
imp 13463 89
all 13464
imp 13465 89
imp 13466 89
imp 13460 13467
imp 13468 89
= 7 13456
imp 13470 89
all 13471
imp 13472 89
+ 13461 5
= 400 13474
imp 13475 89
all 13476
imp 13477 89
imp 13478 89
imp 13473 13479
imp 13480 89
imp 13481 104
imp 13469 13482
all 13483
* 329 400
s 13485
= 169 13486
imp 13487 89
all 13488
imp 13489 89
* 1 13486
+ 13491 17
= 511 13492
imp 13493 89
all 13494
imp 13495 89
imp 13496 89
imp 13490 13497
imp 13498 89
= 7 13486
imp 13500 89
all 13501
imp 13502 89
+ 13491 5
= 511 13504
imp 13505 89
all 13506
imp 13507 89
imp 13508 89
imp 13503 13509
imp 13510 89
imp 13511 104
imp 13499 13512
all 13513
all 13514
= 1519 664
imp 13516 89
all 13517
imp 13518 89
imp 13519 89
imp 662 13520
imp 13521 89
= 1519 676
imp 13523 89
all 13524
imp 13525 89
imp 13526 89
imp 675 13527
imp 13528 89
imp 13529 104
imp 13522 13530
all 13531
all 13532
all 13533
spec 689 252 2509
spec 13534 127 13535
spec 13515 17 13536
spec 13484 1 13537
spec 13454 5 13538
= 563 252
imp 13540 89
all 13541
imp 13542 89
imp 13400 13452
imp 13543 13544
imp 399 12860
all 13546
spec 13547 17 2509
spec 13545 1 13548
mp 3383 13549 2509
mp 13354 13550 2509
mp 13425 13539 13551
mp 13413 13552 2509
subst 13400 1 5 13553 2509
mp 13385 2509 13554
intro 13555
gen 13556
mp 13356 13373 13557
intro 13558
dne 13559
intro 13560
intro 13561
intro 13562
gen 13563
gen 13564
gen 13565
gen 13566
gen 13567
gen 13568
gen 13569
mp 1218 13339 13570
intro 13571
imp 562 908
imp 308 13573
all 13574
+ 252 17
+ 13576 1
= 13577 5
imp 13578 89
all 13579
imp 13580 89
imp 13581 89
imp 13575 13582
imp 13583 89
imp 13584 89
imp 308 13585
imp 13586 89
imp 13587 89
all 13588
+ 6025 1
= 13590 5
imp 13591 89
all 13592
imp 13593 89
imp 13594 89
imp 911 13595
imp 13596 89
imp 13597 89
imp 308 13598
imp 13599 89
imp 13600 89
all 13601
imp 13602 89
spec 921 113 2509
spec 13603 5 13604
imp 1193 251
imp 510 13606
all 13607
all 13608
imp 13609 89
imp 1372 13610
imp 13611 89
imp 13612 89
all 13613
imp 13614 89
imp 13615 89
all 13616
imp 13617 89
imp 1161 1132
imp 399 13619
all 13620
all 13621
imp 13622 89
all 13623
imp 1566 908
imp 308 13625
all 13626
imp 1193 1132
imp 510 13628
all 13629
all 13630
imp 13631 89
all 13632
imp 13633 89
imp 7539 13634
imp 13627 13635
imp 308 13636
= 2878 5
imp 13638 89
all 13639
imp 13640 89
imp 12859 1132
imp 1069 13642
all 13643
all 13644
imp 13645 89
all 13646
imp 13647 89
imp 13641 13648
imp 911 13649
imp 308 13650
all 13651
= 1990 5
imp 13653 89
all 13654
imp 13655 89
= 2159 1077
imp 13657 89
all 13658
imp 13659 89
imp 13660 89
imp 1075 13661
imp 13662 89
imp 13663 1132
imp 1069 13664
all 13665
all 13666
imp 13667 89
all 13668
imp 13669 89
imp 13656 13670
imp 911 13671
imp 308 13672
all 13673
all 13674
spec 1145 127 2509
spec 13675 112 13676
spec 13652 17 13677
spec 13637 1 13678
mp 308 13679 2509
mp 13575 13680 2509
= 1511 13576
imp 13682 89
all 13683
imp 13684 89
= 2099 6025
imp 13686 89
all 13687
imp 13688 89
imp 13594 7539
imp 13689 13690
= 2878 17
imp 13692 89
all 13693
imp 13694 89
imp 108 13641
imp 13695 13696
all 13697
spec 125 127 2509
spec 13698 8220 13699
spec 13691 1 13700
= 8220 8220
spec 13683 5 2509
refl 8220
law 13704
mp 13702 13703 13705
intro 13706
mp 13685 13701 13707
mp 13581 13708 2509
mp 3158 13681 13709
imp 12859 251
imp 1455 13711
all 13712
all 13713
imp 13714 89
imp 7748 13715
imp 13716 89
imp 13717 89
all 13718
imp 13719 89
imp 13720 89
all 13721
imp 13722 89
* 531 112
s 13724
= 563 13725
imp 13726 89
all 13727
imp 13728 89
* 1 13725
+ 13730 127
= 5 13731
imp 13732 89
all 13733
imp 13734 89
imp 13735 89
imp 13729 13736
imp 13737 89
= 127 12488
imp 13739 89
all 13740
imp 13741 89
imp 13742 89
imp 12486 13743
imp 13744 89
= 112 12488
imp 13746 89
all 13747
imp 13748 89
imp 13749 89
imp 12486 13750
imp 13751 89
imp 13745 13752
imp 510 13753
all 13754
all 13755
imp 13756 89
imp 13738 13757
imp 13758 89
imp 13759 89
all 13760
imp 1566 993
imp 308 13762
all 13763
imp 2230 1055
imp 308 13765
all 13766
* 748 127
s 13768
= 169 13769
imp 13770 89
all 13771
imp 13772 89
* 1 13769
+ 13774 17
= 5 13775
imp 13776 89
all 13777
imp 13778 89
imp 13779 89
imp 13773 13780
imp 13781 89
= 252 1077
imp 13783 89
all 13784
imp 13785 89
imp 13786 89
imp 1075 13787
imp 13788 89
imp 13789 1091
imp 1455 13790
all 13791
all 13792
imp 13793 89
imp 13782 13794
imp 13795 89
imp 13796 89
all 13797
imp 13798 89
imp 451 13799
imp 13767 13800
imp 499 13801
imp 451 949
imp 308 13803
all 13804
= 5 13406
imp 13806 89
all 13807
imp 13808 89
imp 13809 89
imp 13404 13810
imp 13811 89
= 395 1154
imp 13813 89
all 13814
imp 13815 89
imp 13816 89
imp 1152 13817
imp 13818 89
= 112 1154
imp 13820 89
all 13821
imp 13822 89
imp 13823 89
imp 1152 13824
imp 13825 89
imp 13819 13826
imp 1069 13827
all 13828
all 13829
imp 13830 89
imp 13812 13831
imp 13832 89
imp 13833 89
all 13834
imp 13835 89
imp 562 13836
imp 13805 13837
imp 945 13838
all 13839
spec 1107 1 2509
spec 1106 5 13841
spec 13840 112 13842
spec 13802 17 13843
mp 387 13844 2509
mp 13764 13845 2509
= 13590 17
imp 13847 89
all 13848
imp 13849 89
= 113 6025
imp 13851 89
all 13852
imp 13853 89
= 128 5745
imp 13855 89
all 13856
imp 13857 89
= 5746 5
imp 13859 89
all 13860
imp 13861 89
imp 13862 1117
imp 13858 13863
spec 9375 13576 9376
spec 13864 5 13865
+ 17 252
= 13867 13576
spec 13852 252 2509
spec 8259 252 8260
mp 13868 13869 13870
intro 13871
mp 13854 13866 13872
mp 13850 13873 2509
mp 117 13846 13874
= 2231 3402
imp 13876 89
all 13877
imp 13878 89
+ 3407 395
= 17 13880
imp 13881 89
all 13882
imp 13883 89
imp 13884 89
imp 13879 13885
imp 13886 89
imp 12882 251
imp 3397 13888
all 13889
all 13890
imp 13891 89
imp 13887 13892
imp 13893 89
imp 13894 89
all 13895
imp 13896 89
imp 13897 89
all 13898
imp 13899 89
spec 13898 1 2509
imp 1193 13752
imp 510 13902
all 13903
all 13904
imp 13905 89
imp 13738 13906
imp 13907 89
spec 13718 17 2509
mp 13738 2509 2509
= 252 12787
imp 13911 89
all 13912
imp 13913 89
imp 13914 89
imp 12785 13915
imp 13916 89
= 127 12787
imp 13918 89
all 13919
imp 13920 89
imp 13921 89
imp 12785 13922
imp 13923 89
imp 13917 13924
imp 7344 13925
= 252 1154
imp 13927 89
all 13928
imp 13929 89
imp 13930 89
imp 1152 13931
imp 13932 89
imp 13819 13933
imp 3397 13934
all 13935
spec 13936 5 2509
spec 13926 1 13937
mp 510 13938 2509
* 329 511
s 13940
= 7 13941
imp 13942 89
all 13943
imp 13944 89
* 1 13941
+ 13946 5
= 1519 13947
imp 13948 89
all 13949
imp 13950 89
imp 13951 89
imp 13945 13952
imp 13953 89
imp 13954 13917
imp 7344 13955
imp 12882 13819
imp 3397 13957
all 13958
spec 13959 5 2509
spec 13956 1 13960
mp 510 13961 2509
mp 1193 13962 2509
mp 13745 13939 13963
intro 13964
intro 13965
gen 13966
gen 13967
mp 13905 13910 13968
intro 13969
mp 13908 13909 13970
intro 13971
mp 13720 13901 13972
intro 13973
intro 13974
mp 13756 2509 2509
intro 13976
intro 13977
mp 13758 2509 13978
intro 13979
dne 13980
mp 13756 13975 13981
intro 13982
intro 13910
intro 13984
mp 13758 2509 13985
intro 13986
dne 13987
mp 13738 13983 13988
intro 13989
mp 13759 13990 2509
mp 13900 2509 13991
intro 13992
gen 13993
mp 13761 13875 13994
intro 13995
dne 13996
mp 13723 2509 13997
intro 13998
gen 13999
mp 13624 13710 14000
intro 14001
dne 14002
intro 14003
mp 13581 2509 2509
intro 14005
intro 14006
mp 13583 2509 14007
intro 14008
dne 14009
mp 13581 14004 14010
intro 14011
mp 13575 2509 2509
intro 14013
intro 14014
mp 13583 2509 14015
intro 14016
dne 14017
mp 13575 14012 14018
intro 14019
mp 13584 2509 2509
intro 14021
intro 14022
mp 13586 2509 14023
intro 14024
dne 14025
mp 13584 14020 14026
intro 14027
mp 308 2509 2509
intro 14029
intro 14030
mp 13586 2509 14031
intro 14032
dne 14033
mp 308 14028 14034
intro 14035
mp 13587 14036 2509
mp 13618 2509 14037
intro 14038
gen 14039
mp 13589 13605 14040
intro 14041
dne 14042
gen 14043
gen 14044
gen 14045
gen 14046
mp 1178 13572 14047
intro 14048
imp 1161 13752
imp 8219 14050
all 14051
all 14052
imp 14053 89
all 14054
imp 14055 89
imp 451 14056
all 14057
= 25 17
imp 14059 89
all 14060
imp 14061 89
spec 14057 5 2509
spec 92 5 2509
mp 14062 14063 14064
intro 14065
= 169 420
imp 14067 89
all 14068
imp 14069 89
imp 14070 14050
all 14071
all 14072
imp 14073 89
all 14074
imp 14075 89
imp 1000 14076
imp 14057 14077
all 14078
= 2 17
imp 14080 89
all 14081
imp 14082 89
imp 236 1133
all 14084
all 14085
imp 14086 89
all 14087
imp 14088 89
imp 14083 14089
ind 14057
= 0 244
imp 14092 89
all 14093
imp 14094 89
imp 14095 89
imp 242 14096
imp 14097 89
imp 12495 14098
imp 236 14099
all 14100
all 14101
spec 14087 0 2509
= 330 0
imp 14104 89
all 14105
imp 14106 89
imp 97 3641
imp 14107 14108
spec 9413 0 9414
spec 14109 5 14110
mp 236 14111 2509
spec 97 5 2509
mp 14083 14112 14113
mp 9407 9408 14114
intro 14115
dne 14116
intro 14117
intro 14118
gen 14119
gen 14120
mp 14102 14103 14121
intro 14122
intro 14123
mp 14090 14091 14124
mp 451 2509 2509
= 169 531
imp 14127 89
all 14128
imp 14129 89
imp 1193 1091
imp 14130 14131
all 14132
all 14133
imp 14134 89
all 14135
imp 14136 89
imp 12794 89
all 14138
imp 1161 89
all 14140
imp 14141 89
= 511 244
imp 14143 89
all 14144
imp 14145 89
imp 14146 89
imp 242 14147
imp 14148 89
imp 14149 89
all 14150
imp 14151 89
all 14152
spec 746 252 2509
spec 14153 127 14154
spec 14142 5 14155
imp 12859 13826
imp 752 14157
all 14158
all 14159
imp 14160 89
all 14161
imp 14162 89
* 420 252
s 14164
= 169 14165
imp 14166 89
all 14167
imp 14168 89
* 1 14165
+ 14170 17
= 5 14171
imp 14172 89
all 14173
imp 14174 89
imp 14175 89
imp 14169 14176
imp 14177 89
imp 13933 13826
imp 399 14179
all 14180
all 14181
imp 14182 89
imp 14178 14183
imp 14184 89
imp 14185 89
all 14186
= 59 395
imp 14188 89
all 14189
imp 14190 89
imp 1566 14191
imp 308 14192
all 14193
* 531 395
s 14195
= 169 14196
imp 14197 89
all 14198
imp 14199 89
* 1 14196
+ 14201 17
= 5 14202
imp 14203 89
all 14204
imp 14205 89
imp 14206 89
imp 14200 14207
imp 14208 89
= 395 1186
imp 14210 89
all 14211
imp 14212 89
imp 14213 89
imp 1184 14214
imp 14215 89
= 112 1186
imp 14217 89
all 14218
imp 14219 89
imp 14220 89
imp 1184 14221
imp 14222 89
imp 14216 14223
imp 510 14224
all 14225
all 14226
imp 14227 89
imp 14209 14228
imp 14229 89
imp 14230 89
all 14231
imp 14232 89
imp 1566 14233
imp 14194 14234
imp 1497 14235
= 59 309
imp 14237 89
all 14238
imp 14239 89
imp 451 14240
imp 308 14241
all 14242
= 5 13378
imp 14244 89
all 14245
imp 14246 89
imp 14247 89
imp 13377 14248
imp 14249 89
= 309 12852
imp 14251 89
all 14252
imp 14253 89
imp 14254 89
imp 12850 14255
imp 14256 89
= 112 12852
imp 14258 89
all 14259
imp 14260 89
imp 14261 89
imp 12850 14262
imp 14263 89
imp 14257 14264
imp 1069 14265
all 14266
all 14267
imp 14268 89
imp 14250 14269
imp 14270 89
imp 14271 89
all 14272
imp 14273 89
imp 2230 14274
imp 14243 14275
imp 2132 14276
all 14277
= 400 1077
imp 14279 89
all 14280
imp 14281 89
imp 14282 89
imp 1075 14283
imp 14284 89
imp 14285 1091
imp 1069 14286
all 14287
all 14288
imp 14289 89
imp 1065 14290
imp 14291 89
imp 14292 89
all 14293
imp 14294 89
imp 451 14295
imp 1058 14296
imp 499 14297
all 14298
all 14299
spec 1107 5 2509
spec 14300 112 14301
spec 14278 17 14302
spec 14236 1 14303
mp 945 14304 2509
imp 2610 14191
imp 308 14306
spec 14307 1 2509
mp 308 14308 2509
= 128 395
imp 14310 89
all 14311
imp 14312 89
imp 3158 108
imp 6019 14314
spec 124 112 12361
spec 14315 252 14316
mp 562 14317 2509
mp 14313 14318 2509
mp 2230 14309 14319
intro 14320
intro 14321
gen 14322
mp 952 14305 14323
= 2878 127
imp 14325 89
all 14326
imp 14327 89
imp 13656 108
imp 12999 14329
spec 124 395 12361
spec 14330 112 14331
* 420 309
s 14333
= 7 14334
imp 14335 89
all 14336
imp 14337 89
* 1 14334
+ 14339 5
= 400 14340
imp 14341 89
all 14342
imp 14343 89
imp 14344 89
imp 14338 14345
imp 14346 89
imp 14347 2076
imp 1193 4754
all 14349
imp 13366 4887
all 14351
all 14352
spec 1112 395 2509
spec 14353 252 14354
spec 14350 17 14355
spec 14348 1 14356
mp 12794 14357 2509
mp 2610 14332 14358
mp 14328 14359 2509
mp 562 14324 14360
imp 12882 14223
imp 10596 14362
all 14363
all 14364
imp 14365 89
all 14366
imp 14367 89
spec 14366 1 2509
= 5 252
imp 14370 89
= 330 309
imp 14372 89
all 14373
imp 14374 89
= 395 13504
imp 14376 89
all 14377
imp 14378 89
imp 14379 89
imp 13503 14380
imp 14381 89
= 127 13504
imp 14383 89
all 14384
imp 14385 89
imp 14386 89
imp 13503 14387
imp 14388 89
imp 14382 14389
imp 14375 14390
= 252 12852
imp 14392 89
all 14393
imp 14394 89
imp 14395 89
imp 12850 14396
imp 14397 89
imp 14257 14398
imp 1455 14399
all 14400
spec 14401 5 2509
spec 14391 1 14402
mp 399 14403 2509
* 329 1519
s 14405
= 7 14406
imp 14407 89
all 14408
imp 14409 89
* 1 14406
+ 14411 5
= 2159 14412
imp 14413 89
all 14414
imp 14415 89
imp 14416 89
imp 14410 14417
imp 14418 89
imp 14419 14382
imp 14375 14420
imp 12906 14257
imp 1455 14422
all 14423
spec 14424 5 2509
spec 14421 1 14425
mp 399 14426 2509
mp 12859 14427 2509
mp 13933 14404 14428
intro 14429
spec 13001 252 13002
spec 13008 252 13009
mp 752 14432 2509
mp 2109 14431 14433
mp 14371 14434 2509
mp 399 14430 14435
mp 13826 2509 14436
intro 14437
* 6 400
s 14439
= 169 14440
imp 14441 89
all 14442
imp 14443 89
* 1 14440
+ 14445 17
= 127 14446
imp 14447 89
all 14448
imp 14449 89
imp 14450 89
imp 14444 14451
imp 14452 89
subst 1710 5 252 2509 3000
* 748 511
s 14455
= 7 14456
imp 14457 89
all 14458
imp 14459 89
* 1 14456
+ 14461 5
= 1519 14462
imp 14463 89
all 14464
imp 14465 89
imp 14466 89
imp 14460 14467
imp 14468 89
* 1941 400
s 14470
= 7 14471
imp 14472 89
all 14473
imp 14474 89
* 1 14471
+ 14476 5
= 127 14477
imp 14478 89
all 14479
imp 14480 89
imp 14481 89
imp 14475 14482
imp 14483 89
= 563 14456
imp 14485 89
all 14486
imp 14487 89
+ 14461 127
= 1519 14489
imp 14490 89
all 14491
imp 14492 89
imp 14493 89
imp 14488 14494
imp 14495 89
* 1941 1519
s 14497
= 1567 14498
imp 14499 89
all 14500
imp 14501 89
* 1 14498
+ 14503 252
= 2159 14504
imp 14505 89
all 14506
imp 14507 89
imp 14508 89
imp 14502 14509
imp 14510 89
= 7 14498
imp 14512 89
all 14513
imp 14514 89
+ 14503 5
= 2159 14516
imp 14517 89
all 14518
imp 14519 89
imp 14520 89
imp 14515 14521
imp 14522 89
imp 14523 2600
imp 14511 14524
* 1943 2159
s 14526
= 169 14527
imp 14528 89
all 14529
imp 14530 89
* 1 14527
+ 14532 17
= 1921 14533
imp 14534 89
all 14535
imp 14536 89
imp 14537 89
imp 14531 14538
imp 14539 89
= 7 14527
imp 14541 89
all 14542
imp 14543 89
+ 14532 5
= 1921 14545
imp 14546 89
all 14547
imp 14548 89
imp 14549 89
imp 14544 14550
imp 14551 89
imp 14552 104
imp 14540 14553
all 14554
* 329 1921
s 14556
= 169 14557
imp 14558 89
all 14559
imp 14560 89
* 1 14557
+ 14562 17
= 2000 14563
imp 14564 89
all 14565
imp 14566 89
imp 14567 89
imp 14561 14568
imp 14569 89
= 7 14557
imp 14571 89
all 14572
imp 14573 89
+ 14562 5
= 2000 14575
imp 14576 89
all 14577
imp 14578 89
imp 14579 89
imp 14574 14580
imp 14581 89
imp 14582 104
imp 14570 14583
all 14584
all 14585
= 3508 664
imp 14587 89
all 14588
imp 14589 89
imp 14590 89
imp 662 14591
imp 14592 89
= 3508 676
imp 14594 89
all 14595
imp 14596 89
imp 14597 89
imp 675 14598
imp 14599 89
imp 14600 104
imp 14593 14601
all 14602
all 14603
all 14604
spec 689 511 2509
spec 14605 400 14606
spec 14586 252 14607
spec 14555 112 14608
spec 14525 1 14609
mp 14496 14610 2509
mp 14469 14611 2509
subst 14484 112 1 14612 2509
intro 14613
* 6 1519
s 14615
= 169 14616
imp 14617 89
all 14618
imp 14619 89
* 1 14616
+ 14621 17
= 2159 14622
imp 14623 89
all 14624
imp 14625 89
imp 14626 89
imp 14620 14627
imp 14628 89
refl 252
law 14630
subst 8539 252 5 14454 14631
subst 14629 5 252 14632 2509
mp 14469 14614 14633
subst 14453 252 5 14454 14634
mp 13826 2509 14635
intro 14636
mp 14371 14438 14637
intro 14638
dne 14639
intro 14640
intro 14641
gen 14642
gen 14643
mp 14160 14369 14644
intro 14645
intro 14646
mp 14182 2509 2509
intro 14648
intro 14649
mp 14184 2509 14650
intro 14651
dne 14652
mp 14182 14647 14653
intro 14654
mp 14178 2509 2509
intro 14656
intro 14657
mp 14184 2509 14658
intro 14659
dne 14660
mp 14178 14655 14661
intro 14662
mp 14185 14663 2509
mp 14368 2509 14664
intro 14665
gen 14666
mp 14187 14361 14667
intro 14668
dne 14669
mp 14163 2509 14670
intro 14671
gen 14672
mp 14139 14156 14673
intro 14674
dne 14675
mp 14137 2509 14676
intro 14677
gen 14678
mp 14055 14126 14679
intro 14680
dne 14681
intro 14682
= 25 168
imp 14684 89
all 14685
imp 14686 89
imp 186 108
imp 14687 14688
spec 124 193 12361
spec 14689 17 14690
spec 102 1 2509
mp 102 14691 14692
mp 1000 14693 2509
mp 451 14683 14694
intro 14695
intro 14696
gen 14697
mp 14079 14125 14698
mp 14058 14066 14699
intro 14700
intro 14701
intro 14702
gen 14703
gen 14704
gen 14705
gen 14706
mp 1146 14049 14707
intro 14708
mp 248 2509 2509
intro 14710
intro 14711
mp 250 2509 14712
intro 14713
dne 14714
+ 5 243
= 14716 127
spec 6017 243 2509
* 5 658
+ 17 14719
= 14720 1
subst 8511 127 244 2509 8916
spec 4545 243 4546
subst 14721 244 127 14722 14723
mp 14717 14718 14724
intro 14725
mp 6019 2509 14726
intro 14727
gen 14728
mp 247 14715 14729
intro 14730
dne 14731
intro 14732
gen 14733
gen 14734
gen 14735
gen 14736
mp 1113 14709 14737
intro 14738
s 8862
* 14740 1
* 14165 17
s 14742
= 14741 14743
imp 14744 89
all 14745
imp 14746 89
imp 1765 14747
all 14748
imp 14749 89
all 14750
imp 204 949
imp 308 14752
all 14753
* 6 395
s 14755
* 14756 1
* 12781 17
s 14758
= 14757 14759
imp 14760 89
all 14761
imp 14762 89
imp 1000 14763
all 14764
imp 14765 89
all 14766
imp 14767 89
imp 14754 14768
imp 945 14769
spec 1017 17 2509
spec 14770 5 14771
mp 499 14772 2509
mp 1058 14773 2509
= 330 14165
imp 14775 89
all 14776
imp 14777 89
+ 14170 112
= 5 14779
imp 14780 89
all 14781
imp 14782 89
imp 14783 89
imp 14778 14784
imp 14785 89
imp 1161 13826
imp 399 14787
all 14788
all 14789
imp 14790 89
imp 14786 14791
imp 14792 89
imp 14793 89
all 14794
imp 14795 89
* 658 5
s 14797
* 657 252
+ 14799 17
* 14798 14800
+ 252 14801
= 14802 664
imp 14803 89
all 14804
imp 14805 89
imp 14806 89
imp 662 14807
imp 14808 89
* 14196 112
s 14810
* 14195 309
+ 14812 127
* 14811 14813
+ 309 14814
= 14815 1077
imp 14816 89
all 14817
imp 14818 89
imp 14819 89
imp 1075 14820
imp 14821 89
imp 1084 14822
imp 1069 14823
all 14824
all 14825
imp 14826 89
imp 14809 14827
imp 14828 89
s 643
* 237 127
+ 14831 5
* 14830 14832
+ 127 14833
spec 14794 14834 2509
= 25 657
imp 14836 89
all 14837
imp 14838 89
imp 121 13007
spec 175 5 2509
spec 14840 237 14841
= 128 657
imp 14843 89
all 14844
imp 14845 89
imp 3158 121
imp 6707 14847
spec 7718 112 7719
spec 14848 237 14849
mp 4526 14850 2509
+ 12670 1
= 14852 657
imp 14853 89
all 14854
imp 14855 89
= 128 12670
imp 14857 89
all 14858
imp 14859 89
* 51 252
= 1511 14861
imp 14862 89
all 14863
imp 14864 89
+ 14861 1
= 14866 5
imp 14867 89
all 14868
imp 14869 89
imp 14870 3158
imp 14865 14871
imp 108 7539
imp 2103 14873
all 14874
spec 125 112 2509
spec 14875 4281 14876
spec 14872 237 14877
= 112 4281
spec 9348 4281 9349
= 1 12670
spec 56 112 2509
refl 4281
law 14883
subst 14881 4281 112 14882 14884
mp 14879 14880 14885
mp 14860 14878 14886
= 14866 421
imp 14888 89
all 14889
imp 14890 89
imp 3158 14891
imp 8749 14892
= 304 531
imp 14894 89
all 14895
imp 14896 89
+ 4279 1
= 14898 532
imp 14899 89
all 14900
imp 14901 89
imp 108 14902
imp 14897 14903
all 14904
= 14898 148
imp 14906 89
all 14907
imp 14908 89
imp 108 14909
imp 499 14910
all 14911
all 14912
spec 157 51 2509
spec 14913 168 14914
spec 14905 112 14915
spec 14893 112 14916
spec 483 17 2509
mp 8745 14917 14918
mp 6432 14919 6680
mp 14856 14887 14920
mp 14846 14851 14921
mp 14839 14842 14922
mp 662 2509 14923
* 1 14832
+ 14925 127
* 14926 238
+ 14927 5
= 14834 14928
spec 14804 14926 2509
s 1032
* 14931 14800
+ 252 14932
* 1 14800
+ 14934 252
* 14935 658
+ 14936 17
= 14933 14937
* 14165 1
s 14939
* 14164 395
+ 14941 5
* 14940 14942
+ 395 14943
* 1 14942
+ 14945 395
* 14946 14165
+ 14947 5
= 14944 14948
all 14949
* 14196 1
s 14951
* 14195 17
+ 14953 5
* 14952 14954
+ 17 14955
* 1 14954
+ 14957 17
* 14958 14196
+ 14959 5
= 14956 14960
all 14961
all 14962
spec 1030 237 2509
spec 14963 127 14964
spec 14950 5 14965
spec 14938 1 14966
mp 14929 14930 14967
intro 14968
mp 14806 14924 14969
intro 14970
mp 14809 2509 14971
* 1071 1
= 14973 14814
imp 14974 89
all 14975
imp 14976 89
* 13341 1
= 14978 5
imp 14979 89
all 14980
imp 14981 89
= 5781 13378
imp 14983 89
all 14984
imp 14985 89
imp 14986 89
imp 13377 14987
imp 14988 89
imp 14982 14989
imp 13385 14990
+ 14941 112
* 14743 14992
= 169 13387
imp 14994 89
all 14995
imp 14996 89
+ 13392 17
= 511 14998
imp 14999 89
all 15000
imp 15001 89
imp 15002 89
imp 14997 15003
imp 15004 89
* 13387 1
= 15006 5
imp 15007 89
all 15008
imp 15009 89
= 5803 14998
imp 15011 89
all 15012
imp 15013 89
imp 15014 89
imp 14997 15015
imp 15016 89
imp 15010 15017
imp 15005 15018
all 15019
= 169 13941
imp 15021 89
all 15022
imp 15023 89
+ 13946 17
= 1519 15025
imp 15026 89
all 15027
imp 15028 89
imp 15029 89
imp 15024 15030
imp 15031 89
* 13941 1
= 15033 5
imp 15034 89
all 15035
imp 15036 89
+ 1519 5
= 15038 15025
imp 15039 89
all 15040
imp 15041 89
imp 15042 89
imp 15024 15043
imp 15044 89
imp 15037 15045
imp 15032 15046
all 15047
all 15048
= 2159 664
imp 15050 89
all 15051
imp 15052 89
imp 15053 89
imp 662 15054
imp 15055 89
+ 2159 5
= 15057 664
imp 15058 89
all 15059
imp 15060 89
imp 15061 89
imp 662 15062
imp 15063 89
imp 1036 15064
imp 15056 15065
all 15066
all 15067
all 15068
spec 1050 395 2509
spec 15069 252 15070
spec 15049 5 15071
spec 15020 1 15072
spec 14991 14993 15073
mp 1084 15074 2509
= 14973 14811
imp 15076 89
all 15077
imp 15078 89
* 748 309
s 15080
* 15081 127
s 15082
= 14978 15083
imp 15084 89
all 15085
imp 15086 89
* 15083 5
= 14978 15088
imp 15089 89
all 15090
imp 15091 89
imp 15087 15092
= 15006 17
imp 15094 89
all 15095
imp 15096 89
= 15006 69
imp 15098 89
all 15099
imp 15100 89
imp 15097 15101
all 15102
spec 893 14740 2509
spec 15103 14743 15104
spec 15093 14992 15105
* 6 309
s 15107
* 15108 1
= 15109 15083
imp 15110 89
all 15111
imp 15112 89
imp 1976 15113
spec 15114 5 2509
mp 1069 15115 2509
mp 15079 15106 15116
mp 14977 15075 15117
intro 15118
intro 15119
gen 15120
gen 15121
mp 14826 14972 15122
intro 15123
mp 14829 14835 15124
intro 15125
mp 14796 2509 15126
intro 15127
gen 15128
mp 14751 14774 15129
intro 15130
dne 15131
intro 15132
intro 15133
intro 15134
gen 15135
gen 15136
gen 15137
gen 15138
mp 1108 14739 15139
intro 15140
mp 662 2509 2509
intro 15142
intro 15143
mp 670 2509 15144
intro 15145
dne 15146
mp 662 2509 15147
mp 668 2509 2509
intro 15149
intro 15150
mp 670 2509 15151
intro 15152
dne 15153
+ 395 17
= 15155 14779
imp 15156 89
all 15157
imp 15158 89
= 14939 17
imp 15160 89
all 15161
+ 309 112
+ 14201 127
= 15163 15164
imp 15165 89
all 15166
imp 15167 89
* 8 14165
+ 15169 112
= 15155 15170
spec 15166 8 2509
* 18 14196
+ 15173 127
= 8258 15174
* 5 14165
+ 15176 112
= 1 309
refl 395
law 15179
subst 15178 395 15177 2509 15180
* 17 14196
+ 15182 127
+ 15183 1
= 15184 15174
* 14196 5
= 1 15186
refl 14939
law 15188
subst 15187 14939 17 2509 15189
subst 1691 17 14939 15190 2649
+ 15183 15186
= 15192 1
* 127 252
* 1 15194
* 5 15194
+ 253 112
+ 15196 15197
+ 5 15198
+ 8969 15199
+ 15195 15200
+ 1 15201
= 1 15174
= 15174 1
+ 15196 253
+ 5 15205
+ 8969 15206
+ 15195 15207
+ 1 15208
+ 15209 112
* 252 395
* 5 15211
* 17 15211
+ 15213 11354
+ 17 15214
+ 691 15215
+ 15212 15216
+ 5 15217
+ 15218 127
= 15219 1
+ 15208 112
+ 1 15221
+ 15217 127
+ 5 15223
= 15224 8
= 15223 1
+ 15207 112
+ 15195 15227
+ 15216 127
+ 15212 15229
+ 15212 1
= 15230 15231
= 15229 1
+ 15206 112
+ 8969 15234
+ 15215 127
+ 691 15236
= 15237 9591
= 15236 1
+ 15205 112
+ 5 15240
+ 15214 127
+ 17 15242
= 15243 25
+ 15214 1
+ 11354 1
+ 15213 15246
= 15245 15247
* 395 309
* 112 15249
+ 15250 5
+ 15251 1
+ 15250 8
= 15252 15253
all 15254
spec 23 15196 2509
spec 15255 253 15256
spec 15248 112 15257
refl 15241
law 15259
subst 15244 15240 15198 15258 15260
+ 15215 1
+ 17 15245
= 15262 15263
+ 112 8
= 159 15265
all 15266
spec 23 5 2509
spec 15267 15205 15268
spec 15264 112 15269
subst 15239 15241 15199 15261 15270
refl 15235
law 15272
subst 15238 15234 15199 15271 15273
+ 15216 1
+ 691 15262
= 15275 15276
+ 9596 5
+ 15278 1
+ 9596 8
= 15279 15280
all 15281
spec 23 8969 2509
spec 15282 15206 15283
spec 15277 112 15284
subst 15233 15235 15200 15274 15285
refl 15228
law 15287
subst 15232 15227 15200 15286 15288
+ 15217 1
+ 15212 15275
= 15290 15291
* 17 15249
+ 15293 5
+ 15294 1
+ 15293 8
= 15295 15296
all 15297
spec 23 15195 2509
spec 15298 15207 15299
spec 15292 112 15300
subst 15226 15228 15201 15289 15301
refl 15222
law 15303
subst 15225 15221 15201 15302 15304
+ 15218 1
+ 5 15290
= 15306 15307
spec 23 1 2509
spec 22 15208 15309
spec 15308 112 15310
subst 15220 15222 15202 15305 15311
= 15174 3243
= 15173 1
+ 15194 252
+ 51 15315
* 13 15316
+ 15211 395
+ 51 15318
* 9292 15319
= 15320 1
+ 15195 8969
+ 1 15322
+ 15323 15206
+ 15212 691
+ 5 15325
+ 15326 15215
= 15327 1
+ 15322 15206
+ 1 15329
+ 15325 15215
+ 5 15331
= 15332 8
+ 15325 1
+ 15212 9591
= 15334 15335
spec 15298 8969 15299
spec 15336 15206 15337
refl 15330
law 15339
subst 15333 15329 15208 15338 15340
+ 15326 1
+ 5 15334
= 15342 15343
spec 22 15322 15309
spec 15344 15206 15345
subst 15328 15330 15209 15341 15346
* 1 15316
* 5 15316
+ 15348 15349
* 5 15319
* 17 15319
+ 15351 15352
= 15353 1
+ 15323 15349
+ 15326 15352
= 15356 15342
= 15352 1
* 5 51
* 5 15315
+ 15359 15360
* 17 15318
+ 8262 15362
= 15363 1
+ 5 15360
+ 17 15362
= 15366 25
+ 15211 1
* 17 15368
+ 15213 70
= 15369 15370
* 112 8
+ 148 882
= 15372 15373
all 15374
spec 74 5 2509
spec 15375 15194 15376
spec 15371 252 15377
refl 15365
law 15379
subst 15367 15360 15205 15378 15380
+ 1 15362
= 15363 15382
refl 15361
law 15384
subst 15383 15359 5 10543 15385
subst 15364 15365 15206 15381 15386
* 17 304
+ 8262 70
= 15388 15389
spec 15375 51 15376
spec 15390 15315 15391
subst 15358 15361 15206 15387 15392
refl 15355
law 15394
subst 15357 15349 15206 15393 15395
+ 1 15352
= 15353 15397
= 15351 1
* 1 15315
+ 52 15400
* 5 15318
+ 15359 15402
= 15403 1
+ 1 15400
+ 5 15402
= 15406 8
* 5 15368
+ 15212 59
= 15408 15409
spec 74 1 2509
spec 73 15194 15411
spec 15410 252 15412
refl 15405
law 15414
subst 15407 15400 15322 15413 15415
+ 1 15402
= 15403 15417
spec 53 1 2509
refl 15401
law 15420
subst 15418 52 1 15419 15421
subst 15404 15405 15323 15416 15422
* 5 304
+ 15359 59
= 15424 15425
spec 73 51 15411
spec 15426 15315 15427
subst 15399 15401 15323 15423 15428
refl 15350
law 15430
subst 15398 15348 15323 15429 15431
subst 15354 15355 15324 15396 15432
* 9292 1
+ 59 70
= 15434 15435
spec 80 1 2509
spec 79 5 15437
spec 15436 15316 15438
subst 15321 15350 15324 15433 15439
subst 15321 15324 15209 15347 15440
* 13 14165
* 9292 14196
= 15443 15434
= 14196 1
+ 15315 51
+ 15318 51
= 15447 1
+ 51 252
+ 15194 15449
+ 15211 304
+ 51 15368
= 15451 15452
+ 15249 8
+ 15249 1
+ 5 15455
= 15454 15456
all 15457
spec 34 15194 2509
spec 15458 51 15459
spec 15453 252 15460
+ 15194 10886
+ 395 51
+ 15211 15463
= 15464 15368
+ 1 395
= 2099 15466
spec 15 252 2509
spec 15467 51 15468
refl 15462
law 15470
subst 15465 10886 15449 15469 15471
+ 15318 1
+ 15211 2099
= 15473 15474
+ 15249 5
+ 15476 1
= 15477 15454
all 15478
spec 23 15194 2509
spec 15479 252 15480
spec 15475 51 15481
subst 15448 15462 15450 15472 15482
subst 15448 15450 15316 15461 15483
s 15315
= 1 15447
+ 15315 0
s 15487
+ 15318 0
s 15489
= 15490 193
add0 15315
law 15492
refl 15488
law 15494
subst 15491 15487 15315 15493 15495
addS 15315 0
law 15497
subst 15448 15488 15485 15496 15498
refl 15446
law 15500
subst 15486 15446 15485 15499 15501
= 14196 193
= 14195 1
* 10872 252
* 15449 395
= 15506 1
+ 252 15194
spec 15467 15194 15468
+ 14861 15194
* 51 395
+ 15511 15211
+ 1 15211
= 15512 15513
spec 56 252 2509
refl 15510
law 15516
subst 15514 14861 252 15515 15517
* 15449 1
+ 55 5975
= 15519 15520
spec 4140 127 4141
spec 15521 252 15522
subst 15507 15510 15508 15518 15523
subst 15507 15508 15315 15509 15524
= 14195 10628
= 531 1
= 1 10886
= 10886 1
+ 127 0
s 15530
= 10468 193
add0 127
law 15533
refl 15531
law 15535
subst 15532 15530 127 15534 15536
addS 127 0
law 15538
subst 15529 15531 420 15537 15539
refl 10884
law 15541
subst 15528 10884 420 15540 15542
subst 15527 10884 10872 10889 15543
refl 14164
law 15545
subst 15526 420 10872 15544 15546
subst 15504 15505 15315 15525 15547
refl 14165
law 15549
subst 15503 14164 15315 15548 15550
subst 15445 15485 15446 15502 15551
subst 15445 15446 15316 15484 15552
refl 15442
law 15554
subst 15444 14165 15316 15553 15555
= 15173 14201
spec 4545 1 4546
refl 15169
law 15559
subst 15557 8 13 15558 15560
subst 15314 15442 15317 15556 15561
subst 15314 15317 15209 15441 15562
refl 15170
law 15564
subst 15313 15169 15209 15563 15565
subst 15204 15210 15202 15312 15566
subst 15203 15170 15202 15567 15565
+ 15199 15323
+ 11354 127
+ 15213 15570
+ 17 15571
+ 15572 15326
= 15573 1
+ 8969 15198
+ 15195 15575
+ 1 15576
+ 5 15577
+ 691 15571
+ 15212 15579
+ 5 15580
+ 17 15581
= 15582 1
+ 5 15576
+ 1 15584
+ 17 15580
+ 5 15586
= 15587 8
= 15586 1
+ 5 15575
+ 15195 15590
+ 17 15579
+ 15212 15592
= 15593 15231
+ 17 9591
+ 691 25
= 15595 15596
+ 5 113
= 15265 15598
all 15599
spec 34 5 2509
spec 15600 8969 15601
spec 15597 15198 15602
refl 15591
law 15604
subst 15594 15590 15200 15603 15605
+ 17 15231
+ 15212 25
= 15607 15608
spec 15600 15195 15601
spec 15609 15575 15610
subst 15589 15591 15201 15606 15611
refl 15585
law 15613
subst 15588 15584 15201 15612 15614
spec 15600 1 15601
spec 32 15576 15616
subst 15583 15585 15202 15615 15617
+ 15198 15323
+ 5 15619
+ 15571 15326
+ 17 15621
= 15622 25
= 15621 1
+ 8969 15197
+ 15195 15625
+ 1 15626
+ 15196 15627
+ 691 15570
+ 15212 15629
+ 5 15630
+ 15213 15631
= 15632 1
+ 15196 15626
+ 1 15634
+ 15213 15630
+ 5 15636
= 15637 8
= 15636 1
+ 15196 15625
+ 15195 15640
+ 15213 15629
+ 15212 15642
= 15643 15231
+ 15213 9591
+ 15213 1
+ 691 15646
= 15645 15647
+ 15250 1
+ 5 15649
= 15253 15650
all 15651
spec 34 15196 2509
spec 15652 8969 15653
spec 15648 15197 15654
refl 15641
law 15656
subst 15644 15640 15575 15655 15657
+ 15213 15231
+ 15212 15646
= 15659 15660
spec 15652 15195 15653
spec 15661 15625 15662
subst 15639 15641 15576 15658 15663
refl 15635
law 15665
subst 15638 15634 15576 15664 15666
+ 15213 8
+ 5 15646
= 15668 15669
spec 15652 1 15653
spec 15670 15626 15671
subst 15633 15635 15577 15667 15672
+ 15197 15323
+ 15196 15674
+ 15570 15326
+ 15213 15676
= 15677 15646
= 15676 1
+ 8969 112
+ 15195 15680
+ 1 15681
+ 253 15682
+ 691 127
+ 15212 15684
+ 5 15685
+ 11354 15686
= 15687 1
+ 253 15681
+ 1 15689
+ 11354 15685
+ 5 15691
= 15692 8
= 15691 1
+ 253 15680
+ 15195 15695
+ 11354 15684
+ 15212 15697
= 15698 15231
+ 11354 9591
+ 691 15246
= 15700 15701
+ 11501 8
+ 11501 1
+ 5 15704
= 15703 15705
all 15706
spec 34 253 2509
spec 15707 8969 15708
spec 15702 112 15709
refl 15696
law 15711
subst 15699 15695 15625 15710 15712
+ 11354 15231
+ 15212 15246
= 15714 15715
spec 15707 15195 15708
spec 15716 15680 15717
subst 15694 15696 15626 15713 15718
refl 15690
law 15720
subst 15693 15689 15626 15719 15721
+ 11354 8
+ 5 15246
= 15723 15724
spec 15707 1 15708
spec 15725 15681 15726
subst 15688 15690 15627 15722 15727
+ 112 15323
+ 253 15729
+ 127 15326
+ 11354 15731
= 15732 15246
= 15731 1
+ 112 15322
+ 1 15735
+ 127 15325
+ 5 15737
= 15738 8
= 15737 1
+ 112 8969
+ 15195 15741
+ 127 691
+ 15212 15743
= 15744 15231
= 128 3243
spec 15 112 2509
spec 15746 8969 15747
refl 15742
law 15749
subst 15745 15741 15680 15748 15750
+ 127 15231
+ 15212 128
= 15752 15753
+ 252 8
+ 5 1511
= 15755 15756
all 15757
spec 34 112 2509
spec 15758 15195 15759
spec 15754 8969 15760
subst 15740 15742 15681 15751 15761
refl 15736
law 15763
subst 15739 15735 15681 15762 15764
spec 15758 1 15759
spec 10879 15322 15766
subst 15734 15736 15682 15765 15767
refl 15730
law 15769
subst 15733 15729 15682 15768 15770
+ 15570 1
+ 11354 128
= 15772 15773
+ 11501 5
+ 15775 1
= 15776 15703
all 15777
spec 23 253 2509
spec 15778 112 15779
spec 15774 15323 15780
subst 15679 15730 15683 15771 15781
subst 15679 15683 15627 15728 15782
refl 15675
law 15784
subst 15678 15674 15627 15783 15785
+ 15571 1
+ 15213 15772
= 15787 15788
spec 15255 15197 15256
spec 15789 15323 15790
subst 15624 15675 15628 15786 15791
subst 15624 15628 15577 15673 15792
refl 15620
law 15794
subst 15623 15619 15577 15793 15795
+ 15572 1
+ 17 15787
= 15797 15798
spec 15267 15198 15268
spec 15799 15323 15800
subst 15574 15620 15578 15796 15801
subst 15574 15578 15202 15618 15802
+ 15199 14939
+ 15572 15186
= 15805 15797
= 15186 1
* 15316 1
* 15319 5
= 15809 1
* 15315 1
+ 55 15811
* 15318 5
+ 218 15813
= 15814 1
+ 1 15811
+ 5 15813
= 15817 8
= 15813 1
* 15194 1
+ 15820 5975
* 15211 5
+ 15822 5839
= 15823 1
+ 15195 5975
+ 15212 5839
= 15826 15231
* 395 1
= 15828 10628
spec 66 252 2509
spec 15829 1 15830
refl 15825
law 15832
subst 15827 5975 8969 15831 15833
+ 1 5839
= 15823 15835
= 15822 1
* 127 8969
* 252 691
= 15839 1
* 10761 252
* 253 1
* 5 5975
= 15842 15843
spec 85 127 10757
spec 15844 252 15845
* 8282 252
* 7955 395
= 15848 10628
= 5975 8969
spec 66 127 2509
spec 15850 1 15851
refl 15847
law 15853
subst 15849 8282 10761 15852 15854
= 1 15848
* 5839 1
* 395 59
= 15857 15858
all 15859
spec 86 127 2509
spec 15860 1 15861
spec 10774 252 15862
subst 15856 15847 15838 15863 15854
subst 15840 15847 15841 15855 15864
subst 15840 15841 15195 15846 15865
* 127 5975
* 252 5839
= 15868 5975
refl 15867
law 15870
subst 15869 5975 8969 15831 15871
* 15211 1
* 252 15828
= 15873 15874
spec 15860 252 15861
spec 15875 1 15876
subst 15837 15867 15838 15872 15877
subst 15837 15838 15195 15866 15878
refl 15821
law 15880
subst 15836 15820 15195 15879 15881
subst 15824 15825 15322 15834 15882
* 15318 1
+ 15873 15828
= 15884 15885
* 15476 1
* 15249 1
+ 15888 59
= 15887 15889
all 15890
spec 80 15194 2509
spec 15891 252 15892
spec 15886 1 15893
subst 15819 15821 15322 15883 15894
refl 15816
law 15896
subst 15818 15811 15322 15895 15897
+ 1 15813
= 15814 15899
refl 15812
law 15901
subst 15900 55 1 9553 15902
subst 15815 15816 15323 15898 15903
* 15319 1
+ 55 15884
= 15905 15906
spec 4140 15315 4141
spec 15907 1 15908
subst 15810 15812 15323 15904 15909
= 15186 64
subst 15911 14165 15316 15553 15189
subst 15807 15808 15323 15910 15912
refl 15804
law 15914
subst 15806 14939 15323 15913 15915
+ 1 15186
= 15192 15917
= 15183 1
= 15183 3243
= 15182 1
= 15182 70
refl 15176
law 15923
subst 15922 14165 15316 15553 15924
subst 15921 15349 15206 15393 15925
refl 15177
law 15927
subst 15920 15176 15206 15926 15928
subst 15919 15234 15199 15271 15929
+ 15177 14939
refl 15931
law 15932
subst 15918 15177 15199 15930 15933
subst 15193 15804 15569 15916 15934
subst 15193 15569 15202 15803 15935
subst 15193 15202 15170 15568 15936
subst 15185 14939 17 15191 15937
subst 15175 15177 395 15181 15938
mp 15171 15172 15939
intro 15940
mp 15168 2509 15941
intro 15942
gen 15943
mp 15162 2509 15944
intro 15945
dne 15946
mp 15159 2509 15947
intro 15948
gen 15949
mp 667 15154 15950
intro 15951
dne 15952
mp 1041 15148 15953
intro 15954
intro 15955
intro 15956
gen 15957
gen 15958
gen 15959
gen 15960
gen 15961
mp 1051 15141 15962
intro 15963
* 422 1734
+ 112 15965
= 15966 1
* 1 355
* 1 8152
* 112 112
* 17 15970
* 1 15971
+ 17 8152
+ 5 15973
+ 15972 15974
+ 15969 15975
+ 15968 15976
+ 64 15977
* 5 1734
+ 15979 112
* 15980 420
+ 15981 17
= 1 15982
= 15982 1
+ 15972 15973
+ 15969 15985
+ 15968 15986
+ 64 15987
+ 15988 5
* 5 12521
* 5 9554
* 127 127
* 112 15992
* 5 15993
+ 112 9554
+ 15994 15995
+ 15991 15996
+ 15990 15997
+ 1307 15998
+ 15999 17
= 16000 1
+ 15987 5
+ 64 16002
+ 15998 17
+ 1307 16004
= 16005 8151
= 16004 1
+ 15986 5
+ 15968 16008
+ 15997 17
+ 15990 16010
+ 15990 1
= 16011 16012
= 16010 1
+ 15985 5
+ 15969 16015
+ 15996 17
+ 15991 16017
+ 15991 1
= 16018 16019
= 16017 1
+ 15973 5
+ 15972 16022
+ 15995 17
+ 15994 16024
+ 15994 1
= 16025 16026
= 16024 1
+ 5 8152
+ 17 16029
+ 112 25
+ 17 113
= 16031 16032
spec 10880 5 10881
spec 16033 8152 16034
+ 8152 5
+ 17 16036
+ 9554 17
+ 112 16038
= 16039 113
+ 9554 1
+ 1 9554
= 16041 16042
spec 15 8152 2509
spec 16043 5 16044
refl 16037
law 16046
subst 16040 16036 16029 16045 16047
+ 15995 1
+ 112 16041
= 16049 16050
spec 10897 8152 10898
spec 16051 5 16052
subst 16028 16037 16030 16048 16053
subst 16028 16030 15974 16035 16054
refl 16023
law 16056
subst 16027 16022 15974 16055 16057
+ 15996 1
+ 15994 16049
= 16059 16060
* 252 252
* 127 16062
* 17 16063
+ 16064 5
+ 16065 1
+ 16064 8
= 16066 16067
all 16068
spec 23 15972 2509
spec 16069 15973 16070
spec 16061 5 16071
subst 16021 16023 15975 16058 16072
refl 16016
law 16074
subst 16020 16015 15975 16073 16075
+ 15997 1
+ 15991 16059
= 16077 16078
* 17 15194
+ 16080 5
+ 16081 1
+ 16080 8
= 16082 16083
all 16084
spec 23 15969 2509
spec 16085 15985 16086
spec 16079 5 16087
subst 16014 16016 15976 16076 16088
refl 16009
law 16090
subst 16013 16008 15976 16089 16091
+ 15998 1
+ 15990 16077
= 16093 16094
* 17 1219
+ 16096 5
+ 16097 1
+ 16096 8
= 16098 16099
all 16100
spec 23 15968 2509
spec 16101 15986 16102
spec 16095 5 16103
subst 16007 16009 15977 16092 16104
refl 16003
law 16106
subst 16006 16002 15977 16105 16107
+ 15999 1
+ 1307 16093
= 16109 16110
+ 16036 1
+ 8152 8
= 16112 16113
all 16114
spec 23 64 2509
spec 16115 15987 16116
spec 16111 5 16117
subst 16001 16003 15978 16108 16118
= 15982 42
= 15981 1
+ 15969 17
+ 64 16122
* 16123 10823
+ 15991 112
+ 1307 16125
* 16126 10872
= 16127 1
+ 64 15968
+ 16129 15986
+ 1307 15990
+ 16131 1
+ 1307 16012
= 16132 16133
spec 16115 15968 16116
spec 16134 15986 16135
* 64 10823
* 16122 10823
+ 16137 16138
* 1307 10872
* 16125 10872
+ 16140 16141
= 16142 1
+ 16129 16138
+ 16131 16141
= 16145 16132
= 16141 1
+ 15969 15972
+ 16148 15973
+ 15991 15994
+ 16150 1
+ 15991 16026
= 16151 16152
spec 16085 15972 16086
spec 16153 15973 16154
* 15969 10823
* 17 10823
+ 16156 16157
* 15991 10872
* 112 10872
+ 16159 16160
= 16161 1
+ 16148 16157
+ 16150 16160
= 16164 16151
= 16160 1
+ 8262 8152
+ 8264 9554
= 16168 16042
refl 16167
law 16170
subst 16169 8262 17 8273 16171
spec 8280 112 8287
subst 16166 16167 15973 16172 16173
refl 16163
law 16175
subst 16165 16157 15973 16174 16176
+ 1 16160
= 16161 16178
= 16159 1
* 15969 51
* 15969 112
+ 16181 16182
* 15991 51
* 15991 127
+ 16184 16185
= 16186 1
+ 15969 16182
+ 15991 16185
= 16189 16019
= 16185 1
* 8152 112
* 1 16192
* 9554 127
* 5 16194
= 16195 59
* 9554 1
* 112 8282
= 16197 16198
all 10771
spec 86 17 2509
spec 16200 112 16201
spec 16199 112 16202
refl 16193
law 16204
subst 16196 16192 15971 16203 16205
* 15991 1
* 5 16197
= 16207 16208
spec 85 8152 10757
spec 16209 112 16210
subst 16191 16193 15972 16206 16211
refl 16188
law 16213
subst 16190 16182 15972 16212 16214
+ 1 16185
= 16186 16216
spec 53 15969 2509
refl 16183
law 16219
subst 16217 16181 15969 16218 16220
subst 16187 16188 16148 16215 16221
* 15991 304
+ 16184 16207
= 16223 16224
* 16080 8
* 16080 5
* 16080 1
+ 16227 16228
= 16226 16229
all 16230
spec 74 15969 2509
spec 16231 51 16232
spec 16225 112 16233
subst 16180 16183 16148 16222 16234
refl 16158
law 16236
subst 16179 16156 16148 16235 16237
subst 16162 16163 16149 16177 16238
* 16125 1
+ 16207 882
= 16240 16241
* 16081 1
+ 16228 59
= 16243 16244
all 16245
spec 80 15969 2509
spec 16246 17 16247
spec 16242 10823 16248
subst 16147 16158 16149 16239 16249
subst 16147 16149 15986 16155 16250
refl 16144
law 16252
subst 16146 16138 15986 16251 16253
+ 1 16141
= 16142 16255
= 16140 1
* 64 51
* 64 112
+ 16258 16259
* 1307 51
* 1307 127
+ 16261 16262
= 16263 1
+ 64 16259
+ 1307 16262
= 16266 8151
* 1307 1
* 5 70
= 16268 16269
spec 85 5 10757
spec 16270 112 16271
refl 16265
law 16273
subst 16267 16259 15968 16272 16274
+ 1 16262
= 16263 16276
spec 53 64 2509
refl 16260
law 16279
subst 16277 16258 64 16278 16280
subst 16264 16265 16129 16275 16281
* 1307 304
+ 16261 16268
= 16283 16284
* 8152 8
* 8152 5
* 8152 1
+ 16287 16288
= 16286 16289
all 16290
spec 74 64 2509
spec 16291 51 16292
spec 16285 112 16293
subst 16257 16260 16129 16282 16294
refl 16139
law 16296
subst 16256 16137 16129 16295 16297
subst 16143 16144 16130 16254 16298
* 16126 1
+ 16268 16240
= 16300 16301
* 16036 1
+ 16288 59
= 16303 16304
all 16305
spec 80 64 2509
spec 16306 16122 16307
spec 16302 10823 16308
subst 16128 16139 16130 16299 16309
subst 16128 16130 15988 16136 16310
* 16123 329
* 16126 420
= 16313 16300
spec 15746 51 15747
= 1 10884
= 10884 1
= 15531 193
add0 112
law 16319
refl 10852
law 16321
subst 16318 10575 112 16320 16322
addS 112 0
law 16324
subst 16317 10852 329 16323 16325
refl 10849
law 16327
subst 16316 10849 329 16326 16328
subst 8135 10849 10823 16315 16329
refl 16312
law 16331
subst 16314 329 10823 16330 16332
* 1 420
= 15981 16334
= 15980 1
+ 64 15969
+ 16337 17
+ 1307 15991
+ 16339 1
+ 1307 16019
= 16340 16341
spec 16115 15969 16116
spec 16342 17 16343
= 15980 8258
= 15979 1
* 1 16029
* 5 25
+ 1307 59
= 16348 16349
spec 73 5 15411
spec 16350 8152 16351
= 15979 59
= 1734 1
= 1734 42
spec 10762 17 10763
refl 1020
law 16357
subst 16355 934 8152 16356 16358
subst 16354 16036 16029 16045 16359
refl 1023
law 16361
subst 16353 1020 16029 16360 16362
subst 16346 16347 16337 16352 16363
refl 1024
law 16365
subst 16345 1023 16337 16364 16366
subst 16336 16338 16123 16344 16367
refl 1025
law 16369
subst 16335 1024 16123 16368 16370
subst 16121 16312 16124 16333 16371
subst 16121 16124 15988 16311 16372
refl 1026
law 16374
subst 16120 1025 15988 16373 16375
subst 15984 15989 15978 16119 16376
subst 15983 1026 15978 16377 16375
+ 15972 16029
+ 15969 16379
+ 15968 16380
+ 64 16381
+ 17 16382
+ 17 9554
+ 15994 16384
+ 15991 16385
+ 15990 16386
+ 1307 16387
+ 112 16388
= 16389 1
+ 17 16381
+ 64 16391
+ 112 16387
+ 1307 16393
= 16394 8151
= 16393 1
+ 17 16380
+ 15968 16397
+ 112 16386
+ 15990 16399
= 16400 16012
= 16399 1
+ 17 16379
+ 15969 16403
+ 112 16385
+ 15991 16405
= 16406 16019
= 16405 1
+ 15972 16030
+ 112 16384
+ 15994 16410
= 16411 16026
refl 16409
law 16413
subst 16412 16030 15974 16035 16414
+ 112 16026
+ 15994 113
= 16416 16417
spec 10880 15972 10881
spec 16418 16029 16419
subst 16408 16409 15975 16415 16420
refl 16404
law 16422
subst 16407 16403 15975 16421 16423
+ 112 16019
+ 15991 113
= 16425 16426
spec 10880 15969 10881
spec 16427 16379 16428
subst 16402 16404 15976 16424 16429
refl 16398
law 16431
subst 16401 16397 15976 16430 16432
+ 112 16012
+ 15990 113
= 16434 16435
spec 10880 15968 10881
spec 16436 16380 16437
subst 16396 16398 15977 16433 16438
refl 16392
law 16440
subst 16395 16391 15977 16439 16441
+ 112 8151
+ 1307 113
= 16443 16444
spec 10880 64 10881
spec 16445 16381 16446
subst 16390 16392 15978 16442 16447
= 15966 113
= 15965 1
+ 1 798
+ 51 16451
* 16452 16029
+ 5 452
+ 51 16454
* 16455 16384
= 16456 1
+ 15968 16148
+ 64 16458
+ 16029 16459
+ 15990 16150
+ 1307 16461
+ 16384 16462
= 16463 1
+ 15972 8152
+ 15969 16465
+ 15968 16466
+ 64 16467
+ 5 16468
+ 15994 9554
+ 15991 16470
+ 15990 16471
+ 1307 16472
+ 17 16473
= 16474 1
+ 5 16467
+ 64 16476
+ 17 16472
+ 1307 16478
= 16479 8151
= 16478 1
+ 5 16466
+ 15968 16482
+ 17 16471
+ 15990 16484
= 16485 16012
= 16484 1
+ 5 16465
+ 15969 16488
+ 17 16470
+ 15991 16490
= 16491 16019
+ 17 16026
+ 15994 25
= 16493 16494
spec 15600 15972 15601
spec 16495 8152 16496
refl 16489
law 16498
subst 16492 16488 16379 16497 16499
+ 17 16019
+ 15991 25
= 16501 16502
spec 15600 15969 15601
spec 16503 16465 16504
subst 16487 16489 16380 16500 16505
refl 16483
law 16507
subst 16486 16482 16380 16506 16508
+ 17 16012
+ 15990 25
= 16510 16511
spec 15600 15968 15601
spec 16512 16466 16513
subst 16481 16483 16381 16509 16514
refl 16477
law 16516
subst 16480 16476 16381 16515 16517
+ 17 8151
+ 1307 25
= 16519 16520
spec 15600 64 15601
spec 16521 16467 16522
subst 16475 16477 16382 16518 16523
+ 8152 16459
+ 5 16525
+ 9554 16462
+ 17 16527
= 16528 25
= 16527 1
+ 8152 16458
+ 64 16531
+ 9554 16461
+ 1307 16533
= 16534 8151
= 16533 1
+ 8152 16148
+ 15968 16537
+ 9554 16150
+ 15990 16539
= 16540 16012
= 16539 1
+ 8152 15972
+ 15969 16543
+ 9554 15994
+ 15991 16545
= 16546 16019
spec 16043 15972 16044
refl 16544
law 16549
subst 16547 16543 16465 16548 16550
+ 9554 16019
+ 15991 16041
= 16552 16553
+ 15194 8
+ 15194 1
+ 5 16556
= 16555 16557
all 16558
spec 34 8152 2509
spec 16559 15969 16560
spec 16554 15972 16561
subst 16542 16544 16466 16551 16562
refl 16538
law 16564
subst 16541 16537 16466 16563 16565
+ 9554 16012
+ 15990 16041
= 16567 16568
spec 16559 15968 16560
spec 16569 16148 16570
subst 16536 16538 16467 16566 16571
refl 16532
law 16573
subst 16535 16531 16467 16572 16574
+ 9554 8151
+ 1307 16041
= 16576 16577
spec 16559 64 16560
spec 16578 16458 16579
subst 16530 16532 16468 16575 16580
refl 16526
law 16582
subst 16529 16525 16468 16581 16583
+ 16384 1
+ 17 16041
= 16585 16586
spec 15267 8152 15268
spec 16587 16459 16588
subst 16464 16526 16469 16584 16589
subst 16464 16469 16382 16524 16590
* 51 16029
* 16451 16029
+ 16592 16593
* 51 16384
* 16454 16384
+ 16595 16596
= 16597 1
+ 16029 16593
+ 16384 16596
= 16600 16585
= 16596 1
+ 15968 15972
+ 16337 16603
+ 15990 15994
+ 16339 16605
= 16606 1
+ 15969 16603
+ 64 16608
+ 15991 16605
+ 1307 16610
= 16611 8151
+ 15991 16012
+ 15990 16019
= 16613 16614
+ 16080 1
+ 5 16616
= 16083 16617
all 16618
spec 34 15969 2509
spec 16619 15968 16620
spec 16615 15972 16621
refl 16609
law 16623
subst 16612 16608 16458 16622 16624
spec 16342 16603 16343
subst 16607 16609 16459 16625 16626
* 798 16029
+ 16347 16628
* 5 16384
* 452 16384
+ 16630 16631
= 16632 1
+ 16337 16628
+ 16339 16631
= 16635 16340
= 16631 1
* 798 5
* 798 8152
+ 16638 16639
* 452 17
* 452 9554
+ 16641 16642
= 16643 1
+ 15968 16639
+ 15990 16642
= 16646 16012
= 16642 1
* 112 8152
* 1 16649
* 127 9554
* 5 16651
= 16652 59
= 16651 1
* 934 112
* 1733 127
= 16656 10761
refl 16655
law 16658
subst 16657 934 8152 16356 16659
= 1 16656
* 1733 1
* 127 882
= 16662 16663
spec 10775 17 10776
spec 16664 112 16665
subst 16661 16655 16649 16666 16659
subst 16654 16655 16192 16660 16667
subst 16654 16192 15971 16203 16668
refl 16650
law 16670
subst 16653 16649 15971 16669 16671
spec 10756 8152 10758
subst 16648 16650 15972 16672 16673
refl 16645
law 16675
subst 16647 16639 15972 16674 16676
+ 1 16642
= 16643 16678
= 16641 1
* 1 148
* 5 146
= 16682 59
spec 10762 5 10763
refl 16681
law 16685
subst 16683 148 355 16684 16686
spec 10756 5 10758
subst 16680 16681 15968 16687 16688
refl 16640
law 16690
subst 16679 16638 15968 16689 16691
subst 16644 16645 16603 16677 16692
* 452 25
+ 16641 10754
= 16694 16695
* 12097 8
* 12097 5
* 12097 1
+ 16698 16699
= 16697 16700
all 16701
spec 74 798 2509
spec 16702 5 16703
spec 16696 8152 16704
subst 16637 16640 16603 16693 16705
refl 16634
law 16707
subst 16636 16628 16603 16706 16708
+ 1 16631
= 16632 16710
refl 16629
law 16712
subst 16711 16347 16337 16352 16713
subst 16633 16634 16604 16709 16714
* 16454 1
+ 59 10754
= 16716 16717
spec 79 798 15437
spec 16718 16029 16719
subst 16602 16629 16604 16715 16720
subst 16602 16604 16459 16627 16721
refl 16599
law 16723
subst 16601 16593 16459 16722 16724
+ 1 16596
= 16597 16726
= 16595 1
* 51 8152
+ 218 16729
* 51 9554
+ 4279 16731
= 16732 1
+ 5 16729
+ 17 16731
= 16735 25
spec 56 8152 2509
refl 16734
law 16738
subst 16736 16729 8152 16737 16739
+ 1 16731
= 16732 16741
spec 56 5 2509
refl 16730
law 16744
subst 16742 218 5 16743 16745
subst 16733 16734 16029 16740 16746
* 51 25
+ 4279 55
= 16748 16749
* 51 8
+ 218 55
= 16751 16752
all 16753
spec 74 51 2509
spec 16754 5 16755
spec 16750 8152 16756
subst 16728 16730 16029 16747 16757
refl 16594
law 16759
subst 16727 16592 16029 16758 16760
subst 16598 16599 16460 16725 16761
* 16455 1
+ 55 16716
= 16763 16764
spec 4140 16451 4141
spec 16765 16029 16766
subst 16457 16594 16460 16762 16767
subst 16457 16460 16382 16591 16768
* 16452 1020
* 16455 1734
= 16771 16763
refl 16770
law 16773
subst 16772 1020 16029 16360 16774
* 1 1734
= 15965 16776
= 422 1
+ 16451 51
+ 16454 51
= 16780 1
+ 51 798
+ 1 16782
+ 5 304
= 16784 2670
spec 34 1 2509
spec 33 51 16786
spec 16785 798 16787
+ 798 51
+ 1 16789
+ 452 51
+ 5 16791
= 16792 8
+ 1 452
= 12092 16794
spec 15 798 2509
spec 16795 51 16796
refl 16790
law 16798
subst 16793 16789 16782 16797 16799
+ 16454 1
+ 5 12092
= 16801 16802
spec 22 798 15309
spec 16803 51 16804
subst 16781 16790 16783 16800 16805
subst 16781 16783 16452 16788 16806
s 16451
= 1 16780
+ 16451 0
s 16810
+ 16454 0
s 16812
= 16813 193
add0 16451
law 16815
refl 16811
law 16817
subst 16814 16810 16451 16816 16818
addS 16451 0
law 16820
subst 16781 16811 16808 16819 16821
refl 16779
law 16823
subst 16809 16779 16808 16822 16824
= 422 193
= 421 1
* 10823 1
* 10872 5
= 16829 1
+ 55 882
+ 218 1743
= 16832 1
+ 1 882
+ 5 1743
= 16835 8
refl 16834
law 16837
subst 16836 882 798 10764 16838
+ 1 1743
= 16832 16840
refl 16831
law 16842
subst 16841 55 1 9553 16843
subst 16833 16834 16451 16839 16844
* 10872 1
+ 55 8282
= 16846 16847
spec 4140 112 4141
spec 16848 1 16849
subst 16830 16831 16451 16845 16850
= 421 64
refl 616
law 16853
subst 16852 329 10823 16330 16854
subst 16827 16828 16451 16851 16855
refl 1019
law 16857
subst 16826 616 16451 16856 16858
subst 16778 16808 16779 16825 16859
subst 16778 16779 16452 16807 16860
refl 1021
law 16862
subst 16777 1019 16452 16861 16863
subst 16450 16770 16453 16775 16864
subst 16450 16453 16382 16769 16865
refl 1022
law 16867
subst 16449 1021 16382 16866 16868
subst 15967 16383 15978 16448 16869
subst 15967 15978 1026 16378 16870
gen 16871
gen 16872
gen 16873
gen 16874
mp 1031 15964 16875
intro 16876
imp 1000 14747
all 16878
imp 16879 89
all 16880
imp 16881 89
imp 204 16882
all 16883
spec 16883 1 2509
spec 92 1 2509
mp 92 16885 16886
intro 16887
imp 628 14747
all 16889
imp 16890 89
all 16891
imp 16892 89
imp 292 16893
imp 16883 16894
all 16895
= 7 0
imp 16897 89
all 16898
imp 16899 89
imp 16900 1009
all 16901
imp 16902 89
all 16903
imp 16904 89
imp 97 16905
ind 16883
s 8797
* 16908 1
* 238 0
s 16910
= 16909 16911
imp 16912 89
all 16913
imp 16914 89
imp 16900 16915
all 16916
spec 16903 0 2509
spec 181 1 2509
imp 97 186
imp 236 16920
imp 108 3641
imp 1592 16922
all 16923
spec 125 193 2509
spec 16924 0 16925
spec 16921 1 16926
mp 16900 16927 2509
mp 97 16928 4488
mp 180 16919 16929
intro 16930
dne 16931
intro 16932
gen 16933
mp 16917 16918 16934
intro 16935
intro 16936
mp 16906 16907 16937
spec 14689 5 14690
mp 102 16939 14692
mp 292 16940 2509
mp 204 2509 16941
* 14196 17
s 16943
= 14757 16944
imp 16945 89
all 16946
imp 16947 89
imp 9133 16948
all 16949
imp 16950 89
all 16951
imp 16952 89
* 961 5
= 16954 14940
imp 16955 89
all 16956
imp 16957 89
imp 16958 89
all 16959
* 1071 5
= 16961 14952
imp 16962 89
all 16963
imp 16964 89
imp 16965 89
all 16966
imp 16967 89
imp 1765 16968
imp 6432 16969
imp 14194 16970
imp 1497 16971
imp 2230 14240
imp 308 16973
all 16974
* 1148 5
s 14978
= 16976 16977
imp 16978 89
all 16979
imp 16980 89
imp 16981 89
all 16982
imp 16983 89
imp 292 16984
imp 6019 16985
imp 16975 16986
imp 2132 16987
all 16988
= 59 400
imp 16990 89
all 16991
imp 16992 89
imp 562 16993
imp 308 16994
all 16995
* 1180 5
* 13486 1
s 16998
= 16997 16999
imp 17000 89
all 17001
imp 17002 89
imp 17003 89
all 17004
imp 17005 89
imp 292 17006
imp 956 17007
imp 16996 17008
imp 2058 17009
all 17010
all 17011
spec 977 112 2509
spec 17012 17 17013
spec 16989 17 17014
spec 16972 5 17015
mp 945 17016 2509
mp 952 17017 2509
mp 6763 17018 6798
mp 1201 17019 2509
* 15081 17
s 17021
= 15109 17022
imp 17023 89
all 17024
imp 17025 89
imp 9148 17026
all 17027
imp 17028 89
all 17029
imp 17030 89
= 7 748
imp 17032 89
all 17033
imp 17034 89
* 14440 1
* 14471 17
s 17037
= 17036 17038
imp 17039 89
all 17040
imp 17041 89
imp 17035 17042
all 17043
imp 17044 89
all 17045
imp 17046 89
* 127 17022
+ 17048 17
* 15081 17049
s 17050
= 15109 17051
imp 17052 89
all 17053
imp 17054 89
imp 9148 17055
all 17056
* 17 14940
+ 17058 1
spec 17045 17059 2509
* 1180 1
= 17061 5
imp 17062 89
all 17063
imp 17064 89
s 15186
* 14811 17066
* 112 17066
+ 17068 5
* 14196 17069
s 17070
= 1 17051
* 15081 1
s 17073
* 127 17074
+ 17075 1
* 15081 17076
s 17077
* 15083 17074
= 17078 17079
* 14471 1
s 17081
* 5 17082
+ 17083 1
* 14471 17084
s 17085
* 14471 5
s 17087
* 17088 17082
= 17086 17089
all 17090
spec 988 14196 2509
spec 17091 112 17092
spec 17080 5 17093
refl 17071
law 17095
subst 17072 17071 17067 17094 17096
imp 3155 89
* 15083 17022
= 15109 17099
imp 17100 89
all 17101
imp 17102 89
* 14471 252
s 17104
= 17061 17105
imp 17106 89
all 17107
imp 17108 89
* 17105 5
= 17061 17110
imp 17111 89
all 17112
imp 17113 89
imp 17109 17114
= 15033 17
imp 17116 89
all 17117
imp 17118 89
= 15033 69
imp 17120 89
all 17121
imp 17122 89
imp 17119 17123
all 17124
* 193 395
s 17126
spec 893 17127 2509
spec 17125 14811 17128
spec 17115 17066 17129
= 17036 17105
imp 17131 89
all 17132
imp 17133 89
imp 1976 17134
spec 17135 1 2509
spec 210 1 2509
spec 209 127 17137
spec 896 1 2509
spec 895 127 17139
mp 9148 17140 2509
mp 1566 17138 17141
mp 17098 17142 2509
mp 1742 17136 17143
mp 15113 17130 17144
mp 17103 2509 17145
intro 17146
* 14471 112
s 17148
* 17105 17149
= 17036 17150
imp 17151 89
all 17152
imp 17153 89
subst 3790 1 127 2509 3860
* 748 400
s 17156
* 17157 1
= 17158 5
imp 17159 89
all 17160
imp 17161 89
* 17066 14811
= 1 17099
* 15083 1
* 1 15083
= 17165 17166
spec 66 14811 2509
spec 17167 17066 17168
refl 17067
law 17170
subst 17164 17067 17163 17169 17171
* 13456 1
= 17173 17022
imp 17174 89
all 17175
imp 17176 89
= 17158 17149
imp 17178 89
all 17179
imp 17180 89
* 17149 5
= 17158 17182
imp 17183 89
all 17184
imp 17185 89
imp 17181 17186
* 1941 511
s 17188
* 17189 1
= 17190 17
imp 17191 89
all 17192
imp 17193 89
= 17190 69
imp 17195 89
all 17196
imp 17197 89
imp 17194 17198
all 17199
spec 893 13427 2509
spec 17200 17066 17201
spec 17187 14811 17202
* 13427 17
= 17204 17066
spec 17175 17 2509
mp 17205 17206 2509
intro 17207
mp 17177 17203 17208
subst 17162 17163 17067 17172 17209
subst 17154 127 1 17155 17210
mp 17103 2509 17211
intro 17212
mp 17098 17147 17213
intro 17214
dne 17215
subst 17065 17067 17071 17097 17216
intro 17217
gen 17218
mp 17057 17060 17219
intro 17220
mp 17047 2509 17221
intro 17222
gen 17223
mp 16957 2509 17224
intro 17225
dne 17226
mp 17031 2509 17227
intro 17228
gen 17229
mp 16960 17020 17230
intro 17231
dne 17232
mp 16953 2509 17233
intro 17234
gen 17235
mp 16881 16942 17236
intro 17237
dne 17238
intro 17239
intro 17240
gen 17241
mp 16896 16938 17242
mp 16884 16888 17243
intro 17244
intro 17245
gen 17246
gen 17247
mp 1018 16877 17248
intro 17249
s 148
* 17 17251
+ 17252 5
* 112 17253
s 17254
= 17255 1
* 17 17
* 5 17257
* 1 17258
+ 8611 1307
+ 17259 17260
+ 51 17261
s 934
* 17263 17251
= 1 17264
= 17264 1
+ 51 1307
+ 51 8611
* 17267 17268
+ 51 8152
+ 51 355
* 17270 17271
= 17272 1
+ 17259 1307
+ 17268 17274
* 5 15971
+ 17276 8152
+ 17271 17277
= 17278 1
+ 8611 17274
+ 51 17280
+ 355 17277
+ 51 17282
= 17283 304
+ 17276 1
+ 355 17285
+ 355 1
+ 17276 17287
= 17286 17288
+ 12521 8
+ 12521 1
+ 5 17291
= 17290 17292
all 17293
spec 34 8611 2509
spec 17294 17259 17295
spec 17289 1307 17296
refl 17281
law 17298
subst 17284 17280 17261 17297 17299
+ 17271 1
+ 51 17287
= 17301 17302
spec 2672 8611 2673
spec 17303 17274 17304
subst 17279 17281 17262 17300 17305
* 51 17268
* 1307 17268
+ 17307 17308
* 51 17271
* 8152 17271
+ 17310 17311
= 17312 1
+ 17268 17308
+ 17271 17311
= 17315 17301
= 17311 1
+ 1307 17259
spec 8155 17259 8156
* 1307 8611
+ 16261 17320
* 8152 51
* 8152 355
+ 17322 17323
= 17324 1
+ 1307 17320
+ 8152 17323
= 17327 8153
= 17323 1
* 1 17257
* 5 17330
* 5 15970
* 17 17332
= 17333 1
* 64 17257
spec 16270 17257 16271
* 59 17257
* 69 15970
* 1 15970
= 17338 17339
= 70 8611
spec 66 5 2509
spec 17341 1 17342
refl 17337
law 17344
subst 17340 59 64 17343 17345
= 1 17338
* 148 1
* 112 59
= 17348 17349
all 17350
spec 86 5 2509
spec 17351 1 17352
spec 84 17257 17353
subst 17347 17337 17331 17354 17345
subst 17334 17337 17335 17346 17355
subst 17334 17335 17259 17336 17356
* 17 8611
* 5 17358
* 112 355
* 17 17360
= 17361 70
= 17360 1
* 8611 17
* 355 1
* 5 882
= 17365 17366
spec 85 17 10757
spec 17367 17 17368
* 70 17
* 148 112
= 17371 798
spec 8144 1 8145
refl 17370
law 17374
subst 17372 70 8611 17373 17375
= 1 17371
spec 16200 1 16201
spec 17350 17 17378
subst 17377 17370 17358 17379 17375
subst 17363 17370 17364 17376 17380
subst 17363 17364 17330 17369 17381
refl 17359
law 17383
subst 17362 17358 17330 17382 17384
* 17 882
= 16288 17386
spec 17351 17 17352
spec 17387 8611 17388
subst 17329 17359 17331 17385 17389
subst 17329 17331 17259 17357 17390
refl 17326
law 17392
subst 17328 17320 17259 17391 17393
+ 1 17323
= 17324 17395
spec 53 1307 2509
refl 17321
law 17398
subst 17396 16261 1307 17397 17399
subst 17325 17326 17318 17394 17400
* 8152 304
+ 17322 16288
= 17402 17403
* 9554 8
* 9554 5
+ 17406 16197
= 17405 17407
all 17408
spec 74 1307 2509
spec 17409 51 17410
spec 17404 8611 17411
subst 17317 17321 17318 17401 17412
subst 17317 17318 17274 17319 17413
refl 17314
law 17415
subst 17316 17308 17274 17414 17416
+ 1 17311
= 17312 17418
= 17310 1
* 51 8611
+ 4119 17421
* 51 355
+ 4119 17423
= 17424 1
+ 51 17421
+ 51 17423
= 17427 304
spec 56 8611 2509
refl 17426
law 17430
subst 17428 17421 8611 17429 17431
+ 1 17423
= 17424 17433
refl 17422
law 17435
subst 17434 4119 51 4124 17436
subst 17425 17426 17268 17432 17437
* 51 304
+ 4119 55
= 17439 17440
spec 16754 51 16755
spec 17441 8611 17442
subst 17420 17422 17268 17438 17443
refl 17309
law 17445
subst 17419 17307 17268 17444 17446
subst 17313 17314 17275 17417 17447
* 17270 1
+ 55 16288
= 17449 17450
spec 4140 1307 4141
spec 17451 17268 17452
subst 17273 17309 17275 17448 17453
subst 17273 17275 17262 17306 17454
* 17267 979
* 17270 17251
= 17457 17449
= 17251 1
+ 8611 51
+ 1 355
= 17287 17461
spec 15 8611 2509
spec 17462 51 17463
s 8611
+ 355 51
= 1 17466
= 17466 1
+ 8611 0
s 17469
+ 355 0
s 17471
= 17472 193
add0 8611
law 17474
refl 17470
law 17476
subst 17473 17469 8611 17475 17477
addS 8611 0
law 17479
subst 17468 17470 17465 17478 17480
refl 17460
law 17482
subst 17467 17460 17465 17481 17483
= 17251 193
refl 979
law 17486
subst 17485 70 8611 17373 17487
subst 17459 17465 17460 17484 17488
subst 17459 17460 17268 17464 17489
refl 17456
law 17491
subst 17458 979 17268 17490 17492
* 1 17251
= 17264 17494
= 17263 1
+ 1307 51
spec 8155 51 8156
s 1307
+ 8152 51
= 1 17500
= 17500 1
+ 1307 0
s 17503
+ 8152 0
s 17505
= 17506 193
add0 1307
law 17508
refl 17504
law 17510
subst 17507 17503 1307 17509 17511
addS 1307 0
law 17513
subst 17502 17504 17499 17512 17514
refl 17497
law 17516
subst 17501 17497 17499 17515 17517
= 17263 193
refl 984
law 17520
subst 17519 69 1307 8146 17521
subst 17496 17499 17497 17518 17522
subst 17496 17497 17267 17498 17523
refl 985
law 17525
subst 17495 984 17267 17524 17526
subst 17266 17456 17269 17493 17527
subst 17266 17269 17262 17455 17528
subst 17265 985 17262 17529 17526
+ 17261 51
+ 355 8152
+ 17276 17532
+ 17533 51
= 17534 1
+ 51 17260
+ 17259 17536
+ 17276 304
+ 51 17285
= 17538 17539
* 17 15993
+ 17541 8
+ 17541 1
+ 5 17543
= 17542 17544
all 17545
spec 34 17259 2509
spec 17546 51 17547
spec 17540 17260 17548
+ 17260 51
+ 17259 17550
+ 17532 51
+ 17276 17552
= 17553 17285
= 17552 1
+ 8611 17267
+ 355 304
= 17557 17302
spec 17294 51 17295
spec 17558 1307 17559
+ 8611 17497
+ 355 17500
= 17562 17287
refl 17561
law 17564
subst 17563 17497 17267 17498 17565
+ 17532 1
+ 355 8153
= 17567 17568
+ 12521 5
+ 17570 1
= 17571 17290
all 17572
spec 23 8611 2509
spec 17573 1307 17574
spec 17569 51 17575
subst 17555 17561 17556 17566 17576
subst 17555 17556 17536 17560 17577
refl 17551
law 17579
subst 17554 17550 17536 17578 17580
+ 17533 1
+ 17276 17567
= 17582 17583
+ 17541 5
+ 17585 1
= 17586 17542
all 17587
spec 23 17259 2509
spec 17588 17260 17589
spec 17584 51 17590
subst 17535 17551 17537 17581 17591
subst 17535 17537 17262 17549 17592
s 17261
= 1 17534
+ 17261 0
s 17596
+ 17533 0
s 17598
= 17599 193
add0 17261
law 17601
refl 17597
law 17603
subst 17600 17596 17261 17602 17604
addS 17261 0
law 17606
subst 17535 17597 17594 17605 17607
refl 17531
law 17609
subst 17595 17531 17594 17608 17610
= 17255 193
= 17254 1
* 1 1307
+ 17614 5
+ 1 17615
* 17 17616
* 5 8152
+ 17618 17
+ 5 17619
* 112 17620
= 17621 1
* 17 17615
+ 70 17623
* 112 17619
+ 148 17625
= 17626 1
+ 8611 17623
+ 355 17625
= 17629 17287
= 17625 1
* 17 17614
+ 17632 69
* 112 17618
+ 17634 934
= 17635 1
+ 17259 69
+ 17276 934
= 17638 17285
refl 17637
law 17640
subst 17639 69 1307 8146 17641
= 17635 8271
= 17634 1
* 17 1307
* 1 17645
* 5 16649
= 17647 59
= 16649 1
* 1307 17
spec 17387 17 17388
* 69 17
= 16655 798
refl 17652
law 17654
subst 17653 69 1307 8146 17655
= 1 16655
* 934 1
* 112 70
= 17658 17659
spec 16200 5 16201
spec 17660 17 17661
subst 17657 17652 17645 17662 17655
subst 17649 17652 17650 17656 17663
subst 17649 17650 17258 17651 17664
refl 17646
law 17666
subst 17648 17645 17258 17665 17667
* 8611 1307
spec 17367 1307 17368
* 70 1307
* 148 8152
= 17672 15969
refl 17671
law 17674
subst 17673 70 8611 17373 17675
= 1 17672
spec 17350 1307 17378
subst 17677 17671 17632 17678 17675
subst 17644 17671 17669 17676 17679
subst 17644 17669 17646 17670 17680
subst 17644 17646 17259 17668 17681
refl 17633
law 17683
subst 17643 17632 17259 17682 17684
subst 17636 17637 17274 17642 17685
+ 17618 1
* 112 17687
+ 17634 882
= 17688 17689
spec 8285 17614 8286
spec 17690 5 17691
subst 17631 17633 17274 17686 17692
refl 17628
law 17694
subst 17630 17623 17274 17693 17695
+ 1 17625
= 17626 17697
refl 17624
law 17699
subst 17698 70 8611 17373 17700
subst 17627 17628 17280 17696 17701
spec 8285 1 8286
spec 15374 17615 17703
subst 17622 17624 17280 17702 17704
subst 17622 17280 17261 17297 17705
= 17254 882
= 17253 1
+ 17615 1
+ 17619 5
= 17710 1
+ 17614 13
+ 17618 8
+ 5 17687
= 17713 17714
* 17 9554
+ 17716 8
+ 17716 1
+ 5 17718
= 17717 17719
all 17720
spec 34 17614 2509
spec 17721 1 17722
spec 17715 5 17723
+ 17614 8
+ 17618 18
= 17726 17687
refl 17725
law 17728
subst 17727 8 13 15558 17729
+ 17619 1
+ 17618 25
= 17731 17732
+ 17716 5
+ 17734 1
= 17735 17717
all 17736
spec 23 17614 2509
spec 17737 5 17738
spec 17733 1 17739
subst 17711 17725 17712 17730 17740
subst 17711 17712 17616 17724 17741
= 17253 13
= 17252 1
* 5 17268
* 17 17271
= 17746 1
+ 5 17614
spec 4545 17614 4546
* 5 8611
+ 15359 17750
* 17 355
+ 8262 17752
= 17753 1
+ 5 17750
+ 17 17752
= 17756 25
= 17752 1
* 64 17
spec 16270 17 16271
* 59 17
* 69 112
= 17762 798
refl 17761
law 17764
subst 17763 59 64 17343 17765
= 1 17762
spec 84 17 17353
subst 17767 17761 17750 17768 17765
subst 17758 17761 17759 17766 17769
subst 17758 17759 17614 17760 17770
refl 17755
law 17772
subst 17757 17750 17614 17771 17773
+ 1 17752
= 17753 17775
refl 17751
law 17777
subst 17776 15359 5 10543 17778
subst 17754 17755 17748 17774 17779
spec 15390 8611 15391
subst 17747 17751 17748 17780 17781
subst 17747 17748 17615 17749 17782
= 17252 70
refl 980
law 17785
subst 17784 979 17268 17490 17786
subst 17744 17745 17615 17783 17787
refl 981
law 17789
subst 17743 980 17615 17788 17790
subst 17708 17709 17616 17742 17791
refl 982
law 17793
subst 17707 981 17616 17792 17794
subst 17613 17617 17261 17706 17795
refl 983
law 17797
subst 17612 982 17261 17796 17798
subst 17256 17594 17531 17611 17799
subst 17256 17531 17262 17593 17800
subst 17256 17262 985 17530 17801
gen 17802
gen 17803
gen 17804
mp 989 17250 17805
intro 17806
* 12781 5
* 13427 1
s 17809
= 17808 17810
imp 17811 89
all 17812
imp 17813 89
imp 17814 89
all 17815
imp 17816 89
= 58 252
imp 17818 89
all 17819
spec 14193 193 2509
spec 483 1 2509
mp 483 17821 17822
imp 1117 186
imp 8219 17824
spec 16924 17 16925
spec 17825 112 17826
+ 193 5
= 17828 17
spec 998 5 2509
+ 6 17
= 17831 1
+ 51 13
+ 168 5
= 1 17834
= 17834 1
+ 8254 5
= 17837 1
+ 51 18
= 17839 304
refl 2670
law 17841
subst 17840 8 13 15558 17842
+ 8254 1
+ 51 25
= 17844 17845
spec 2672 5 2673
spec 17846 1 17847
subst 17838 2670 17833 17843 17848
= 17834 13
refl 7
law 17851
subst 17850 6 2658 8305 17852
subst 17836 2669 17833 17849 17853
subst 17835 7 17833 17854 17852
+ 304 5
spec 2671 5 2674
= 17831 42
refl 17828
law 17859
subst 17858 193 304 2715 17860
subst 17832 17856 17833 17857 17861
subst 17832 17833 7 17855 17862
subst 17832 7 17 2509 17863
mp 17829 17830 17864
intro 17865
mp 1000 17827 17866
mp 1651 17867 2509
mp 1765 17823 17868
* 14334 5
s 17173
= 17870 17871
imp 17872 89
all 17873
imp 17874 89
imp 17875 89
all 17876
imp 17877 89
* 12781 1
* 12780 12780
* 12780 17880
s 17881
= 17879 17882
imp 17883 89
all 17884
= 304 12780
imp 17886 89
all 17887
imp 17888 89
spec 932 957 2509
= 304 421
imp 17891 89
all 17892
imp 17893 89
imp 308 17894
imp 8749 17895
spec 816 168 2509
spec 17896 252 17897
mp 8745 17898 14918
mp 2132 17899 2509
mp 17889 17890 17900
* 531 400
s 17902
* 17903 5
s 17158
= 17904 17905
imp 17906 89
all 17907
imp 17908 89
imp 17909 89
all 17910
imp 17911 89
* 420 17
* 420 14333
* 17913 17914
+ 17915 5
* 14334 17916
= 17917 17871
imp 17918 89
all 17919
imp 17920 89
* 329 12780
* 6806 17922
+ 17923 1
spec 17910 17924 2509
* 12781 17924
* 13427 17923
s 17927
= 17926 17928
spec 17919 17923 2509
= 17917 1
* 12781 17923
+ 17932 17879
* 14334 17915
+ 17934 17870
= 17935 1
+ 17932 17882
* 14333 14333
* 14333 17938
s 17939
+ 17934 17940
= 17941 1
* 1070 17923
s 17943
+ 17932 17944
* 13340 17915
s 17946
+ 17934 17947
= 17948 1
+ 12781 1070
* 17950 17923
s 17951
+ 14334 13340
* 17953 17915
s 17954
* 1 17915
s 17956
= 17955 17957
= 1 13456
= 13456 1
+ 329 168
* 17961 395
s 17962
+ 420 329
* 17964 309
s 17965
= 17966 1
+ 12780 1070
s 17968
= 1 17953
+ 14334 1
+ 14333 1
s 17972
= 17971 17973
spec 11 12780 2509
spec 17974 1070 17975
refl 17950
law 17977
subst 17970 17950 17969 17976 17978
= 17966 193
* 17964 1
+ 600 616
= 17981 17982
+ 531 5
* 17984 1
* 531 1
+ 17986 59
= 17985 17987
all 17988
spec 80 329 2509
spec 17989 168 17990
spec 17983 395 17991
refl 17963
law 17993
subst 17980 17962 17968 17992 17994
subst 17967 17969 17950 17979 17995
s 10651
= 13456 17997
+ 329 17
s 17999
= 1 17964
addS 329 17
law 18002
refl 17961
law 18004
subst 18001 17961 18000 18003 18005
= 531 193
+ 420 112
= 1 18008
refl 17999
law 18010
subst 18009 17999 127 2509 18011
refl 420
law 18013
subst 18007 127 17999 18012 18014
subst 15527 18000 17961 18006 18015
refl 13427
law 18017
subst 17998 420 17961 18016 18018
subst 17960 17963 17950 17996 18019
subst 17959 13427 17950 18020 18018
refl 17952
law 18022
subst 17958 17950 13427 18021 18023
+ 17932 17943
s 18025
+ 17934 17946
s 18027
= 18028 193
= 1 17954
* 17953 1
* 14334 1
* 13340 1
+ 18032 18033
= 18031 18034
+ 17903 5
* 18036 1
* 17903 1
+ 18038 59
= 18037 18039
all 18040
spec 80 12781 2509
spec 18041 1070 18042
spec 18035 17923 18043
refl 17951
law 18045
subst 18030 17951 18025 18044 18046
refl 18026
law 18048
subst 18029 18025 17951 18047 18049
addS 17932 17943
law 18051
subst 17949 18026 17952 18050 18052
subst 17949 17952 17928 18024 18053
+ 17934 193
= 17941 18055
= 1 17946
= 17946 1
* 168 6806
* 395 17922
* 18059 18060
* 309 17914
* 1 18062
= 18063 17939
* 329 17913
= 1 18065
= 18065 1
* 329 8809
* 329 17
* 420 18069
= 18070 600
refl 18068
law 18072
subst 18071 8809 395 2509 18073
+ 17618 355
+ 1307 18075
+ 5 18076
= 1 18070
= 18070 1
+ 5 1307
* 10823 18080
* 10872 15973
= 18082 1
+ 18080 18075
+ 15973 1
+ 17 8153
= 18085 18086
spec 15267 1307 15268
spec 18087 18075 18088
* 51 18080
* 112 18080
+ 18090 18091
* 51 15973
* 127 15973
+ 18093 18094
= 18095 1
+ 18080 18091
+ 15973 18094
= 18098 18085
= 18094 1
+ 355 17618
+ 1 12521
= 17291 18102
spec 15 355 2509
spec 18103 17618 18104
* 112 1307
+ 148 18106
* 127 8152
+ 146 18108
= 18109 1
+ 355 18106
+ 12521 18108
= 18112 17291
= 18108 1
* 5 934
* 17 1733
= 18116 70
refl 18115
law 18118
subst 18117 934 8152 16356 18119
* 355 17
* 12521 1
* 17 8282
= 18122 18123
spec 17351 112 17352
spec 18124 17 18125
* 148 17
* 146 112
= 18128 798
refl 18127
law 18130
subst 18129 148 355 16684 18131
= 1 18128
* 146 1
* 127 70
= 18134 18135
spec 10775 5 10776
spec 18136 17 18137
subst 18133 18127 18106 18138 18131
subst 18114 18127 18121 18132 18139
subst 18114 18121 18115 18126 18140
subst 18114 18115 17618 18120 18141
refl 18111
law 18143
subst 18113 18106 17618 18142 18144
+ 1 18108
= 18109 18146
refl 18107
law 18148
subst 18147 148 355 16684 18149
subst 18110 18111 18101 18145 18150
* 127 25
+ 146 8282
= 18152 18153
* 252 8
+ 7955 5975
= 18155 18156
all 18157
spec 74 112 2509
spec 18158 5 18159
spec 18154 1307 18160
subst 18100 18107 18101 18151 18161
subst 18100 18101 18075 18105 18162
refl 18097
law 18164
subst 18099 18091 18075 18163 18165
+ 1 18094
= 18095 18167
= 18093 1
* 51 1307
+ 218 18170
+ 4279 16729
= 18172 1
+ 5 18170
+ 17 16729
= 18175 25
spec 56 1307 2509
refl 18174
law 18178
subst 18176 18170 1307 18177 18179
+ 1 16729
= 18172 18181
refl 18171
law 18183
subst 18182 218 5 16743 18184
subst 18173 18174 18080 18180 18185
spec 16750 1307 16756
subst 18169 18171 18080 18186 18187
refl 18092
law 18189
subst 18168 18090 18080 18188 18190
subst 18096 18097 18084 18166 18191
spec 16848 18080 16849
subst 18083 18092 18084 18192 18193
subst 18083 18084 18077 18089 18194
* 10823 8809
* 10872 18069
= 18197 16846
= 18069 1
* 8254 5
* 10823 17
= 18201 1
+ 218 69
+ 4279 934
= 18204 1
+ 5 69
+ 17 934
= 18207 25
refl 18206
law 18209
subst 18208 69 1307 8146 18210
= 18204 8271
refl 18203
law 18213
subst 18212 218 5 16743 18214
subst 18205 18206 18080 18211 18215
= 16828 16831
spec 4140 17 4141
spec 18217 5 18218
subst 18202 18203 18080 18216 18219
= 18069 8611
refl 8809
law 18222
subst 18221 168 8254 10863 18223
subst 18199 18200 18080 18220 18224
refl 18196
law 18226
subst 18198 8809 18080 18225 18227
* 1 18069
= 18070 18229
subst 18230 329 10823 16330 18073
subst 18079 18196 18081 18228 18231
subst 18079 18081 18077 18195 18232
subst 18078 18068 18077 18233 18073
+ 5 355
* 8254 18235
+ 17 12521
* 10823 18237
= 18238 1
+ 1307 17618
+ 18235 18240
+ 8152 17716
+ 18237 18242
= 18243 1
+ 355 18240
+ 5 18245
+ 12521 18242
+ 17 18247
= 18248 25
= 18247 1
+ 1307 18101
+ 12521 17716
+ 8152 18252
= 18253 8153
refl 18251
law 18255
subst 18254 18101 18075 18105 18256
+ 12521 8153
+ 8152 17291
= 18258 18259
+ 1219 8
+ 1219 1
+ 5 18262
= 18261 18263
all 18264
spec 34 355 2509
spec 18265 1307 18266
spec 18260 17618 18267
subst 18250 18251 18076 18257 18268
refl 18246
law 18270
subst 18249 18245 18076 18269 18271
+ 18237 1
+ 17 17291
= 18273 18274
spec 15267 355 15268
spec 18275 18240 18276
subst 18244 18246 18077 18272 18277
* 51 18235
* 17 18235
+ 18279 18280
* 51 18237
* 112 18237
+ 18282 18283
= 18284 1
+ 18235 18280
+ 18237 18283
= 18287 18273
= 18283 1
+ 69 17752
* 112 12521
+ 934 18291
= 18292 1
+ 1307 17752
+ 8152 18291
= 18295 8153
= 18291 1
* 1307 112
spec 17387 112 17388
* 934 127
= 18300 10761
refl 17762
law 18302
subst 18301 69 1307 8146 18303
= 1 18300
spec 17660 112 17661
subst 18305 17762 17752 18306 18303
subst 18297 17762 18298 18304 18307
subst 18297 18298 17618 18299 18308
refl 18294
law 18310
subst 18296 17752 17618 18309 18311
+ 1 18291
= 18292 18313
refl 18290
law 18315
subst 18314 69 1307 8146 18316
subst 18293 18294 18240 18312 18317
* 112 25
+ 934 882
= 18319 18320
spec 8285 5 8286
spec 18321 355 18322
subst 18289 18290 18240 18318 18323
refl 18286
law 18325
subst 18288 18280 18240 18324 18326
+ 1 18283
= 18284 18328
= 18282 1
+ 218 17423
* 51 12521
+ 4279 18332
= 18333 1
+ 5 17423
+ 17 18332
= 18336 25
spec 56 355 2509
refl 18335
law 18339
subst 18337 17423 355 18338 18340
+ 1 18332
= 18333 18342
refl 18331
law 18344
subst 18343 218 5 16743 18345
subst 18334 18335 18235 18341 18346
spec 16750 355 16756
subst 18330 18331 18235 18347 18348
refl 18281
law 18350
subst 18329 18279 18235 18349 18351
subst 18285 18286 18241 18327 18352
spec 18217 18235 18218
subst 18239 18281 18241 18353 18354
subst 18239 18241 18077 18278 18355
* 8254 6806
* 10823 17913
= 18358 16828
= 17913 1
* 10823 5
* 10872 17
= 18362 1
+ 218 148
+ 4279 146
= 18365 1
+ 5 148
+ 17 146
= 18368 25
refl 18367
law 18370
subst 18369 148 355 16684 18371
+ 1 146
= 18365 18373
refl 18364
law 18375
subst 18374 218 5 16743 18376
subst 18366 18367 18235 18372 18377
spec 16848 5 16849
subst 18363 18364 18235 18378 18379
= 17913 8611
refl 6806
law 18382
subst 18381 329 10823 16330 18383
subst 18360 18361 18235 18380 18384
refl 18357
law 18386
subst 18359 6806 18235 18385 18387
* 1 17913
= 18065 18389
refl 18059
law 18391
subst 18390 168 8254 10863 18392
subst 18067 18357 18236 18388 18393
subst 18067 18236 18077 18356 18394
subst 18067 18077 18068 18234 18395
subst 18067 18068 12780 18074 18396
subst 18066 18059 12780 18397 18392
* 14333 1
= 18399 17939
= 1 18062
= 18062 1
* 395 329
* 18403 12780
* 309 420
* 18405 14333
* 1 14333
= 18406 18407
* 309 1
= 18409 10651
spec 66 395 2509
spec 18410 329 18411
refl 18404
law 18413
subst 18408 18403 12780 18412 18414
= 1 18406
* 18405 1
* 309 600
= 18417 18418
* 6364 1
* 400 59
= 18420 18421
all 18422
spec 86 395 2509
spec 18423 329 18424
spec 18419 12780 18425
subst 18416 18404 18060 18426 18414
subst 18402 18404 17880 18415 18427
refl 18060
law 18429
subst 18401 18060 17880 18428 18430
refl 17881
law 18432
subst 18400 17880 18060 18431 18433
subst 18064 12780 18059 18398 18434
* 17913 1
* 13340 18436
* 18065 18409
= 18437 18438
* 13386 59
* 400 1
* 421 18441
= 18440 18442
all 18443
* 531 17
* 18445 59
* 532 70
= 18446 18447
all 18448
all 18449
spec 940 168 2509
spec 18450 395 18451
spec 18444 6806 18452
spec 18439 17922 18453
subst 18058 18061 17881 18435 18454
refl 17943
law 18456
subst 18057 17943 17881 18455 18457
refl 17937
law 18459
subst 18056 17881 17943 18458 18460
subst 17942 17945 17928 18054 18461
+ 17934 1
= 17935 18463
refl 17933
law 18465
subst 18464 17879 17882 2509 18466
subst 17936 17937 17928 18462 18467
+ 17915 1
* 14334 18469
+ 17934 18032
= 18470 18471
* 17903 8
+ 17904 18038
= 18473 18474
all 18475
spec 74 12781 2509
spec 18476 17923 18477
spec 18472 1 18478
subst 17931 17933 17928 18468 18479
mp 17929 17930 18480
intro 18481
mp 17921 17925 18482
intro 18483
mp 17912 2509 18484
intro 18485
gen 18486
mp 17885 17901 18487
intro 18488
dne 18489
mp 17878 2509 18490
intro 18491
gen 18492
mp 17820 17869 18493
intro 18494
dne 18495
mp 17817 2509 18496
intro 18497
gen 18498
mp 291 2509 18499
intro 18500
dne 18501
intro 18502
intro 18503
intro 18504
intro 18505
gen 18506
gen 18507
gen 18508
gen 18509
mp 978 17807 18510
intro 18511
* 1733 69
= 18513 1
* 112 83
* 112 69
* 127 18516
= 18517 1
* 112 16269
* 146 148
= 1 18520
spec 18136 70 18137
refl 936
law 18523
subst 18521 936 18519 18522 18524
= 18517 8282
= 18516 1
* 17 148
= 1 18528
= 18528 1
= 18528 70
refl 16269
law 18532
subst 18531 70 8611 17373 18533
subst 18530 17750 17614 17771 18534
subst 18529 16269 17614 18535 18533
* 17 64
= 18106 1
* 1 69
= 18115 59
refl 18539
law 18541
subst 18540 69 1307 8146 18542
* 8611 5
spec 17367 5 17368
* 70 5
= 18127 8611
refl 18546
law 18548
subst 18547 70 8611 17373 18549
= 1 18127
spec 17350 5 17378
subst 18551 18546 18537 18552 18549
subst 18538 18546 18544 18550 18553
subst 18538 18544 18539 18545 18554
subst 18538 18539 17614 18543 18555
= 18516 882
refl 83
law 18558
subst 18557 59 64 17343 18559
subst 18527 18537 17614 18556 18560
subst 18527 17614 16269 18536 18561
refl 18515
law 18563
subst 18526 83 16269 18562 18564
subst 18518 18519 936 18525 18565
spec 16664 59 16665
subst 18514 18515 936 18566 18567
gen 18568
gen 18569
gen 18570
gen 18571
mp 941 18512 18572
intro 18573
* 17 17257
s 18575
= 8812 18576
imp 18577 89
all 18578
imp 18579 89
s 59
* 6 18581
= 18582 927
spec 18578 18581 2509
s 64
* 193 18585
* 1 1
* 1 18587
s 18588
= 18586 18589
* 6 5
s 18591
* 2654 18592
= 18593 1
+ 18587 18588
+ 18587 18595
+ 18587 18596
+ 1 18597
+ 1 18598
+ 1 18599
+ 51 18600
+ 51 18601
* 193 193
* 193 18603
s 18604
* 6 6
* 6 18606
s 18607
= 1 18608
= 18608 1
+ 18601 51
+ 925 926
+ 925 18612
+ 925 18613
+ 5 18614
+ 5 18615
+ 5 18616
+ 51 18617
+ 18618 51
= 18619 1
+ 18600 51
+ 51 18621
+ 18617 51
+ 51 18623
= 18624 304
= 18623 1
+ 51 18599
+ 1 18627
spec 16785 18599 16787
+ 18599 51
+ 1 18630
+ 18616 51
+ 5 18632
= 18633 8
= 18632 1
+ 51 18598
+ 1 18636
spec 16785 18598 16787
+ 18598 51
+ 1 18639
+ 18615 51
+ 5 18641
= 18642 8
= 18641 1
+ 51 18597
+ 1 18645
spec 16785 18597 16787
+ 18597 51
+ 1 18648
+ 18614 51
+ 5 18650
= 18651 8
= 18650 1
+ 51 18596
+ 18587 18654
+ 925 304
+ 925 1
+ 51 18657
= 18656 18658
+ 17257 8
+ 17257 1
+ 5 18661
= 18660 18662
all 18663
spec 34 18587 2509
spec 18664 51 18665
spec 18659 18596 18666
+ 18596 51
+ 18587 18668
+ 18613 51
+ 925 18670
= 18671 18657
= 18670 1
+ 51 18595
+ 18587 18674
spec 18659 18595 18666
+ 18595 51
+ 18587 18677
+ 18612 51
+ 925 18679
= 18680 18657
= 18679 1
+ 51 18588
+ 18587 18683
spec 18659 18588 18666
+ 18588 51
+ 18587 18686
+ 926 51
+ 925 18688
= 18689 18657
+ 926 1
+ 1 926
= 18691 18692
spec 15 18588 2509
spec 18693 51 18694
refl 18687
law 18696
subst 18690 18686 18683 18695 18697
+ 18612 1
+ 925 18691
= 18699 18700
+ 17257 5
+ 18702 1
= 18703 18660
all 18704
spec 23 18587 2509
spec 18705 18588 18706
spec 18701 51 18707
subst 18682 18687 18684 18698 18708
subst 18682 18684 18674 18685 18709
refl 18678
law 18711
subst 18681 18677 18674 18710 18712
+ 18613 1
+ 925 18699
= 18714 18715
spec 18705 18595 18706
spec 18716 51 18717
subst 18673 18678 18675 18713 18718
subst 18673 18675 18654 18676 18719
refl 18669
law 18721
subst 18672 18668 18654 18720 18722
+ 18614 1
+ 925 18714
= 18724 18725
spec 18705 18596 18706
spec 18726 51 18727
subst 18653 18669 18655 18723 18728
subst 18653 18655 18645 18667 18729
refl 18649
law 18731
subst 18652 18648 18645 18730 18732
+ 18615 1
+ 5 18724
= 18734 18735
spec 22 18597 15309
spec 18736 51 18737
subst 18644 18649 18646 18733 18738
subst 18644 18646 18636 18647 18739
refl 18640
law 18741
subst 18643 18639 18636 18740 18742
+ 18616 1
+ 5 18734
= 18744 18745
spec 22 18598 15309
spec 18746 51 18747
subst 18635 18640 18637 18743 18748
subst 18635 18637 18627 18638 18749
refl 18631
law 18751
subst 18634 18630 18627 18750 18752
+ 18617 1
+ 5 18744
= 18754 18755
spec 22 18599 15309
spec 18756 51 18757
subst 18626 18631 18628 18753 18758
subst 18626 18628 18601 18629 18759
refl 18622
law 18761
subst 18625 18621 18601 18760 18762
+ 18618 1
+ 51 18754
= 18764 18765
spec 2672 18600 2673
spec 18766 51 18767
subst 18620 18622 18602 18763 18768
s 18601
= 1 18619
+ 18601 0
s 18772
+ 18618 0
s 18774
= 18775 193
add0 18601
law 18777
refl 18773
law 18779
subst 18776 18772 18601 18778 18780
addS 18601 0
law 18782
subst 18620 18773 18770 18781 18783
refl 18611
law 18785
subst 18771 18611 18770 18784 18786
= 18608 193
= 18607 1
+ 1 18587
+ 1 18790
+ 51 18791
* 304 18792
+ 5 925
+ 5 18794
+ 51 18795
* 2658 18796
= 18797 1
+ 1 18596
+ 18792 18799
+ 5 18613
+ 18796 18801
= 18802 1
+ 18791 18799
+ 51 18804
+ 18795 18801
+ 51 18806
= 18807 304
= 18806 1
+ 18790 18799
+ 1 18810
+ 18794 18801
+ 5 18812
= 18813 8
= 18812 1
+ 18587 18799
+ 1 18816
+ 925 18801
+ 5 18818
= 18819 8
+ 925 8
+ 5 18657
= 18821 18822
spec 18664 1 18665
spec 18823 18596 18824
refl 18817
law 18826
subst 18820 18816 18598 18825 18827
+ 18794 1
= 18829 18822
spec 22 18587 15309
spec 18830 18799 18831
subst 18815 18817 18599 18828 18832
refl 18811
law 18834
subst 18814 18810 18599 18833 18835
+ 18795 1
+ 5 18829
= 18837 18838
spec 22 18790 15309
spec 18839 18799 18840
subst 18809 18811 18600 18836 18841
refl 18805
law 18843
subst 18808 18804 18600 18842 18844
+ 18796 1
+ 51 18837
= 18846 18847
spec 2672 18791 2673
spec 18848 18799 18849
subst 18803 18805 18601 18845 18850
* 51 18792
* 1 18792
+ 18852 18853
* 51 18796
* 5 18796
+ 18855 18856
= 18857 1
+ 18792 18853
+ 18796 18856
= 18860 18846
= 18856 1
* 1 18791
+ 52 18863
* 5 18795
+ 15359 18865
= 18866 1
+ 1 18863
+ 5 18865
= 18869 8
= 18865 1
* 1 18790
+ 18587 18872
* 5 18794
+ 925 18874
= 18875 18657
* 5 8
+ 925 59
= 18877 18878
spec 73 1 15411
spec 18879 18587 18880
refl 18873
law 18882
subst 18876 18872 18595 18881 18883
spec 18879 18790 18880
subst 18871 18873 18596 18884 18885
refl 18868
law 18887
subst 18870 18863 18596 18886 18888
+ 1 18865
= 18866 18890
refl 18864
law 18892
subst 18891 52 1 15419 18893
subst 18867 18868 18799 18889 18894
spec 15426 18791 15427
subst 18862 18864 18799 18895 18896
refl 18859
law 18898
subst 18861 18853 18799 18897 18899
+ 1 18856
= 18857 18901
= 18855 1
* 51 18791
+ 4119 18904
* 51 18795
+ 4119 18906
= 18907 1
+ 51 18904
+ 51 18906
= 18910 304
= 18906 1
* 51 18790
+ 55 18913
* 51 18794
+ 218 18915
= 18916 1
+ 1 18913
+ 5 18915
= 18919 8
= 18915 1
* 51 18587
+ 55 18922
* 51 925
+ 218 18924
= 18925 1
+ 1 18922
+ 5 18924
= 18928 8
spec 56 18587 2509
refl 18927
law 18931
subst 18929 18922 18587 18930 18932
+ 1 18924
= 18925 18934
refl 18923
law 18936
subst 18935 55 1 9553 18937
subst 18926 18927 18790 18933 18938
spec 16754 1 16755
spec 16753 18587 18940
subst 18921 18923 18790 18939 18941
refl 18918
law 18943
subst 18920 18913 18790 18942 18944
+ 1 18915
= 18916 18946
refl 18914
law 18948
subst 18947 55 1 9553 18949
subst 18917 18918 18791 18945 18950
spec 16753 18790 18940
subst 18912 18914 18791 18951 18952
refl 18909
law 18954
subst 18911 18904 18791 18953 18955
+ 1 18906
= 18907 18957
refl 18905
law 18959
subst 18958 4119 51 4124 18960
subst 18908 18909 18792 18956 18961
spec 17441 18791 17442
subst 18903 18905 18792 18962 18963
refl 18854
law 18965
subst 18902 18852 18792 18964 18966
subst 18858 18859 18800 18900 18967
spec 4140 1 4141
spec 4139 18792 18969
subst 18798 18854 18800 18968 18970
subst 18798 18800 18601 18851 18971
* 304 18603
* 2658 18606
= 18974 4137
= 18606 1
* 304 304
* 2658 2658
= 18978 1
+ 304 18790
spec 2671 18790 2674
* 1 304
+ 17439 18982
* 51 2658
* 5 2658
+ 18984 18985
= 18986 1
+ 304 18982
+ 2658 18985
= 18989 2669
= 18985 1
+ 52 18587
+ 15359 925
+ 1 925
= 18993 18994
refl 18992
law 18996
subst 18995 52 1 15419 18997
spec 15426 1 15427
subst 18991 18992 18790 18998 18999
refl 18988
law 19001
subst 18990 18982 18790 19000 19002
+ 1 18985
= 18986 19004
= 18984 1
+ 4119 218
= 19007 1
+ 51 55
+ 51 218
= 19010 304
refl 19009
law 19012
subst 19011 55 1 9553 19013
+ 1 218
= 19007 19015
refl 17440
law 19017
subst 19016 4119 51 4124 19018
subst 19008 19009 304 19014 19019
spec 17441 1 17442
subst 19006 17440 304 19020 19021
refl 18983
law 19023
subst 19005 17439 304 19022 19024
subst 18987 18988 18980 19003 19025
spec 4139 304 18969
subst 18979 18983 18980 19026 19027
subst 18979 18980 18792 18981 19028
* 304 193
* 2658 6
= 19031 4137
refl 19030
law 19033
subst 19032 193 304 2715 19034
* 1 6
= 18606 19036
refl 18603
law 19038
subst 19037 193 304 2715 19039
subst 18976 19030 18977 19035 19040
subst 18976 18977 18792 19029 19041
refl 18973
law 19043
subst 18975 18603 18792 19042 19044
* 1 18606
= 18607 19046
refl 18604
law 19048
subst 19047 193 304 2715 19049
subst 18789 18973 18793 19045 19050
subst 18789 18793 18601 18972 19051
refl 18605
law 19053
subst 18788 18604 18601 19052 19054
subst 18610 18770 18611 18787 19055
subst 18610 18611 18602 18769 19056
subst 18609 18605 18602 19057 19054
+ 51 18790
* 2652 19059
+ 51 2658
+ 51 18794
* 19061 19062
= 19063 1
+ 1 18799
+ 51 19065
+ 19059 19066
+ 5 18801
+ 51 19068
+ 19062 19069
= 19070 1
+ 18790 19066
+ 51 19072
+ 18794 19069
+ 51 19074
= 19075 304
= 19074 1
+ 18587 19066
+ 1 19078
+ 925 19069
+ 5 19080
= 19081 8
= 19080 1
+ 18587 19065
+ 51 19084
+ 925 19068
+ 51 19086
= 19087 304
= 19086 1
spec 18823 18799 18824
subst 19089 18817 18599 18828 19090
refl 19085
law 19092
subst 19088 19084 18599 19091 19093
spec 18659 19065 18666
subst 19083 19085 18627 19094 19095
refl 19079
law 19097
subst 19082 19078 18627 19096 19098
spec 18830 19066 18831
subst 19077 19079 18628 19099 19100
subst 19077 18628 18601 18629 19101
refl 19073
law 19103
subst 19076 19072 18601 19102 19104
+ 19062 1
+ 51 18829
= 19106 19107
spec 2672 18790 2673
spec 19108 19066 19109
subst 19071 19073 18602 19105 19110
* 51 19059
* 304 19059
+ 19112 19113
* 51 19062
* 2658 19062
+ 19115 19116
= 19117 1
+ 19059 19113
+ 19062 19116
= 19120 19106
= 19116 1
+ 1 18595
+ 19059 19123
+ 5 18612
+ 19062 19125
= 19126 1
+ 18790 19123
+ 51 19128
+ 18794 19125
+ 51 19130
= 19131 304
= 19130 1
+ 18587 19123
+ 1 19134
+ 925 19125
+ 5 19136
= 19137 8
spec 18823 18595 18824
refl 19135
law 19140
subst 19138 19134 18799 19139 19141
spec 18830 19123 18831
subst 19133 19135 19065 19142 19143
refl 19129
law 19145
subst 19132 19128 19065 19144 19146
spec 19108 19123 19109
subst 19127 19129 19066 19147 19148
* 1 19059
+ 19112 19150
* 5 19062
+ 19115 19152
= 19153 1
+ 19059 19150
+ 19062 19152
= 19156 19106
= 19152 1
+ 52 18872
+ 15359 18874
= 19160 1
+ 1 18872
+ 5 18874
= 19163 8
refl 19162
law 19165
subst 19164 18872 18595 18881 19166
+ 1 18874
= 19160 19168
refl 19159
law 19170
subst 19169 52 1 15419 19171
subst 19161 19162 19123 19167 19172
spec 15426 18790 15427
subst 19158 19159 19123 19173 19174
refl 19155
law 19176
subst 19157 19150 19123 19175 19177
+ 1 19152
= 19153 19179
= 19115 1
+ 4119 18913
+ 4119 18915
= 19183 1
+ 51 18913
+ 51 18915
= 19186 304
refl 19185
law 19188
subst 19187 18913 18790 18942 19189
= 19183 18946
refl 19182
law 19192
subst 19191 4119 51 4124 19193
subst 19184 19185 19059 19190 19194
spec 17441 18790 17442
subst 19181 19182 19059 19195 19196
refl 19151
law 19198
subst 19180 19112 19059 19197 19199
subst 19154 19155 19124 19178 19200
spec 4139 19059 18969
subst 19122 19151 19124 19201 19202
subst 19122 19124 19066 19149 19203
refl 19119
law 19205
subst 19121 19113 19066 19204 19206
+ 1 19116
= 19117 19208
refl 19114
law 19210
subst 19209 19112 19059 19197 19211
subst 19118 19119 19067 19207 19212
* 19061 1
+ 55 4137
= 19214 19215
spec 4140 304 4141
spec 19216 19059 19217
subst 19064 19114 19067 19213 19218
subst 19064 19067 18602 19111 19219
* 193 1
s 19221
* 2652 19222
* 19061 18592
= 19224 19214
= 18592 1
+ 18790 51
+ 18794 51
= 19228 1
+ 51 18587
+ 1 19230
spec 16785 18587 16787
+ 18587 51
+ 1 19233
+ 925 51
+ 5 19235
= 19236 8
= 18657 18994
spec 15 18587 2509
spec 19238 51 19239
refl 19234
law 19241
subst 19237 19233 19230 19240 19242
spec 18830 51 18831
subst 19229 19234 19231 19243 19244
subst 19229 19231 19059 19232 19245
s 18790
= 1 19228
+ 18790 0
s 19249
+ 18794 0
s 19251
= 19252 193
add0 18790
law 19254
refl 19250
law 19256
subst 19253 19249 18790 19255 19257
addS 18790 0
law 19259
subst 19229 19250 19247 19258 19260
refl 19227
law 19262
subst 19248 19227 19247 19261 19263
= 18592 193
= 18591 1
* 304 1
* 2658 5
= 19268 1
+ 55 18587
+ 218 925
= 19271 18994
refl 19270
law 19273
subst 19272 55 1 9553 19274
spec 4139 1 18969
subst 19269 19270 18790 19275 19276
= 18591 64
refl 19221
law 19279
subst 19278 193 304 2715 19280
subst 19266 19267 18790 19277 19281
refl 19222
law 19283
subst 19265 19221 18790 19282 19284
subst 19226 19247 19227 19264 19285
subst 19226 19227 19059 19246 19286
refl 19223
law 19288
subst 19225 19222 19059 19287 19289
* 1 18592
= 18593 19291
* 2653 19222
refl 19293
law 19294
subst 19292 2653 2652 2720 19295
subst 18594 19223 19060 19290 19296
subst 18594 19060 18602 19220 19297
subst 18594 18602 18605 19058 19298
subst 18590 193 5 9113 19299
mp 18583 18584 19300
intro 19301
mp 18580 2509 19302
intro 19303
gen 19304
mp 196 9099 19305
intro 19306
dne 19307
intro 19308
gen 19309
mp 933 18574 19310
intro 19311
mp 192 11664 9065
intro 19313
gen 19314
mp 924 19312 19315
intro 19316
imp 1263 908
imp 308 19318
all 19319
imp 19320 912
imp 19321 89
imp 19322 89
imp 308 19323
imp 19324 89
imp 19325 89
all 19326
imp 19327 89
imp 920 19328
all 19329
imp 1306 908
imp 308 19331
all 19332
imp 19333 200
imp 19334 89
imp 19335 89
imp 308 19336
imp 19337 89
imp 19338 89
all 19339
imp 19340 89
ind 920
= 59 168
imp 19343 89
all 19344
imp 19345 89
imp 1306 19346
imp 308 19347
all 19348
imp 102 89
imp 19349 19350
imp 19351 89
imp 19352 89
imp 483 19353
imp 19354 89
spec 19339 193 2509
mp 483 2509 17822
spec 4480 0 9218
mp 308 19358 2509
mp 1306 19359 2509
mp 1302 11800 19360
intro 19361
dne 19362
intro 19363
intro 19364
gen 19365
mp 19349 2509 19366
mp 102 19367 14692
intro 19368
mp 19352 19357 19369
intro 19370
mp 19355 19356 19371
intro 19372
mp 19341 19342 19373
imp 11963 908
imp 308 19375
all 19376
imp 19377 6840
imp 19378 89
imp 19379 89
imp 308 19380
imp 19381 89
imp 19382 89
all 19383
imp 19384 89
* 5 168
= 304 19386
imp 19387 89
all 19388
imp 19389 89
* 17 329
= 59 19391
imp 19392 89
all 19393
imp 19394 89
imp 1263 19395
imp 308 19396
all 19397
= 113 19386
imp 19399 89
all 19400
imp 19401 89
imp 19402 89
imp 19398 19403
imp 19404 89
imp 19405 89
imp 19390 19406
imp 19407 89
spec 19383 19036 2509
spec 816 1 2509
spec 815 6 19410
mp 308 19411 2509
mp 1259 19412 11997
mp 19390 2509 19413
= 1 168
imp 19415 89
= 70 112
imp 19417 89
all 19418
imp 19419 89
= 70 148
imp 19421 89
all 19422
imp 19423 89
imp 19420 19424
spec 893 1 2509
spec 892 5 19426
spec 19425 168 19427
imp 562 993
imp 308 19429
spec 19430 1 2509
mp 308 19431 2509
spec 895 17 17139
spec 209 168 17137
mp 1263 19434 2509
mp 19416 19435 2509
mp 628 19433 19436
mp 451 19432 19437
mp 908 19428 19438
mp 19395 2509 19439
intro 19440
= 64 19386
spec 19393 5 2509
= 8611 19391
subst 3790 1 168 2509 3860
* 1 329
= 616 19446
spec 66 168 2509
spec 19447 5 19448
subst 19444 168 1 19445 19449
mp 19442 19443 19450
intro 19451
mp 19395 2509 19452
intro 19453
mp 19416 19441 19454
intro 19455
dne 19456
intro 19457
intro 19458
gen 19459
mp 19398 2509 19460
= 8 19386
imp 19462 89
all 19463
imp 19464 89
spec 9375 1 9376
spec 7717 19036 19466
mp 121 19467 2509
spec 903 1 2509
spec 902 6 19469
mp 1259 19470 11997
mp 19465 19468 19471
mp 19402 19461 19472
intro 19473
mp 19405 19414 19474
intro 19475
mp 19408 19409 19476
intro 19477
intro 19478
mp 121 2509 2509
intro 19480
intro 19481
mp 913 2509 19482
intro 19483
dne 19484
mp 121 19479 19485
intro 19486
mp 911 2509 2509
intro 19488
intro 19489
mp 913 2509 19490
intro 19491
dne 19492
mp 911 19487 19493
intro 19494
mp 914 2509 2509
intro 19496
intro 19497
mp 916 2509 19498
intro 19499
dne 19500
mp 914 19495 19501
intro 19502
mp 916 2509 14031
intro 19504
dne 19505
mp 308 19503 19506
intro 19507
mp 917 19508 2509
mp 19385 2509 19509
intro 19510
gen 19511
mp 919 2509 19512
intro 19513
dne 19514
intro 19515
gen 19516
mp 19330 19374 19517
gen 19518
mp 922 19317 19519
intro 19520
+ 8262 1
= 19522 69
imp 19523 89
all 19524
imp 19525 89
= 25 8262
imp 19527 89
all 19528
imp 19529 89
= 113 8264
imp 19531 89
all 19532
imp 19533 89
+ 8264 1
= 19535 5
imp 19536 89
all 19537
imp 19538 89
imp 19539 121
imp 19534 19540
spec 7718 15359 7719
spec 19541 59 19542
= 5 15359
imp 1750 121
spec 110 5 2509
spec 19545 15359 19546
= 1 8262
refl 15359
law 19549
subst 19548 15359 5 10543 19550
mp 19544 19547 19551
mp 19530 19543 19552
= 19535 148
imp 19554 89
all 19555
imp 19556 89
imp 308 19557
imp 6763 19558
all 7952
= 7954 148
imp 19561 89
all 19562
imp 19563 89
imp 108 19564
imp 8787 19565
all 19566
all 19567
spec 157 5 2509
spec 19568 5 19569
spec 19560 51 19570
spec 19559 1 19571
mp 14062 19572 14064
mp 308 19573 2509
mp 19526 19553 19574
intro 19575
gen 19576
gen 19577
mp 904 19521 19578
intro 19579
+ 4543 1
= 19581 2603
imp 19582 89
all 19583
imp 19584 89
= 10895 18
imp 19586 89
all 19587
imp 19588 89
imp 19589 4531
all 19590
spec 166 5 2509
spec 19591 1 19592
spec 164 51 19593
= 169 2603
imp 19595 89
all 19596
imp 19597 89
= 19581 168
imp 19599 89
all 19600
imp 19601 89
+ 10849 1
= 19603 329
imp 19604 89
all 19605
imp 19606 89
= 19603 5
imp 19608 89
all 19609
imp 19610 89
imp 3641 19611
imp 19607 19612
+ 10884 1
= 19614 17
imp 19615 89
all 19616
imp 19617 89
= 19614 5
imp 19619 89
all 19620
imp 19621 89
imp 108 19622
imp 19618 19623
all 19624
spec 125 2603 2509
spec 19625 6 19626
spec 19613 2349 19627
= 2603 6
imp 8292 19611
spec 110 2603 2509
spec 19630 6 19631
subst 19415 6 2658 8305 2933
subst 8292 2658 6 19633 4547
mp 19629 19632 19634
mp 19602 19628 19635
= 7 2603
imp 19637 89
all 19638
imp 19639 89
imp 186 3641
imp 8796 19641
spec 9413 193 9414
spec 19642 2349 19643
mp 173 19644 2509
= 193 2349
imp 2696 186
spec 110 193 2509
spec 19647 2349 19648
subst 2697 2349 304 2665 2713
subst 2696 304 2349 19650 2715
mp 19646 19649 19651
mp 19640 19645 19652
mp 19598 19636 19653
mp 19585 19594 19654
intro 19655
gen 19656
gen 19657
mp 897 19580 19658
intro 19659
= 8282 934
imp 19661 89
all 19662
imp 19663 89
* 112 64
= 19665 69
spec 19662 64 2509
* 127 1307
= 19668 1
* 882 5
* 1743 17
= 19671 8611
refl 19670
law 19673
subst 19672 882 17 2509 19674
= 1 19671
spec 10771 5 10777
subst 19676 19670 19665 19677 19674
subst 19669 19670 69 19675 19678
mp 19666 19667 19679
intro 19680
mp 19664 2509 19681
intro 19682
gen 19683
mp 885 2509 19684
intro 19685
dne 19686
intro 19687
gen 19688
gen 19689
gen 19690
mp 894 19660 19691
intro 19692
= 7 355
imp 19694 89
all 19695
imp 19696 89
imp 503 505
imp 393 505
= 330 253
imp 19700 89
all 19701
imp 19702 89
imp 19703 89
imp 451 19704
imp 19705 89
imp 19706 89
imp 11201 19707
imp 19708 89
imp 19709 89
all 19710
imp 19711 89
imp 387 19712
imp 495 19713
imp 19714 89
imp 19699 19715
imp 19716 89
imp 19717 89
imp 19698 19718
imp 19719 89
imp 859 19720
imp 204 19721
imp 797 19722
imp 387 19723
imp 495 19724
imp 2299 2335
imp 19726 89
imp 19727 89
all 19728
imp 19729 89
imp 499 19730
imp 1510 19731
imp 19732 89
imp 506 19733
imp 19734 89
imp 19735 89
imp 2284 19736
imp 19737 89
imp 19703 19738
imp 451 19739
imp 1404 19740
imp 499 19741
imp 1510 19742
all 19743
= 563 310
imp 19745 89
all 19746
imp 19747 89
imp 19748 89
imp 562 19749
imp 19750 89
imp 19751 89
imp 2226 19752
imp 19753 89
imp 19754 89
all 19755
imp 19756 89
imp 499 19757
imp 2158 19758
imp 19759 89
imp 506 19760
imp 19761 89
imp 19762 89
imp 2211 19763
imp 19764 89
imp 11672 19765
imp 451 19766
imp 2327 19767
imp 499 19768
imp 2158 19769
all 19770
all 19771
spec 592 17 2509
spec 19772 1 19773
spec 19744 5 19774
spec 19725 1 19775
mp 383 19776 2509
imp 797 308
imp 1404 308
all 19779
spec 835 17 2509
mp 499 19781 9515
spec 19780 5 19782
spec 19778 1 19783
mp 831 19784 2509
mp 308 19777 19785
mp 831 19786 2509
mp 92 19787 16886
+ 219 1
= 19789 355
imp 19790 89
all 19791
imp 19792 89
= 7 219
imp 19794 89
all 19795
imp 19796 89
= 169 12685
imp 19798 89
all 19799
imp 19800 89
+ 12685 1
= 19802 5
imp 19803 89
all 19804
imp 19805 89
imp 19806 186
imp 19801 19807
s 55
spec 16924 19809 16925
spec 19808 8611 19810
= 193 19809
spec 19647 19809 19648
= 1 219
= 219 1
= 219 193
refl 19809
law 19817
subst 19816 55 1 9553 19818
subst 19815 193 2349 2714 19819
subst 19815 2349 304 2665 19820
subst 19814 19809 304 19821 19818
subst 2696 304 19809 19822 2715
mp 19812 19813 19823
mp 19797 19811 19824
= 1823 355
imp 19826 89
all 19827
imp 19828 89
= 19789 148
imp 19830 89
all 19831
imp 19832 89
= 19802 146
imp 19834 89
all 19835
imp 19836 89
imp 7930 19806
imp 19837 19838
+ 12648 1
= 19840 17
imp 19841 89
all 19842
imp 19843 89
= 19840 5
imp 19845 89
all 19846
imp 19847 89
imp 108 19848
imp 19844 19849
all 19850
spec 125 19809 2509
spec 19851 70 19852
spec 19839 8611 19853
= 19802 1743
imp 19855 89
all 19856
imp 19857 89
imp 108 19858
imp 387 19859
imp 495 19860
= 19802 7955
imp 19862 89
all 19863
imp 19864 89
imp 108 19865
imp 387 19866
imp 1510 19867
all 19868
= 19802 148
imp 19870 89
all 19871
imp 19872 89
imp 108 19873
imp 387 19874
imp 383 19875
all 19876
all 19877
spec 852 51 2509
spec 19878 17 19879
spec 19869 1 19880
spec 19861 1 19881
mp 383 19882 2509
mp 308 19883 19785
mp 92 19884 16886
mp 19833 19854 19885
spec 11574 8611 11575
mp 17341 19887 17373
mp 19829 19886 19888
mp 19793 19825 19889
mp 19697 19788 19890
intro 19891
intro 19892
gen 19893
gen 19894
gen 19895
mp 881 19693 19896
intro 19897
+ 17913 1
= 19899 148
imp 19900 89
all 19901
imp 19902 89
= 842 17913
imp 19904 89
all 19905
imp 19906 89
= 1415 13724
imp 19908 89
all 19909
imp 19910 89
+ 13724 1
= 19912 5
imp 19913 89
all 19914
imp 19915 89
= 1415 5
imp 19917 89
all 19918
imp 19919 89
imp 19916 19920
imp 19911 19921
= 10674 17
imp 19923 89
all 19924
imp 19925 89
= 10674 5
imp 19927 89
all 19928
imp 19929 89
imp 108 19930
imp 19926 19931
all 19932
spec 125 17251 2509
spec 19933 6806 19934
spec 19922 70 19935
+ 146 51
+ 19937 1
= 19938 17913
imp 19939 89
all 19940
imp 19941 89
= 842 19937
imp 19943 89
all 19944
imp 19945 89
+ 1413 51
= 1415 19947
imp 19948 89
all 19949
imp 19950 89
+ 19947 1
= 19952 5
imp 19953 89
all 19954
imp 19955 89
imp 19956 19920
imp 19951 19957
+ 148 51
spec 19933 19959 19934
spec 19958 6806 19960
= 17251 19959
= 841 1
imp 19963 19920
spec 110 17251 2509
spec 19964 19959 19965
= 1 19937
= 19937 1
spec 18103 51 18104
= 19937 2349
refl 19959
law 19971
subst 19970 148 355 16684 19972
subst 19968 17466 17271 19969 19973
subst 19967 19959 17271 19974 19972
s 355
+ 12521 51
= 1 19977
= 19977 1
+ 12521 0
s 19980
= 19981 193
add0 355
law 19983
refl 17472
law 19985
subst 19982 17471 355 19984 19986
addS 355 0
law 19988
subst 19979 17472 19976 19987 19989
refl 17466
law 19991
subst 19978 17466 19976 19990 19992
= 841 193
refl 17251
law 19995
subst 19994 148 355 16684 19996
subst 19963 19976 17466 19993 19997
subst 19963 17466 17271 19969 19998
subst 19963 17271 19959 19975 19999
mp 19962 19966 20000
mp 19946 19961 20001
+ 146 17
+ 20003 1
= 20004 17913
imp 20005 89
all 20006
imp 20007 89
= 19938 20003
imp 20009 89
all 20010
imp 20011 89
+ 1413 112
= 19952 20013
imp 20014 89
all 20015
imp 20016 89
+ 20013 1
= 20018 5
imp 20019 89
all 20020
imp 20021 89
imp 20022 19956
imp 20017 20023
+ 2137 51
+ 20025 1
= 20026 17
imp 20027 89
all 20028
imp 20029 89
= 20026 5
imp 20031 89
all 20032
imp 20033 89
imp 108 20034
imp 20030 20035
all 20036
+ 148 5
spec 125 19959 2509
spec 20037 20038 20039
spec 20024 6806 20040
= 147 146
imp 20042 89
all 20043
imp 20044 89
= 2272 1413
imp 20046 89
all 20047
imp 20048 89
+ 1413 5
= 19952 20050
imp 20051 89
all 20052
imp 20053 89
imp 308 20054
imp 20049 20055
= 2138 2137
imp 20057 89
all 20058
imp 20059 89
+ 2137 17
+ 20061 1
+ 2137 5
= 20062 20063
imp 20064 89
all 20065
imp 20066 89
imp 108 20067
imp 20060 20068
all 20069
= 4571 112
imp 20071 89
all 20072
imp 20073 89
+ 4570 17
+ 20075 1
= 20076 135
imp 20077 89
all 20078
imp 20079 89
imp 108 20080
imp 20074 20081
all 20082
all 20083
spec 144 148 2509
spec 20084 148 20085
spec 20070 51 20086
spec 20056 5 20087
spec 92 148 2509
mp 20045 20088 20089
mp 387 20090 2509
mp 20012 20041 20091
= 20038 6806
= 20003 1
imp 20094 20022
spec 110 20038 2509
spec 20095 6806 20096
= 1 17913
subst 20098 6806 18235 18385 18383
+ 355 5
spec 18103 5 18104
= 20003 42
refl 20038
law 20103
subst 20102 148 355 16684 20104
subst 20094 20100 18235 20101 20105
subst 20094 18235 6806 20099 20106
mp 20093 20097 20107
mp 20008 20092 20108
mp 19942 20002 20109
mp 19907 19936 20110
= 19912 1743
imp 20112 89
all 20113
imp 20114 89
imp 121 20115
imp 8405 20116
* 748 17
+ 20118 1
= 20119 7955
imp 20120 89
all 20121
imp 20122 89
imp 108 20123
imp 8415 20124
all 20125
* 1941 17
+ 20127 1
= 20128 148
imp 20129 89
all 20130
imp 20131 89
imp 108 20132
imp 8428 20133
all 20134
all 20135
spec 157 329 2509
spec 20136 17 20137
spec 20126 5 20138
spec 20117 1 20139
mp 840 20140 2509
mp 108 20141 2509
mp 19903 20111 20142
intro 20143
intro 20144
intro 20145
gen 20146
gen 20147
gen 20148
gen 20149
mp 853 19898 20150
intro 20151
imp 783 308
all 20153
imp 833 20154
all 20155
imp 720 308
all 20157
ind 833
imp 354 721
spec 723 5 2509
spec 20160 1 20161
mp 720 20162 2509
subst 3790 1 51 20163 3860
spec 92 51 2509
subst 308 51 1 20164 20165
intro 20166
gen 20167
mp 20158 20159 20168
= 5 10761
imp 20170 89
imp 11201 20171
imp 20172 89
imp 20173 89
all 20174
imp 20175 89
imp 11142 20176
imp 10592 89
imp 10401 20178
all 20179
spec 808 17 2509
spec 20180 5 20181
spec 20177 1 20182
mp 783 20183 2509
mp 799 2509 2509
intro 20185
intro 20186
mp 801 2509 20187
intro 20188
dne 20189
subst 1710 5 798 20190 3000
spec 815 112 19410
imp 11201 308
spec 20193 1 2509
mp 797 2509 2509
intro 20195
intro 20196
mp 801 2509 20197
intro 20198
dne 20199
mp 797 20194 20200
mp 308 20192 20201
mp 945 20202 2509
subst 308 798 5 20191 20203
mp 387 2509 20204
intro 20205
gen 20206
mp 804 20184 20207
intro 20208
dne 20209
intro 20210
gen 20211
intro 20212
gen 20213
mp 20156 20169 20214
intro 20215
gen 20216
mp 836 20152 20217
intro 20218
+ 4119 1
= 20220 69
imp 20221 89
all 20222
imp 20223 89
= 304 4119
imp 20225 89
all 20226
imp 20227 89
= 20220 5
imp 20229 89
all 20230
imp 20231 89
imp 20232 308
imp 20228 20233
spec 4481 4119 4482
spec 20234 59 20235
= 51 4119
= 51 1
imp 20238 308
spec 110 51 2509
spec 20239 4119 20240
= 1 4119
refl 4119
law 20243
subst 20242 4119 51 4124 20244
mp 20237 20241 20245
mp 20228 20236 20246
= 20220 148
imp 20248 89
all 20249
imp 20250 89
imp 308 20251
imp 499 20252
= 14898 1743
imp 20254 89
all 20255
imp 20256 89
imp 108 20257
imp 945 20258
all 20259
spec 14913 5 14914
spec 20260 51 20261
spec 20253 1 20262
mp 387 20263 2509
mp 308 20264 2509
mp 20224 20247 20265
intro 20266
intro 20267
gen 20268
gen 20269
mp 817 20219 20270
intro 20271
imp 11207 89
= 112 8969
imp 20274 89
imp 11245 20275
imp 20276 89
imp 20277 89
all 20278
imp 20279 89
s 18445
= 7 20281
imp 20282 89
all 20283
imp 20284 89
* 1 20281
+ 20286 5
= 112 20287
imp 20288 89
all 20289
imp 20290 89
imp 20291 89
imp 20285 20292
imp 20293 89
imp 20294 89
all 20295
imp 12618 89
all 20297
imp 20298 89
all 20299
spec 746 5 2509
spec 20300 1 20301
spec 744 112 20302
= 127 10628
imp 20304 89
imp 11344 20305
imp 20306 89
imp 20307 89
all 20308
imp 20309 89
spec 20308 1 2509
= 127 225
imp 20312 89
all 20313
imp 20314 89
imp 20315 89
imp 223 20316
imp 20317 89
= 395 244
imp 20319 89
all 20320
imp 20321 89
imp 20322 89
imp 242 20323
imp 20324 89
= 395 519
imp 20326 89
all 20327
imp 20328 89
imp 20329 89
imp 518 20330
imp 20331 89
imp 20325 20332
imp 1455 20333
all 20334
all 20335
= 169 1460
imp 20337 89
all 20338
imp 20339 89
+ 1465 17
= 127 20341
imp 20342 89
all 20343
imp 20344 89
imp 20345 89
imp 20340 20346
imp 20347 89
imp 20348 89
imp 20336 20349
imp 20350 89
imp 20351 89
imp 20318 20352
imp 20353 89
imp 20354 89
all 20355
imp 20356 89
spec 11243 17 2509
= 217 12685
imp 20359 89
all 20360
imp 20361 89
+ 12690 51
= 112 20363
imp 20364 89
all 20365
imp 20366 89
imp 20367 89
imp 20362 20368
imp 20369 89
* 256 127
s 20371
= 403 20372
imp 20373 89
all 20374
imp 20375 89
* 1 20372
+ 20377 401
= 252 20378
imp 20379 89
all 20380
imp 20381 89
imp 20382 89
imp 20376 20383
imp 20384 89
imp 1208 20385
imp 510 20386
all 20387
all 20388
imp 20389 20295
imp 20390 89
imp 20391 89
imp 20370 20392
imp 20393 89
spec 20355 5 2509
mp 20370 2509 2509
= 330 1943
imp 20397 89
all 20398
imp 20399 89
* 1264 252
s 20401
= 514 20402
imp 20403 89
all 20404
imp 20405 89
* 1 20402
+ 20407 512
= 395 20408
imp 20409 89
all 20410
imp 20411 89
imp 20412 89
imp 20406 20413
imp 20414 89
imp 13425 20415
imp 20400 20416
* 256 395
s 20418
= 1522 20419
imp 20420 89
all 20421
imp 20422 89
* 1 20419
+ 20424 1520
= 309 20425
imp 20426 89
all 20427
imp 20428 89
imp 20429 89
imp 20423 20430
imp 20431 89
imp 1084 20432
imp 9660 20433
all 20434
spec 20435 5 2509
spec 20417 1 20436
= 2878 1941
imp 20438 89
all 20439
imp 20440 89
imp 13656 3641
imp 7344 20442
spec 9413 395 9414
spec 20443 748 20444
mp 510 20445 2509
spec 102 395 2509
mp 20441 20446 20447
mp 10596 20437 20448
mp 1208 20449 2509
intro 20450
intro 20451
gen 20452
gen 20453
mp 20389 2509 20454
mp 20294 20455 2509
intro 20456
mp 20391 20396 20457
intro 20458
mp 20394 20395 20459
intro 20460
mp 20357 20358 20461
intro 20462
mp 11245 2509 20463
* 10600 17
s 20465
= 693 20466
imp 20467 89
all 20468
imp 20469 89
* 1 20466
+ 20471 691
= 112 20472
imp 20473 89
all 20474
imp 20475 89
imp 20476 89
imp 20470 20477
imp 20478 89
= 563 20466
imp 20480 89
all 20481
imp 20482 89
+ 20471 127
= 112 20484
imp 20485 89
all 20486
imp 20487 89
imp 20488 89
imp 20483 20489
imp 20490 89
* 9629 112
s 20492
= 1567 20493
imp 20494 89
all 20495
imp 20496 89
* 1 20493
+ 20498 252
= 127 20499
imp 20500 89
all 20501
imp 20502 89
imp 20503 89
imp 20497 20504
imp 20505 89
= 7 20493
imp 20507 89
all 20508
imp 20509 89
+ 20498 5
= 127 20511
imp 20512 89
all 20513
imp 20514 89
imp 20515 89
imp 20510 20516
imp 20517 89
imp 20518 2600
imp 20506 20519
* 9667 127
s 20521
= 169 20522
imp 20523 89
all 20524
imp 20525 89
* 1 20522
+ 20527 17
= 252 20528
imp 20529 89
all 20530
imp 20531 89
imp 20532 89
imp 20526 20533
imp 20534 89
= 7 20522
imp 20536 89
all 20537
imp 20538 89
+ 20527 5
= 252 20540
imp 20541 89
all 20542
imp 20543 89
imp 20544 89
imp 20539 20545
imp 20546 89
imp 20547 104
imp 20535 20548
all 20549
imp 13425 104
imp 13413 20551
all 20552
all 20553
= 309 664
imp 20555 89
all 20556
imp 20557 89
imp 20558 89
imp 662 20559
imp 20560 89
= 309 676
imp 20562 89
all 20563
imp 20564 89
imp 20565 89
imp 675 20566
imp 20567 89
imp 20568 104
imp 20561 20569
all 20570
all 20571
all 20572
spec 689 17 2509
spec 20573 5 20574
spec 20554 420 20575
spec 20550 112 20576
spec 20520 8969 20577
mp 20491 20578 2509
= 1567 531
imp 20580 89
all 20581
imp 20582 89
= 2231 748
imp 20584 89
all 20585
imp 20586 89
* 748 112
s 20588
= 7 20589
imp 20590 89
all 20591
imp 20592 89
* 1 20589
+ 20594 5
= 127 20595
imp 20596 89
all 20597
imp 20598 89
imp 20599 89
imp 20593 20600
imp 20601 89
= 312 20493
imp 20603 89
all 20604
imp 20605 89
+ 20498 310
= 127 20607
imp 20608 89
all 20609
imp 20610 89
imp 20611 89
imp 20606 20612
imp 20613 89
imp 20602 20614
imp 20587 20615
imp 10596 20386
all 20617
spec 20618 127 2509
spec 20616 1 20619
spec 92 420 2509
mp 20583 20620 20621
mp 20294 20622 2509
mp 20479 20579 20623
mp 20274 20464 20624
intro 20625
mp 20277 20311 20626
intro 20627
mp 20310 2509 20628
intro 20629
gen 20630
mp 20296 20303 20631
intro 20632
dne 20633
intro 20634
mp 771 2509 2509
intro 20636
intro 20637
mp 773 2509 20638
intro 20639
dne 20640
mp 771 20635 20641
intro 20642
mp 755 2509 2509
intro 20644
intro 20645
mp 773 2509 20646
intro 20647
dne 20648
mp 755 20643 20649
intro 20650
mp 774 2509 2509
intro 20652
intro 20653
mp 776 2509 20654
intro 20655
dne 20656
mp 774 20651 20657
intro 20658
mp 776 2509 13315
intro 20660
dne 20661
mp 232 20659 20662
intro 20663
mp 777 20664 2509
mp 20280 2509 20665
intro 20666
gen 20667
mp 779 2509 20668
intro 20669
dne 20670
mp 20273 2509 20671
intro 20672
gen 20673
mp 782 2509 20674
intro 20675
dne 20676
intro 20677
gen 20678
gen 20679
gen 20680
mp 809 20272 20681
intro 20682
imp 651 89
all 20684
+ 1032 5
= 20686 17
imp 20687 89
all 20688
imp 20689 89
imp 20690 89
imp 675 20691
imp 20692 89
imp 20693 89
all 20694
imp 20695 89
* 193 5
spec 735 20697 2509
spec 20696 17 20698
imp 683 89
all 20700
imp 20701 89
spec 20700 1 2509
= 20686 252
imp 20704 89
all 20705
imp 20706 89
imp 20707 89
imp 675 20708
imp 20709 89
imp 20710 683
* 958 1
+ 20712 5
= 20713 395
imp 20714 89
all 20715
imp 20716 89
imp 20717 89
imp 12486 20718
imp 20719 89
imp 20720 12495
all 20721
= 644 309
imp 20723 89
all 20724
imp 20725 89
imp 20726 89
imp 242 20727
imp 20728 89
= 309 244
imp 20730 89
all 20731
imp 20732 89
imp 20733 89
imp 242 20734
imp 20735 89
imp 20729 20736
all 20737
all 20738
spec 740 112 2509
spec 20739 17 20740
spec 20722 5 20741
spec 20711 1 20742
mp 651 20743 2509
mp 251 20703 20744
intro 20745
mp 20702 2509 20746
intro 20747
gen 20748
mp 20685 20699 20749
intro 20750
dne 20751
gen 20752
gen 20753
gen 20754
mp 747 20683 20755
intro 20756
mp 242 2509 2509
intro 20758
intro 20759
mp 650 2509 20760
intro 20761
dne 20762
mp 242 2509 20763
mp 648 2509 2509
intro 20765
intro 20766
mp 650 2509 20767
intro 20768
dne 20769
spec 666 1 2509
+ 14797 17
= 20772 42
= 1032 663
spec 66 238 2509
spec 20774 1 20775
refl 644
law 20777
subst 20773 643 243 20776 20778
= 1 20772
subst 20780 644 127 2509 20778
subst 8788 644 244 20779 20781
mp 245 20771 20782
intro 20783
mp 668 2509 20784
intro 20785
gen 20786
mp 647 20770 20787
intro 20788
dne 20789
mp 248 20764 20790
intro 20791
intro 20792
gen 20793
gen 20794
gen 20795
gen 20796
mp 741 20757 20797
intro 20798
= 629 168
imp 20800 89
all 20801
imp 20802 89
imp 20803 89
imp 628 20804
imp 20805 89
imp 20806 89
all 20807
imp 20808 89
imp 734 20809
all 20810
= 9118 0
imp 20812 89
all 20813
imp 20814 89
imp 20815 89
imp 9117 20816
imp 20817 89
imp 20818 89
all 20819
imp 20820 89
ind 734
+ 58 0
= 20823 0
imp 20824 89
all 20825
imp 20826 89
imp 20827 89
imp 483 20828
imp 20829 89
spec 20819 0 2509
* 193 0
+ 20832 0
= 20833 0
spec 20825 0 2509
* 6 0
+ 20836 0
= 20837 1
mul0 193
law 20839
add0 20832
law 20841
subst 20838 20832 0 20840 20842
mp 20834 20835 20843
intro 20844
mp 20827 19357 20845
intro 20846
mp 20830 20831 20847
intro 20848
mp 20821 20822 20849
+ 600 5
= 20851 329
imp 20852 89
all 20853
imp 20854 89
imp 20855 89
imp 9133 20856
imp 20857 89
imp 20858 89
all 20859
imp 20860 89
mp 728 2509 2509
intro 20862
intro 20863
mp 730 2509 20864
intro 20865
dne 20866
+ 17986 5
= 20868 420
imp 20869 89
all 20870
imp 20871 89
imp 20872 89
imp 9148 20873
imp 20874 89
imp 20875 89
all 20876
imp 20877 89
= 6 329
imp 20879 89
= 12724 420
imp 20881 89
all 20882
imp 20883 89
+ 600 168
= 20885 329
imp 20886 89
all 20887
imp 20888 89
imp 20889 89
imp 20884 20890
imp 20891 89
spec 20876 6 2509
imp 2601 89
= 1265 5
imp 20895 89
all 20896
imp 20897 89
imp 20894 20898
imp 3641 20899
spec 210 6 2509
spec 20900 329 20901
mp 14070 20902 2509
mp 20880 20903 2509
mp 20884 2509 20904
+ 616 6
= 20906 168
spec 20887 1 2509
+ 421 168
= 20909 1
s 629
+ 421 17
s 20912
= 20913 193
refl 20911
law 20915
subst 20914 629 17 2509 20916
addS 616 5
law 20918
subst 20910 20911 168 20917 20919
mp 20907 20908 20920
intro 20921
mp 20889 20905 20922
intro 20923
mp 20892 20893 20924
intro 20925
mp 20878 2509 20926
intro 20927
+ 600 0
= 20929 329
imp 20930 89
all 20931
imp 20932 89
imp 20933 89
imp 8749 20934
imp 20935 89
spec 20876 0 2509
spec 483 112 2509
mp 8749 2509 20938
* 329 193
+ 20940 0
= 20941 168
spec 20931 193 2509
* 420 6
+ 20944 0
= 20945 1
+ 616 329
+ 421 420
= 20948 1
+ 64 1
+ 64 168
= 20950 20951
= 1 420
subst 19415 6 329 2509 2933
subst 20953 329 6 20954 8168
+ 58 6
refl 20956
law 20957
subst 20952 6 329 20955 20958
subst 20949 20906 168 20920 20959
mulS 329 1
law 20961
add0 20940
law 20963
subst 20946 20940 20947 20962 20964
subst 20946 20947 168 20960 20965
mp 20942 20943 20966
intro 20967
mp 20933 20939 20968
intro 20969
mp 20936 20937 20970
intro 20971
mp 20878 2509 20972
intro 20973
mp 20880 20928 20974
intro 20975
dne 20976
mp 20878 2509 20977
intro 20978
gen 20979
mp 727 20867 20980
intro 20981
dne 20982
intro 20983
mp 628 2509 2509
intro 20985
intro 20986
mp 730 2509 20987
intro 20988
dne 20989
mp 628 20984 20990
mp 20861 2509 20991
intro 20992
gen 20993
mp 733 2509 20994
intro 20995
dne 20996
intro 20997
gen 20998
mp 20811 20850 20999
gen 21000
mp 736 20799 21001
intro 21002
= 5 51
= 17 51
= 563 12685
imp 21006 89
all 21007
imp 21008 89
+ 12690 127
= 112 21010
imp 21011 89
all 21012
imp 21013 89
imp 21014 89
imp 21009 21015
imp 21016 89
imp 12698 2983
imp 21017 21018
= 169 12648
imp 21020 89
all 21021
imp 21022 89
+ 12653 17
= 127 21024
imp 21025 89
all 21026
imp 21027 89
imp 21028 89
imp 21023 21029
imp 21030 89
= 7 12648
imp 21032 89
all 21033
imp 21034 89
+ 12653 5
= 127 21036
imp 21037 89
all 21038
imp 21039 89
imp 21040 89
imp 21035 21041
imp 21042 89
imp 21043 104
imp 21031 21044
all 21045
= 395 664
imp 21047 89
all 21048
imp 21049 89
imp 21050 89
imp 662 21051
imp 21052 89
= 395 676
imp 21054 89
all 21055
imp 21056 89
imp 21057 89
imp 675 21058
imp 21059 89
imp 21060 104
imp 21053 21061
all 21062
all 21063
all 21064
spec 689 5 2509
spec 21065 1 21066
spec 687 0 21067
spec 21046 17 21068
spec 21019 51 21069
mp 342 21070 2509
mp 232 21071 2509
intro 21072
mp 342 2509 2509
intro 21074
intro 21075
mp 710 2509 21076
intro 21077
dne 21078
mp 342 21073 21079
intro 21080
mp 709 2509 2509
intro 21082
intro 21083
mp 710 2509 21084
intro 21085
dne 21086
mp 709 21081 21087
intro 21088
mp 711 2509 2509
intro 21090
intro 21091
mp 713 2509 21092
intro 21093
dne 21094
mp 711 21089 21095
intro 21096
mp 713 2509 13315
intro 21098
dne 21099
mp 232 21097 21100
intro 21101
mp 714 21102 2509
mp 21005 2509 21103
intro 21104
gen 21105
mp 716 2509 21106
intro 21107
dne 21108
mp 21004 2509 21109
intro 21110
gen 21111
mp 719 2509 21112
intro 21113
dne 21114
intro 21115
gen 21116
gen 21117
mp 724 21003 21118
intro 21119
+ 1032 17
= 21121 252
imp 21122 89
all 21123
imp 21124 89
imp 21125 89
imp 662 21126
imp 21127 89
+ 14939 112
= 21129 395
imp 21130 89
all 21131
imp 21132 89
imp 21133 89
imp 14778 21134
imp 21135 89
= 7 14165
imp 21137 89
all 21138
imp 21139 89
+ 14939 5
= 21141 395
imp 21142 89
all 21143
imp 21144 89
imp 21145 89
imp 21140 21146
imp 21147 89
imp 21148 1750
imp 21136 21149
+ 14951 17
= 21151 309
imp 21152 89
all 21153
imp 21154 89
imp 21155 89
imp 14200 21156
imp 21157 89
= 7 14196
imp 21159 89
all 21160
imp 21161 89
+ 14951 5
= 21163 309
imp 21164 89
all 21165
imp 21166 89
imp 21167 89
imp 21162 21168
imp 21169 89
imp 21170 104
imp 21158 21171
all 21172
= 617 400
imp 21174 89
all 21175
imp 21176 89
imp 21177 89
imp 615 21178
imp 21179 89
= 629 400
imp 21181 89
all 21182
imp 21183 89
imp 21184 89
imp 628 21185
imp 21186 89
imp 21187 104
imp 21180 21188
all 21189
all 21190
spec 641 127 2509
spec 21191 237 21192
spec 21173 5 21193
spec 21150 1 21194
+ 14170 5
= 395 21196
imp 21197 89
all 21198
imp 21199 89
imp 21200 89
imp 21140 21201
imp 21202 89
imp 21203 21148
+ 14973 5
= 21205 309
imp 21206 89
all 21207
imp 21208 89
imp 21209 89
imp 1075 21210
imp 21211 89
imp 1084 21212
all 21213
= 400 244
imp 21215 89
all 21216
imp 21217 89
imp 21218 89
imp 242 21219
imp 21220 89
= 644 400
imp 21222 89
all 21223
imp 21224 89
imp 21225 89
imp 242 21226
imp 21227 89
imp 21221 21228
all 21229
all 21230
spec 655 127 2509
spec 21231 112 21232
spec 21214 17 21233
spec 21204 5 21234
mp 671 21235 2509
mp 21128 21195 21236
spec 21204 1 21234
mp 683 21238 2509
mp 20710 21237 21239
intro 21240
intro 21241
gen 21242
gen 21243
gen 21244
gen 21245
gen 21246
mp 690 21120 21247
intro 21248
mp 250 2509 20760
intro 21250
dne 21251
mp 242 2509 21252
spec 21123 1 2509
= 20772 1
subst 21255 244 127 14722 20779
mp 645 21254 21256
intro 21257
mp 21125 2509 21258
intro 21259
gen 21260
mp 247 14715 21261
intro 21262
dne 21263
mp 648 21253 21264
intro 21265
intro 21266
gen 21267
gen 21268
gen 21269
gen 21270
mp 656 21249 21271
intro 21272
imp 602 89
all 21274
= 598 20912
= 3243 8258
imp 21277 7316
spec 8908 17 8909
spec 21278 421 21279
+ 18445 127
= 21281 1
= 395 1
+ 17986 112
+ 18445 112
= 21284 21285
= 330 531
imp 21287 89
all 21288
imp 21289 89
= 563 748
imp 21291 89
all 21292
imp 21293 89
+ 532 112
= 21295 395
+ 17986 127
= 21297 395
imp 21298 204
imp 21296 21299
imp 21294 21300
= 1567 1941
imp 21302 89
all 21303
imp 21304 89
+ 1459 127
= 21306 309
* 748 1
+ 21308 252
= 21309 309
imp 21310 204
imp 21307 21311
imp 21305 21312
all 21313
= 2231 1943
imp 21315 89
all 21316
imp 21317 89
+ 3401 252
= 21319 400
* 1941 1
+ 21321 17
= 21322 400
imp 21323 204
imp 21320 21324
imp 21318 21325
all 21326
all 21327
= 563 4755
imp 21329 89
all 21330
imp 21331 89
+ 1944 112
= 21333 511
* 1943 1
+ 21335 17
= 21336 511
imp 21337 204
imp 21334 21338
imp 21332 21339
all 21340
all 21341
all 21342
all 8838
spec 610 252 2509
spec 21344 127 21345
spec 21343 17 21346
spec 21328 112 21347
spec 21314 1 21348
spec 21301 5 21349
mp 21290 21350 2509
mp 602 21351 2509
mp 599 21352 2509
mp 108 3271 21353
= 1567 748
imp 21355 89
all 21356
imp 21357 89
= 21281 395
= 21284 395
imp 21360 451
imp 21359 21361
imp 21358 21362
= 2231 1941
imp 21364 89
all 21365
imp 21366 89
+ 1459 252
= 21368 309
+ 21308 127
= 21370 309
imp 21371 204
imp 21369 21372
imp 21367 21373
all 21374
= 1942 1943
imp 21376 89
all 21377
imp 21378 89
+ 3401 395
= 21380 400
imp 21381 21324
imp 21379 21382
all 21383
all 21384
spec 21343 112 21346
spec 21385 17 21386
spec 21375 5 21387
spec 21363 1 21388
mp 597 21389 2509
mp 599 21390 2509
mp 602 21391 2509
mp 204 21354 21392
subst 1710 5 1 21393 3000
subst 3790 1 5 21394 3860
refl 20912
law 21396
subst 21286 5 1 21395 21397
= 1 21295
refl 601
law 21400
subst 21399 601 252 2509 21401
subst 21283 601 20912 21398 21402
subst 21282 252 20912 21403 2509
mp 21276 21280 21404
mp 7296 2509 21405
intro 21406
gen 21407
mp 21275 2509 21408
intro 21409
dne 21410
mp 37 2509 21411
intro 21412
gen 21413
mp 620 2509 21414
intro 21415
dne 21416
intro 21417
mp 633 2509 2509
intro 21419
intro 21420
mp 635 2509 21421
intro 21422
dne 21423
mp 633 21418 21424
intro 21425
mp 635 2509 20987
intro 21427
dne 21428
mp 628 21426 21429
intro 21430
mp 636 21431 2509
intro 21432
mp 621 2509 2509
intro 21434
intro 21435
mp 623 2509 21436
intro 21437
dne 21438
mp 621 21433 21439
intro 21440
intro 9164
intro 21442
mp 623 2509 21443
intro 21444
dne 21445
mp 615 21441 21446
intro 21447
mp 624 21448 2509
intro 21449
intro 21450
gen 21451
gen 21452
gen 21453
gen 21454
mp 642 21273 21455
intro 21456
s 21281
+ 21458 1
= 21459 21281
imp 21460 89
all 21461
imp 21462 89
spec 181 598 2509
+ 21295 1
= 21465 21281
imp 21466 89
all 21467
imp 21468 89
= 21459 21295
imp 21470 89
all 21471
imp 21472 89
+ 20588 252
s 21474
+ 21475 1
+ 20118 127
= 21476 21477
imp 21478 89
all 21479
imp 21480 89
+ 21477 1
= 21482 5
imp 21483 89
all 21484
imp 21485 89
= 21476 5
imp 21487 89
all 21488
imp 21489 89
imp 21486 21490
imp 21481 21491
* 1941 127
+ 21493 395
s 21494
+ 21495 1
= 21496 17
imp 21497 89
all 21498
imp 21499 89
= 21496 5
imp 21501 89
all 21502
imp 21503 89
imp 108 21504
imp 21500 21505
all 21506
s 598
spec 125 21508 2509
spec 21507 601 21509
spec 21492 598 21510
+ 18445 531
+ 21512 1
= 21513 21295
imp 21514 89
all 21515
imp 21516 89
= 21459 21512
imp 21518 89
all 21519
imp 21520 89
+ 20588 748
= 21476 21522
imp 21523 89
all 21524
imp 21525 89
+ 21522 1
= 21527 5
imp 21528 89
all 21529
imp 21530 89
imp 21531 21490
imp 21526 21532
spec 21507 20948 21509
spec 21533 601 21534
+ 18445 420
+ 21536 1
= 21537 21512
imp 21538 89
all 21539
imp 21540 89
= 21459 21536
imp 21542 89
all 21543
imp 21544 89
+ 20588 531
= 21476 21546
imp 21547 89
all 21548
imp 21549 89
+ 21546 1
= 21551 5
imp 21552 89
all 21553
imp 21554 89
imp 21555 21490
imp 21550 21556
+ 421 329
spec 21507 21558 21509
spec 21557 20948 21559
= 21508 21558
= 21458 1
imp 21562 21490
spec 110 21508 2509
spec 21563 21558 21564
= 1 21536
addS 421 112
law 21567
refl 21558
law 21569
subst 21566 21558 21508 21568 21570
mp 21561 21565 21571
mp 21545 21560 21572
+ 18445 1
= 21574 18445
imp 21575 89
all 21576
imp 21577 89
+ 20588 1
= 21579 20588
imp 21580 89
all 21581
imp 21582 89
+ 20588 5
= 21551 21584
imp 21585 89
all 21586
imp 21587 89
imp 3350 21588
imp 21583 21589
+ 21493 1
= 21591 21493
imp 21592 89
all 21593
imp 21594 89
+ 21493 17
+ 21596 1
+ 21493 5
= 21597 21598
imp 21599 89
all 21600
imp 21601 89
imp 108 21602
imp 21595 21603
all 21604
+ 13177 1
= 21606 112
imp 21607 89
all 21608
imp 21609 89
+ 13177 17
+ 21611 1
= 21612 135
imp 21613 89
all 21614
imp 21615 89
imp 108 21616
imp 21610 21617
all 21618
all 21619
spec 144 421 2509
spec 21620 421 21621
spec 21605 329 21622
spec 21590 420 21623
spec 92 421 2509
mp 21578 21624 21625
mp 597 21626 2509
mp 21541 21573 21627
mp 21521 21535 21628
+ 532 1
= 21630 21295
imp 21631 89
all 21632
imp 21633 89
= 21513 532
imp 21635 89
all 21636
imp 21637 89
= 21527 20118
imp 21639 89
all 21640
imp 21641 89
= 20119 5
imp 21643 89
all 21644
imp 21645 89
imp 21646 21531
imp 21642 21647
+ 21493 1941
+ 21649 1
= 21650 17
imp 21651 89
all 21652
imp 21653 89
= 21650 5
imp 21655 89
all 21656
imp 21657 89
imp 108 21658
imp 21654 21659
all 21660
spec 125 20948 2509
spec 21661 600 21662
spec 21648 601 21663
* 531 168
+ 21665 1
= 21666 532
imp 21667 89
all 21668
imp 21669 89
= 21513 21665
imp 21671 89
all 21672
imp 21673 89
* 748 329
= 21527 21675
imp 21676 89
all 21677
imp 21678 89
+ 21675 1
= 21680 5
imp 21681 89
all 21682
imp 21683 89
imp 21684 21531
imp 21679 21685
spec 21661 20944 21662
spec 21686 600 21687
= 20948 20944
= 21512 1
imp 21690 21531
spec 110 20948 2509
spec 21691 20944 21692
= 1 21665
mulS 420 5
law 21695
refl 20944
law 21697
subst 21694 20944 20948 21696 21698
mp 21689 21693 21699
mp 21674 21688 21700
= 21680 1459
imp 21702 89
all 21703
imp 21704 89
imp 3641 21705
imp 20587 21706
= 1942 1941
imp 21708 89
all 21709
imp 21710 89
= 20128 3401
imp 21712 89
all 21713
imp 21714 89
imp 108 21715
imp 21711 21716
all 21717
= 2077 112
imp 21719 89
all 21720
imp 21721 89
* 1943 17
+ 21723 1
= 21724 148
imp 21725 89
all 21726
imp 21727 89
imp 108 21728
imp 21722 21729
all 21730
all 21731
spec 157 420 2509
spec 21732 420 21733
spec 21718 6 21734
spec 21707 1 21735
mp 20583 21736 20621
mp 186 21737 2509
mp 21670 21701 21738
mp 21638 21664 21739
= 601 601
spec 21632 17 2509
mp 21741 21742 21401
intro 21743
mp 21634 21740 21744
mp 21517 21629 21745
mp 21473 21511 21746
= 601 598
= 21295 1
imp 21749 21486
spec 110 601 2509
spec 21750 598 21751
= 1 21281
refl 598
law 21754
subst 21753 598 252 2509 21755
subst 21749 252 598 21756 2509
mp 21748 21752 21757
mp 21469 21747 21758
mp 21463 21464 21759
intro 21760
mp 186 21761 8080
intro 21762
dne 21763
intro 21764
intro 21765
intro 21766
gen 21767
gen 21768
gen 21769
gen 21770
gen 21771
gen 21772
mp 611 21457 21773
intro 21774
imp 3158 1253
imp 1510 21776
spec 4106 112 4107
spec 21777 51 21778
mp 495 21779 2509
mp 503 21780 2509
mp 2369 11777 21781
intro 21782
dne 21783
intro 21784
mp 504 2509 21785
= 113 0
imp 21787 89
all 21788
imp 21789 89
spec 9510 0 9511
mp 499 21791 2509
imp 2983 1117
spec 110 17 2509
spec 21793 0 21794
mp 505 21795 2509
mp 21790 21792 21796
mp 1302 11800 21797
intro 21798
dne 21799
intro 21800
mp 506 2509 21801
spec 574 1 2509
mp 456 14126 2509
intro 21804
mp 459 12401 21805
intro 21806
mp 462 21803 21807
intro 21808
intro 21809
intro 21810
mp 578 21802 21811
intro 21812
mp 581 21786 21813
intro 21814
intro 21815
intro 21816
intro 21817
intro 21818
intro 21819
gen 21820
gen 21821
gen 21822
gen 21823
mp 593 21775 21824
intro 21825
mp 186 2509 8080
intro 21827
dne 21828
intro 21829
gen 21830
gen 21831
mp 491 21826 21832
intro 21833
imp 3790 89
spec 209 5 17137
mp 204 21836 11608
spec 19545 1 19546
subst 3790 1 5 2509 3860
mp 104 21838 21839
mp 108 2509 21840
intro 21841
mp 21835 21837 21842
intro 21843
gen 21844
gen 21845
mp 487 21834 21846
intro 21847
gen 4489
mp 484 21848 21849
intro 21850
mp 470 2509 2509
intro 21852
intro 21853
mp 472 2509 21854
intro 21855
dne 21856
mp 467 2509 2509
intro 21858
intro 21859
mp 469 21857 21860
intro 21861
dne 21862
mp 383 21863 2509
mp 387 21864 2509
intro 21865
intro 21866
intro 21867
gen 21868
gen 21869
gen 21870
mp 479 21851 21871
intro 21872
imp 709 276
imp 21874 89
imp 21875 89
imp 232 21876
imp 21877 89
imp 21878 89
all 21879
imp 21880 89
imp 21881 89
all 21882
imp 21883 89
= 7 4279
imp 21885 89
all 21886
imp 21887 89
imp 21888 89
imp 308 21889
imp 21890 89
imp 21891 89
imp 21884 21892
imp 21893 89
spec 366 51 2509
spec 287 5 2509
mp 21884 2509 21896
= 1 4279
refl 218
law 21899
subst 21898 218 5 16743 21900
subst 186 5 218 21901 2509
mp 21888 14029 21902
intro 21903
mp 21891 21897 21904
intro 21905
mp 21894 21895 21906
intro 21907
intro 21908
intro 21909
mp 370 11776 21910
intro 21911
mp 373 11775 21912
intro 21913
intro 21914
gen 21915
gen 21916
mp 379 21873 21917
intro 21918
= 51 225
imp 21920 89
all 21921
imp 21922 89
imp 21923 89
imp 223 21924
imp 21925 89
= 51 244
imp 21927 89
all 21928
imp 21929 89
imp 21930 89
imp 242 21931
imp 21932 89
s 452
+ 21934 1
= 21935 258
imp 21936 89
all 21937
imp 21938 89
+ 263 452
= 51 21940
imp 21941 89
all 21942
imp 21943 89
imp 21944 89
imp 21939 21945
imp 21946 89
imp 21933 21947
imp 236 21948
all 21949
all 21950
imp 21926 89
imp 21951 21952
imp 21953 89
imp 21954 89
imp 21926 21955
imp 21956 89
imp 21957 89
all 21958
imp 21959 89
spec 285 51 2509
s 4119
= 217 21962
imp 21963 89
all 21964
imp 21965 89
* 1 21962
+ 21967 51
= 51 21968
imp 21969 89
all 21970
imp 21971 89
imp 21972 89
imp 21966 21973
imp 21974 89
* 168 51
s 21976
= 7 21977
imp 21978 89
all 21979
imp 21980 89
* 1 21977
+ 21982 5
= 51 21983
imp 21984 89
all 21985
imp 21986 89
imp 21987 89
imp 21981 21988
imp 21989 89
+ 19976 1
* 256 51
s 21992
= 21991 21993
imp 21994 89
all 21995
imp 21996 89
* 1 21993
+ 21998 355
= 51 21999
imp 22000 89
all 22001
imp 22002 89
imp 22003 89
imp 21997 22004
imp 22005 89
imp 21990 22006
imp 236 22007
all 22008
all 22009
imp 21975 89
imp 22010 22011
imp 22012 89
imp 22013 89
imp 21975 22014
imp 22015 89
spec 21958 51 2509
+ 216 0
= 22018 21962
spec 21964 0 2509
= 22018 1
= 1 21962
= 21962 1
= 21962 193
refl 21962
law 22025
subst 22024 4119 51 4124 22026
subst 22023 216 3195 3216 22027
subst 22022 21962 3195 22028 22026
+ 3195 0
add0 3195
law 22031
= 22018 2699
refl 22018
law 22034
subst 22033 216 3195 3216 22035
subst 22021 22030 3195 22032 22036
subst 22021 3195 21962 22029 22037
mp 22019 22020 22038
intro 22039
mp 21966 2509 22040
* 0 21962
+ 22042 51
= 51 22043
spec 21970 0 2509
= 1 22043
= 22043 1
+ 0 51
spec 3 51 2509
= 22043 2349
= 22042 1
* 0 3195
spec 49 3195 2509
= 22042 48
refl 22042
law 22055
subst 22054 21962 3195 22028 22056
subst 22051 22052 0 22053 22057
refl 22043
law 22059
subst 22050 22042 0 22058 22060
subst 22047 22048 51 22049 22061
subst 22046 22043 51 22062 22060
mp 22044 22045 22063
intro 22064
mp 21972 22041 22065
intro 22066
mp 21975 2509 22067
mp 22010 2509 14121
mp 21975 22069 22067
intro 22070
mp 22013 22068 22071
intro 22072
mp 22016 22017 22073
intro 22074
mp 21960 21961 22075
intro 22076
gen 22077
mp 288 21919 22078
intro 22079
spec 9413 1 9414
spec 16923 5 22081
spec 13001 1 13002
mp 108 22083 2509
mp 187 22084 2509
mp 186 22082 22085
mp 204 22086 2509
mp 9407 9408 22087
intro 22088
dne 22089
intro 22090
intro 22091
gen 22092
gen 22093
mp 215 22080 22094
intro 22095
spec 838 1 2509
+ 420 5
= 22098 1
= 1 133
refl 135
law 22101
subst 22100 135 17 2509 22102
subst 1691 17 135 22103 2649
= 22098 128
+ 51 8258
+ 112 193
+ 127 6
= 1 22108
= 22108 1
+ 127 2658
= 22111 1
+ 51 8220
= 22113 304
spec 15746 1 15747
refl 10875
law 22116
subst 22114 113 8258 22115 22117
+ 127 304
+ 51 128
= 22119 22120
spec 15758 51 15759
spec 22121 1 22122
subst 22112 10875 22106 22118 22123
= 22108 128
refl 22107
law 22126
subst 22125 193 304 2715 22127
subst 22110 10874 22106 22124 22128
subst 22109 22107 22106 22129 22127
+ 10823 1
+ 10872 5
= 22132 1
+ 10872 1
= 22134 22120
spec 2672 112 2673
spec 22135 1 22136
subst 22133 10875 22106 22118 22137
= 22098 13
refl 330
law 22140
subst 22139 329 10823 16330 22141
subst 22099 22131 22106 22138 22142
subst 22099 22106 22107 22130 22143
subst 22105 193 5 9113 22144
subst 22099 135 17 22104 22145
mp 1589 22097 22146
intro 22147
mp 840 2509 22148
intro 22149
gen 22150
mp 196 11665 22151
intro 22152
dne 22153
mp 1592 2509 22154
intro 22155
= 112 113
subst 22157 0 1 6908 10581
subst 2983 25 5 2509 22158
mp 37 2509 22159
intro 22160
dne 22161
mp 1592 2509 22162
intro 22163
mp 192 22156 22164
intro 22165
dne 22166
mp 1592 2509 22167
intro 22168
gen 22169
mp 107 2509 22170
intro 22171
dne 22172
intro 22173
intro 22174
gen 22175
gen 22176
mp 211 22096 22177
intro 22178
= 8 168
imp 22180 89
all 22181
imp 22182 89
imp 488 22183
all 22184
imp 206 22185
all 22186
imp 97 89
imp 22188 1306
all 22189
ind 206
mp 97 2509 4488
intro 22192
dne 22193
intro 22194
gen 22195
mp 22190 22191 22196
= 25 329
imp 22198 89
all 22199
imp 22200 89
spec 174 17 9520
spec 6841 1 2509
imp 1117 8771
spec 175 17 2509
spec 22204 1 22205
mp 121 22206 2509
subst 1596 193 5 9113 22207
mp 1592 2509 22208
intro 22209
mp 912 22203 22210
mp 451 22202 22211
subst 11963 193 5 9113 22212
mp 22201 2509 22213
intro 22214
gen 22215
mp 196 11665 22216
intro 22217
dne 22218
mp 22183 2509 22219
intro 22220
spec 97 6 2509
subst 1263 0 1 6908 22222
mp 22183 2509 22223
intro 22224
mp 192 22221 22225
intro 22226
dne 22227
intro 22228
gen 22229
intro 22230
gen 22231
mp 22187 22197 22232
mp 207 22179 22233
intro 22234
= 193 0
imp 22236 89
imp 3005 89
all 22238
imp 22239 89
imp 22237 22240
imp 198 22241
all 22242
imp 297 89
= 0 193
imp 22245 89
all 22246
imp 22247 89
imp 22244 22248
ind 198
mp 297 2509 3230
intro 22251
dne 22252
intro 22253
mp 22249 22250 22254
= 193 193
spec 22238 1 2509
mp 22256 22257 3127
intro 22258
intro 22259
intro 22260
gen 22261
mp 22243 22255 22262
mp 199 22235 22263
intro 22264
mp 186 22082 2509
spec 110 1 2509
spec 109 5 22267
subst 1710 5 1 2509 3000
mp 3790 22268 22269
mp 204 22266 22270
mp 9407 9408 22271
intro 22272
intro 22273
gen 22274
gen 22275
mp 190 22265 22276
intro 22277
nz 1
law 22279
+ 5 193
= 22281 2701
+ 1 6
= 22283 2699
imp 22284 1254
+ 1 168
= 22286 13
= 168 5
imp 22287 22288
all 22289
spec 46 193 2509
spec 22290 0 22291
spec 22285 5 22292
+ 17 6
= 22294 1
= 1 8293
refl 2701
law 22297
subst 22296 2701 5 8297 22298
subst 17836 5 2701 22299 2509
+ 17 2658
= 22301 1
+ 17 304
= 22303 17845
spec 15600 51 15601
spec 22304 1 22305
subst 22302 2670 17833 17843 22306
= 22294 25
refl 22281
law 22309
subst 22308 193 304 2715 22310
subst 22295 16784 17833 22307 22311
subst 22295 17833 7 17855 22312
subst 22295 7 2701 22300 22313
mp 22282 22293 22314
mp 22236 22280 22315
mp 89 2509 22316
intro 22317
gen 22318
mp 179 2509 22319
intro 22320
dne 22321
intro 22322
gen 22323
mp 182 22278 22324
intro 22325
spec 8794 1 2509
= 8382 193
subst 9314 25 5 2509 9317
subst 1710 5 25 22329 3000
= 8382 1
+ 51 42
s 25
= 1 8383
= 8383 1
+ 42 51
+ 9253 51
= 22337 1
+ 1 8254
spec 16785 17 16787
+ 1 4543
+ 5 10849
= 22342 8
refl 22341
law 22344
subst 22343 4543 8254 10848 22345
= 9254 15598
spec 22 17 15309
spec 22347 51 22348
subst 22338 22341 22339 22346 22349
subst 22338 22339 22332 22340 22350
s 42
= 1 22337
+ 42 0
s 22354
+ 9253 0
s 22356
= 22357 193
add0 42
law 22359
refl 22355
law 22361
subst 22358 22354 42 22360 22362
addS 42 0
law 22364
subst 22338 22355 22352 22363 22365
refl 22336
law 22367
subst 22353 22336 22352 22366 22368
= 8383 193
refl 22333
law 22371
subst 22370 25 42 9315 22372
subst 22335 22352 22336 22369 22373
subst 22335 22336 22332 22351 22374
subst 22334 22333 22332 22375 22372
+ 10823 5
= 22377 1
+ 51 135
= 22379 304
refl 17845
law 22381
subst 22380 25 42 9315 22382
= 22131 10875
spec 2672 17 2673
spec 22384 1 22385
subst 22378 17845 22332 22383 22386
= 8382 13
refl 169
law 22389
subst 22388 168 8254 10863 22390
subst 22331 17844 22332 22387 22391
subst 22331 22332 22333 22376 22392
subst 22328 25 5 22330 22393
mp 170 22327 22394
intro 22395
mp 8796 2509 22396
intro 22397
gen 22398
mp 107 2509 22399
intro 22400
dne 22401
intro 22402
gen 22403
gen 22404
mp 176 22326 22405
intro 22406
spec 130 1 2509
+ 113 5
= 22409 18
= 10895 113
= 8220 112
imp 22411 22412
= 13577 8
= 13576 5
imp 22414 22415
all 22416
spec 40 113 2509
spec 22417 17 22418
spec 22413 5 22419
+ 8220 17
= 22421 1
+ 1 9253
+ 133 5
= 1 22424
= 22424 1
+ 9276 5
= 22427 1
+ 5 8258
spec 32 112 15616
+ 17 8220
= 22431 25
refl 15598
law 22433
subst 22432 113 8258 22115 22434
+ 17 128
= 9277 22436
spec 15267 112 15268
spec 22437 1 22438
subst 22428 15598 22429 22435 22439
subst 22428 22429 22423 22430 22440
= 22424 13
spec 15746 5 15747
refl 159
law 22444
subst 22442 135 9253 22443 22445
subst 22426 9254 22423 22441 22446
subst 22425 159 22423 22447 22445
+ 8258 5
+ 5 127
+ 22450 17
= 22451 1
+ 1 135
+ 5 133
= 22454 8
refl 22453
law 22456
subst 22455 135 9253 22443 22457
+ 22450 1
= 22459 10878
spec 22 112 15309
spec 22460 5 22461
subst 22452 22453 22423 22458 22462
= 22421 42
refl 22409
law 22465
subst 22464 113 8258 22115 22466
subst 22422 22449 22423 22463 22467
subst 22422 22423 159 22448 22468
subst 22422 159 18 2509 22469
mp 22410 22420 22470
mp 114 22408 22471
intro 22472
mp 132 2509 22473
intro 22474
gen 22475
mp 162 2509 22476
intro 22477
dne 22478
intro 22479
gen 22480
gen 22481
gen 22482
mp 167 22407 22483
intro 22484
= 2272 146
imp 22486 89
all 22487
imp 22488 89
= 2138 1413
imp 22490 89
all 22491
imp 22492 89
+ 355 8282
+ 1413 22494
= 22495 146
spec 22491 22494 2509
+ 12521 64
+ 2137 22498
= 22499 798
= 1 15155
refl 1037
law 22502
subst 22501 1037 127 2509 22503
subst 8511 127 1037 22504 8916
* 15155 5
+ 12521 22506
+ 2137 22507
* 15155 1
= 22508 22509
= 1 8220
refl 113
law 22512
subst 22511 113 17 2509 22513
subst 1691 17 113 22514 2649
= 22508 1
+ 355 1219
+ 8969 22517
+ 64 22518
* 1037 113
* 15155 8220
= 1 22521
= 22521 1
+ 5 252
* 22524 8258
+ 17 395
* 22526 22450
= 22527 1
+ 64 355
+ 8969 1219
+ 22529 22530
+ 1307 12521
+ 691 12429
+ 22532 22533
= 22534 1
+ 355 22530
+ 64 22536
+ 12521 22533
+ 1307 22538
= 22539 8151
+ 12521 9591
+ 691 17291
= 22541 22542
spec 18265 8969 18266
spec 22543 1219 22544
refl 22537
law 22546
subst 22540 22536 22518 22545 22547
+ 22532 1
+ 1307 17291
= 22549 22550
spec 16115 355 16116
spec 22551 22530 22552
subst 22535 22537 22519 22548 22553
* 5 8258
* 252 8258
+ 22555 22556
* 17 22450
* 395 22450
+ 22558 22559
= 22560 1
+ 22529 22556
+ 22532 22559
= 22563 22549
= 22559 1
+ 5975 1413
+ 5839 2137
= 22567 1
+ 8969 1413
+ 691 2137
= 22570 9591
spec 15829 112 15830
refl 22569
law 22573
subst 22571 1413 1219 22572 22574
+ 1 2137
= 22567 22576
refl 22566
law 22578
subst 22577 5975 8969 15831 22579
subst 22568 22569 22530 22575 22580
* 395 8
+ 5839 15828
= 22582 22583
* 309 8
+ 6338 18409
= 22585 22586
all 22587
spec 74 252 2509
spec 22588 1 22589
spec 22584 112 22590
subst 22565 22566 22530 22581 22591
refl 22562
law 22593
subst 22564 22556 22530 22592 22594
+ 1 22559
= 22560 22596
= 22558 1
+ 59 355
+ 69 12521
= 22600 18102
refl 22599
law 22602
subst 22601 59 64 17343 22603
spec 15375 1 15376
spec 72 112 22605
subst 22598 22599 22529 22604 22606
refl 22557
law 22608
subst 22597 22555 22529 22607 22609
subst 22561 22562 22531 22595 22610
* 22526 1
+ 70 15828
= 22612 22613
* 135 1
+ 882 59
= 22615 22616
all 22617
spec 80 5 2509
spec 22618 252 22619
spec 22614 8258 22620
subst 22528 22557 22531 22611 22621
subst 22528 22531 22519 22554 22622
* 22524 113
* 22526 8220
= 22625 22612
refl 22624
law 22627
subst 22626 113 8258 22115 22628
* 1 8220
= 22521 22630
spec 15467 5 15468
refl 22520
law 22633
subst 22631 1037 22524 22632 22634
subst 22523 22624 22525 22629 22635
subst 22523 22525 22519 22623 22636
subst 22522 22520 22519 22637 22634
+ 8969 355
+ 64 22639
+ 1219 22640
+ 691 12521
+ 1307 22642
+ 12429 22643
= 22644 1
+ 1219 22639
+ 64 22646
+ 12429 22642
+ 1307 22648
= 22649 8151
= 22648 1
+ 1219 355
+ 8969 22652
+ 12429 12521
+ 691 22654
= 22655 9591
+ 12429 1
+ 1 12429
= 22657 22658
spec 15 1219 2509
spec 22659 355 22660
refl 22653
law 22662
subst 22656 22652 22517 22661 22663
+ 12429 9591
+ 691 22657
= 22665 22666
+ 12456 8
+ 12456 1
+ 5 22669
= 22668 22670
all 22671
spec 34 1219 2509
spec 22672 8969 22673
spec 22667 355 22674
subst 22651 22653 22518 22664 22675
refl 22647
law 22677
subst 22650 22646 22518 22676 22678
+ 12429 8151
+ 1307 22657
= 22680 22681
spec 22672 64 22673
spec 22682 22639 22683
subst 22645 22647 22519 22679 22684
* 1037 1
+ 355 22686
+ 1219 22687
+ 12429 22507
= 22689 22657
= 22507 1
+ 64 8969
+ 355 22692
+ 1307 691
+ 12521 22694
= 22695 1
+ 355 8969
+ 64 22697
+ 12521 691
+ 1307 22699
= 22700 8151
spec 18103 8969 18104
refl 22698
law 22703
subst 22701 22697 22639 22702 22704
+ 12521 8151
= 22706 22550
spec 18265 64 18266
spec 22707 8969 22708
subst 22696 22698 22640 22705 22709
= 22507 17291
= 22506 1
* 22524 1
* 22526 5
= 22714 1
+ 59 5975
+ 69 5839
= 22717 1
+ 64 5975
+ 1307 5839
= 22720 8151
refl 22719
law 22722
subst 22721 5975 8969 15831 22723
= 22717 15835
refl 22716
law 22726
subst 22725 59 64 17343 22727
subst 22718 22719 22692 22724 22728
spec 22614 1 22620
subst 22715 22716 22692 22729 22730
= 22506 64
refl 22686
law 22733
subst 22732 1037 22524 22632 22734
subst 22712 22713 22692 22731 22735
refl 22687
law 22737
subst 22711 22686 22692 22736 22738
subst 22691 22693 22640 22710 22739
refl 22688
law 22741
subst 22690 22687 22640 22740 22742
+ 1 22507
= 22508 22744
+ 1413 22687
refl 22746
law 22747
subst 22745 1413 1219 22572 22748
subst 22516 22688 22641 22743 22749
subst 22516 22641 22519 22685 22750
subst 22516 22519 22520 22638 22751
subst 22510 113 17 22515 22752
subst 22500 1037 127 22505 22753
mp 22496 22497 22754
intro 22755
mp 22493 2509 22756
intro 22757
gen 22758
mp 116 2509 22759
intro 22760
dne 22761
mp 22489 2509 22762
intro 22763
gen 22764
mp 131 2509 22765
intro 22766
dne 22767
intro 22768
intro 22769
gen 22770
gen 22771
gen 22772
gen 22773
mp 158 22485 22774
intro 22775
= 9331 133
imp 22777 89
all 22778
imp 22779 89
+ 1416 1
= 22781 8351
imp 22782 89
all 22783
imp 22784 89
+ 8351 8
= 22786 133
spec 22783 8 2509
+ 1416 18
= 22789 8258
+ 15155 1
= 22789 22791
= 22789 1
+ 5 9293
+ 1 22794
+ 1037 113
+ 15155 8220
= 1 22797
= 22797 1
+ 22524 8258
+ 22526 22450
= 22801 1
+ 1 9293
+ 5 22803
spec 32 9293 15616
+ 252 8258
+ 5 22806
+ 395 22450
+ 17 22808
= 22809 25
= 22808 1
+ 1 8351
+ 5 1416
= 22813 8
spec 15467 112 15468
refl 22812
law 22816
subst 22814 8351 9293 22815 22817
+ 309 8
+ 5 2878
= 22819 22820
all 22821
spec 34 252 2509
spec 22822 1 22823
spec 10840 112 22824
subst 22811 22812 22803 22818 22825
refl 22807
law 22827
subst 22810 22806 22803 22826 22828
+ 22526 1
+ 17 2099
= 22830 22831
spec 15267 252 15268
spec 22832 8258 22833
subst 22802 22807 22804 22829 22834
subst 22802 22804 22795 22805 22835
+ 22524 113
+ 22526 8220
= 22838 22830
refl 22837
law 22840
subst 22839 113 8258 22115 22841
+ 1 8220
= 22797 22843
refl 22796
law 22845
subst 22844 1037 22524 22632 22846
subst 22799 22837 22800 22842 22847
subst 22799 22800 22795 22836 22848
subst 22798 22796 22795 22849 22846
+ 9293 13
+ 127 395
+ 22852 9292
= 22853 1
+ 1 22524
+ 112 22855
+ 5 22526
+ 127 22857
= 22858 1
+ 112 22524
+ 1 22860
+ 127 22526
+ 5 22862
= 22863 8
+ 127 25
= 22865 22436
spec 15758 5 15759
spec 22866 252 22867
refl 22861
law 22869
subst 22864 22860 22794 22868 22870
spec 10879 22524 15766
subst 22859 22861 22795 22871 22872
+ 252 13
+ 112 22874
+ 395 9292
+ 127 22876
= 22877 128
= 22876 1
+ 1 1037
+ 5 15155
= 22881 8
refl 22880
law 22883
subst 22882 1037 22524 22632 22884
spec 10840 5 22824
subst 22879 22880 22855 22885 22886
refl 22875
law 22888
subst 22878 22874 22855 22887 22889
+ 22852 1
+ 127 2099
= 22891 22892
+ 1037 1
= 22894 15755
all 22895
spec 23 112 2509
spec 22896 252 22897
spec 22893 13 22898
subst 22854 22875 22856 22890 22899
subst 22854 22856 22795 22873 22900
+ 9293 8
+ 22852 18
= 22903 22891
refl 22902
law 22905
subst 22904 8 13 15558 22906
+ 1 18
= 22789 22908
refl 22786
law 22910
subst 22909 8351 9293 22815 22911
subst 22793 22902 22851 22907 22912
subst 22793 22851 22795 22901 22913
subst 22793 22795 22796 22850 22914
subst 22792 113 17 22515 22915
subst 22790 1037 127 22505 22916
mp 22787 22788 22917
intro 22918
mp 22785 2509 22919
intro 22920
gen 22921
mp 116 2509 22922
intro 22923
dne 22924
mp 22780 2509 22925
intro 22926
gen 22927
mp 131 2509 22928
intro 22929
dne 22930
intro 22931
intro 22932
gen 22933
gen 22934
gen 22935
gen 22936
mp 145 22776 22937
intro 22938
= 10877 17
spec 8785 8 2509
+ 252 18
= 22942 1
= 22942 13
= 1 13576
subst 22945 8220 112 2509 13705
subst 3155 112 8220 22946 3186
+ 1 22450
+ 13576 5
= 1 22949
= 22949 1
+ 13867 5
= 22952 1
+ 5 3243
spec 32 127 15616
+ 17 1037
= 22956 25
spec 10829 1 10830
refl 10878
law 22959
subst 22957 128 3243 22958 22960
+ 13867 1
+ 17 1511
= 22962 22963
spec 15267 127 15268
spec 22964 1 22965
subst 22953 10878 22954 22961 22966
subst 22953 22954 22948 22955 22967
= 22949 13
spec 10829 5 10830
refl 10895
law 22971
subst 22969 8220 22450 22970 22972
subst 22951 22459 22948 22968 22973
subst 22950 10895 22948 22974 22972
+ 127 13
+ 252 9292
= 22977 1
+ 5 13576
= 22979 8
refl 22843
law 22981
subst 22980 8220 22450 22970 22982
spec 10841 1 10842
spec 15757 5 22984
subst 22978 22843 22948 22983 22985
= 22942 1511
refl 10877
law 22988
subst 22987 8 13 15558 22989
subst 22943 22976 22948 22986 22990
subst 22943 22948 10895 22975 22991
subst 22944 8220 112 22947 22992
subst 22943 113 17 22515 22993
mp 22940 22941 22994
intro 22995
mp 8787 2509 22996
intro 22997
gen 22998
mp 116 2509 22999
intro 23000
dne 23001
mp 4531 2509 23002
intro 23003
gen 23004
mp 116 2509 23005
intro 23006
dne 23007
intro 23008
intro 23009
gen 23010
gen 23011
gen 23012
mp 126 22939 23013
intro 23014
spec 106 0 2509
= 8293 1
subst 23017 5 1 2509 8297
mp 11643 23016 23018
intro 23019
intro 23020
gen 23021
gen 23022
mp 111 23015 23023
intro 23024
= 2349 193
spec 100 51 2509
= 1 6
subst 23028 193 304 2715 3127
subst 2698 304 193 23029 2665
mp 23026 23027 23030
intro 23031
gen 23032
mp 103 23025 23033
intro 23034
spec 95 1 2509
mp 3 23036 8607
intro 23037
gen 23038
mp 98 23035 23039
intro 23040
= 2699 1
spec 90 0 2509
mp 23042 23043 2705
intro 23044
gen 23045
mp 93 23041 23046
intro 23047
* 69 193
* 5 193
* 17 23050
= 23049 23051
imp 84 23052
all 23053
* 59 0
* 5 3199
= 23055 23056
ind 84
* 69 0
= 23059 1
= 7168 70
= 1 7239
mul0 1
law 23063
refl 3199
law 23065
subst 23062 3199 0 23064 23066
refl 7239
law 23068
subst 23061 0 3199 23067 23069
= 1 7168
subst 23071 7239 0 7251 23069
subst 3170 7239 23056 23070 23072
mul0 59
law 23074
subst 23060 0 23056 23073 23075
mp 23057 23058 23076
* 934 6
= 23078 1
+ 82 69
* 934 5
+ 23081 934
= 23082 1
+ 83 69
+ 18516 934
= 23085 1
+ 59 5
* 17 23087
+ 69 17
* 112 23089
= 23090 882
= 1 1813
mulS 5 1
law 23093
refl 23050
law 23095
subst 23092 23050 23087 23094 23096
refl 23088
law 23098
subst 23091 23087 23050 23097 23099
= 1 23090
* 112 1677
+ 18516 882
= 23102 23103
spec 8285 59 8286
spec 23104 5 23105
subst 23101 23088 23084 23106 23099
subst 23086 23088 23051 23100 23107
= 23082 8271
refl 23080
law 23110
subst 23109 82 83 2509 23111
subst 23083 23084 23051 23108 23112
mulS 69 1
law 23114
subst 23079 23080 23051 23113 23115
intro 23116
gen 23117
mp 23054 23077 23118
gen 23119
gen 23120
mp 87 23048 23121
intro 23122
* 8227 5
= 23124 1
* 1 18
* 5 8227
= 23127 1
+ 8611 64
+ 355 1307
= 23130 1
+ 70 64
+ 148 1307
= 23133 1823
spec 66 1 2509
spec 65 5 23135
refl 23132
law 23137
subst 23134 64 59 23136 23138
= 23130 8141
spec 65 17 23135
refl 23129
law 23142
subst 23140 8611 70 23141 23143
subst 23131 23132 77 23139 23144
* 5 113
+ 355 59
= 23146 23147
spec 73 17 15411
spec 23148 5 23149
subst 23128 23129 77 23145 23150
* 8227 1
* 1 8227
= 23152 23153
spec 66 18 2509
spec 23154 1 23155
subst 23125 23126 77 23151 23156
gen 23157
gen 23158
gen 23159
mp 81 23123 23160
intro 23161
* 17 22281
* 17 193
+ 69 23164
= 23163 23165
imp 72 23166
all 23167
* 5 2699
+ 59 7239
= 23169 23170
ind 72
* 17 2701
= 23173 1
= 69 1
+ 59 0
+ 69 0
= 23177 1677
refl 23176
law 23179
subst 23178 0 7239 23072 23180
= 1 23177
add0 59
law 23183
subst 23182 23176 59 23184 23180
subst 23175 23176 23170 23181 23185
= 23173 70
refl 23169
law 23188
subst 23187 2699 1 2705 23189
subst 23174 59 23170 23186 23190
mp 23171 23172 23191
* 112 22294
= 23193 1
* 17 9
s 18
* 112 23196
= 23197 1
+ 68 17
* 112 18
+ 23200 112
= 23201 1
+ 71 17
+ 934 148
+ 23204 112
= 23205 1
+ 70 17
+ 69 23207
+ 148 112
+ 934 23209
= 23210 1766
* 112 6
= 1 23212
mulS 17 1
law 23214
refl 23164
law 23216
subst 23213 23164 23207 23215 23217
refl 23208
law 23219
subst 23211 23207 23164 23218 23220
+ 23204 1
+ 934 1823
= 23222 23223
+ 7298 1
+ 1733 8
= 23225 23226
all 23227
spec 23 69 2509
spec 23228 70 23229
spec 23224 17 23230
subst 23206 23208 23165 23221 23231
= 23201 8258
refl 23199
law 23234
subst 23233 68 71 2509 23235
subst 23202 23203 23165 23232 23236
mulS 17 8
law 23238
subst 23198 23199 23165 23237 23239
= 23193 882
addS 5 1
law 23242
refl 23163
law 23244
subst 23241 22281 9 23243 23245
subst 23194 23195 23165 23240 23246
intro 23247
gen 23248
mp 23168 23192 23249
gen 23250
gen 23251
mp 75 23162 23252
intro 23253
= 23050 20697
imp 65 23255
all 23256
= 3199 48
ind 65
= 7239 1
= 1 8609
spec 49 1 2509
refl 48
law 23263
subst 23261 48 0 23262 23264
subst 23260 0 48 23265 23064
mp 23258 23259 23266
= 1813 1
= 23089 1
+ 64 5
* 6 17
= 1 23271
spec 62 1 2509
spec 61 5 23273
refl 20697
law 23275
subst 23272 20697 23270 23274 23276
= 23089 42
refl 23087
law 23279
subst 23278 59 64 2509 23280
subst 23269 23270 20697 23277 23281
subst 23268 23087 20697 23282 23094
intro 23283
gen 23284
mp 23257 23267 23285
gen 23286
mp 67 23254 23287
intro 23288
* 6 193
+ 23050 193
= 23290 23291
imp 61 23292
all 23293
+ 3199 0
= 20832 23295
ind 61
= 20836 1
= 1 7240
add0 3199
law 23300
refl 23295
law 23302
subst 23299 23295 3199 23301 23303
subst 3170 3199 23295 23304 23067
subst 23298 0 23295 23305 20840
mp 23296 23297 23306
* 168 6
= 23308 1
+ 8809 168
= 23310 1
+ 60 6
+ 69 5
+ 23313 168
= 23314 1
+ 60 5
s 23316
+ 23313 17
s 23318
= 23319 1
+ 23087 1
s 23321
+ 23089 5
s 23323
= 23324 1
+ 23087 193
+ 23089 6
= 23327 22283
refl 23326
law 23329
subst 23328 23087 23050 23097 23330
= 1 23327
addS 23087 1
law 23333
subst 23332 23326 23322 23334 23330
subst 23325 23326 23291 23331 23335
= 23319 193
+ 23313 1
+ 1677 5
= 23338 23339
+ 1020 1
+ 1766 5
= 23341 23342
all 23343
spec 29 59 2509
spec 23344 1 23345
spec 23340 5 23346
refl 23317
law 23348
subst 23337 23316 23321 23347 23349
subst 23320 23322 23291 23336 23350
addS 60 5
law 23352
subst 23315 23317 23291 23351 23353
= 23310 22286
subst 23355 58 60 2509 20958
subst 23311 23312 23291 23354 23356
mulS 6 1
law 23358
subst 23309 20956 23291 23357 23359
intro 23360
gen 23361
mp 23294 23307 23362
gen 23363
mp 63 23289 23364
intro 23365
* 51 193
= 23367 193
imp 56 23368
all 23369
* 51 0
= 23371 0
ind 56
mul0 51
law 23374
mp 23372 23373 23375
* 51 6
= 23377 1
+ 55 51
+ 218 51
= 23380 1
+ 55 0
s 23382
+ 218 0
s 23384
= 23385 1
subst 19816 55 1 2509 19818
= 23385 193
add0 55
law 23389
refl 23383
law 23391
subst 23388 23382 55 23390 23392
subst 23386 19809 193 23387 23393
addS 55 0
law 23395
subst 23381 23383 193 23394 23396
mulS 51 1
law 23398
subst 23378 23379 193 23397 23399
intro 23400
gen 23401
mp 23370 23376 23402
mp 57 23366 23403
intro 23404
= 15359 1
+ 3199 1
+ 7239 5
= 23408 1
= 23408 13
refl 23407
law 23411
subst 23410 3199 0 23064 23412
subst 23409 2 1 8607 23413
mulS 1 0
law 23415
subst 23406 23407 1 23414 23416
gen 23417
mp 54 23405 23418
intro 23419
* 0 193
= 23421 0
imp 49 23422
all 23423
* 0 0
= 23425 0
ind 49
mul0 0
law 23428
mp 23426 23427 23429
* 0 6
= 23431 1
+ 48 0
+ 8609 0
= 23434 1
add0 48
law 23436
subst 23435 48 0 2509 23437
mulS 0 1
law 23439
subst 23432 23433 0 23438 23440
intro 23441
gen 23442
mp 23424 23430 23443
mp 50 23420 23444
intro 23445
= 113 25
imp 23447 7296
= 128 8
imp 23449 8660
all 23450
spec 40 17 2509
spec 23451 5 23452
spec 23448 1 23453
= 135 1
spec 14 5 2664
subst 9310 13 8 23456 2509
subst 23455 42 8 23457 9315
mp 36 23454 23458
intro 23459
gen 23460
gen 23461
gen 23462
mp 47 23446 23463
intro 23464
+ 17 193
= 23466 22281
imp 23467 37
imp 38 23468
all 23469
= 2701 2699
imp 23471 104
ind 38
subst 23017 2699 1 2705 2509
subst 1750 2701 1 23474 22299
intro 23475
mp 23472 23473 23476
= 22333 9
inj 25 8
law 23479
+ 112 6
= 23481 1
subst 23482 22281 9 23243 2509
= 1 23481
addS 17 1
law 23485
refl 23466
law 23487
subst 23484 23466 22333 23486 23488
subst 22335 23466 9 23483 23489
mp 23478 23480 23490
mp 36 2509 23491
intro 23492
intro 23493
gen 23494
mp 23470 23477 23495
gen 23496
gen 23497
mp 41 23465 23498
intro 23499
+ 112 18
= 23501 1
+ 8227 5
= 23503 1
+ 9292 1
+ 9255 1
= 23506 16032
spec 15267 17 15268
spec 23507 1 23508
= 23503 13
refl 19
law 23511
subst 23510 18 9292 9351 23512
subst 23504 23505 31 23509 23513
= 1 23503
+ 8227 1
= 23516 16031
spec 10897 5 10898
spec 23517 1 23518
subst 23515 19 20 23519 23512
subst 23502 19 31 23514 23520
gen 23521
gen 23522
gen 23523
mp 35 23500 23524
intro 23525
+ 17 13
+ 135 17
= 1 23528
spec 10897 1 10898
spec 15266 5 23530
refl 26
law 23532
subst 23529 26 23527 23531 23533
= 23501 113
refl 20
law 23536
subst 23535 8 13 15558 23537
subst 23502 23527 26 23534 23538
subst 23504 20 26 23539 23519
gen 23540
gen 23541
gen 23542
mp 30 23526 23543
intro 23544
+ 18 193
+ 17 22281
= 23546 23547
imp 21 23548
all 23549
+ 8 0
+ 5 2699
= 23551 23552
ind 21
+ 18 0
= 23555 1
= 18 25
= 1 2701
refl 2699
law 23559
subst 23558 2699 1 2705 23560
refl 8
law 23562
subst 23557 1 2699 23561 23563
add0 8
law 23565
subst 23556 8 23552 23564 23566
mp 23553 23554 23567
+ 8227 6
= 23569 1
s 19
s 23503
= 23572 1
s 20
s 23501
= 23575 1
+ 17 9
+ 112 23196
= 23578 113
= 1 22294
subst 23580 22281 9 23243 22310
refl 23577
law 23582
subst 23579 9 22281 23581 23583
= 1 23578
addS 17 8
law 23586
subst 23585 23577 23574 23587 23583
subst 23576 23577 23547 23584 23588
= 23572 193
refl 23571
law 23591
subst 23590 19 20 2509 23592
subst 23573 23574 23547 23589 23593
addS 18 1
law 23595
subst 23570 23571 23547 23594 23596
intro 23597
gen 23598
mp 23550 23568 23599
gen 23600
gen 23601
mp 24 23545 23602
intro 23603
= 22281 17828
imp 14 23605
all 23606
= 2699 2
ind 14
+ 0 5
= 1 23610
refl 2
law 23612
subst 23611 2 1 8607 23613
subst 11643 1 2 23614 2705
mp 23608 23609 23615
= 23196 1
s 13
= 1 17831
spec 11 1 2509
spec 10 5 23620
subst 23619 17828 23618 23621 17860
= 23196 193
refl 9
law 23624
subst 23623 8 13 2509 23625
subst 23617 23618 17828 23622 23626
subst 22295 9 17828 23627 23243
intro 23628
gen 23629
mp 23607 23616 23630
gen 23631
mp 16 23604 23632
intro 23633
+ 6 193
s 22281
= 23635 23636
imp 10 23637
all 23638
+ 193 0
= 23640 2700
ind 10
+ 6 0
= 23643 1
subst 3005 1 2699 23561 3127
add0 193
law 23646
subst 23644 193 2700 23645 23647
mp 23641 23642 23648
+ 168 6
= 23650 1
s 7
s 17834
= 23653 1
s 9
s 23196
= 23656 193
refl 23655
law 23658
subst 23657 9 22281 23581 23659
= 23653 193
refl 23652
law 23662
subst 23661 7 9 2509 23663
subst 23654 23655 23636 23660 23664
addS 6 1
law 23666
subst 23651 23652 23636 23665 23667
intro 23668
gen 23669
mp 23639 23649 23670
gen 23671
mp 12 23634 23672
intro 23673
+ 0 193
= 23675 193
imp 3 23676
all 23677
= 3190 0
ind 3
mp 23679 23680 3192
+ 0 6
= 23682 1
s 2
s 23610
= 23685 193
refl 23684
law 23687
subst 23686 2 1 2509 23688
addS 0 1
law 23690
subst 23683 23684 193 23689 23691
intro 23692
gen 23693
mp 23678 23681 23694
mp 4 23674 23695"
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
noncomputable def part9 := take Peanis.Theory.pa part8.rest 11
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 9
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 11
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 6
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 2
theorem result13 : part13.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part13.rest := by decide +kernel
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
    (link Peanis.Theory.pa target part8.rest 11 result9
    (link Peanis.Theory.pa target part9.rest 9 result10
    (link Peanis.Theory.pa target part10.rest 11 result11
    (link Peanis.Theory.pa target part11.rest 6 result12
    (link Peanis.Theory.pa target part12.rest 2 result13 bodyOk))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((n0 + n2) = (Nat.succ 0)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) * n1) + n0) = 0) → False) → (∀ n2 : Nat, (∀ n3 : Nat, ((((((((Nat.succ (Nat.succ 0)) * n1) + n0) = 0) → (n2 = 0)) → (((((((Nat.succ (Nat.succ 0)) * n1) + n0) = 0) → False) → (∀ n4 : Nat, ((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ 0)) → False)) → False) → (n4 = 0)) → ((((((((Nat.succ (Nat.succ 0)) * n1) + n0) = 0) → (n4 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (((Nat.succ (Nat.succ 0)) * n1) + n0)) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * (Nat.succ (Nat.succ 0)))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, (((n5 + n6) = (((Nat.succ (Nat.succ 0)) * n1) + n0)) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ (((Nat.succ (Nat.succ 0)) * n1) + n0)) + n6) = (n5 * (Nat.succ (Nat.succ 0)))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → (n2 = (Nat.succ n4))))) → False)) → False) → (((((n1 = 0) → (n3 = 0)) → ((((n1 = 0) → False) → (∀ n4 : Nat, ((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ 0)) → False)) → False) → (n4 = 0)) → (((((n1 = 0) → (n4 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n1) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * (Nat.succ (Nat.succ 0)))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, (((n5 + n6) = n1) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ n1) + n6) = (n5 * (Nat.succ (Nat.succ 0)))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → (n3 = (Nat.succ n4))))) → False)) → False) → (n2 = (Nat.succ n3)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, ((n0 + n2) = (Nat.succ 0))) → ((((((Nat.succ (Nat.succ 0)) * n1) + n0) = 0) → False) → (∀ n2 : Nat, (∀ n3 : Nat, (((((((Nat.succ (Nat.succ 0)) * n1) + n0) = 0) → (n2 = 0)) ∧ ((((((Nat.succ (Nat.succ 0)) * n1) + n0) = 0) → False) → (∀ n4 : Nat, ((((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ 0))) → (n4 = 0)) ∧ ((((((Nat.succ (Nat.succ 0)) * n1) + n0) = 0) → (n4 = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ (Nat.succ 0)))) → ((∃ n5 : Nat, (((Nat.succ 0) + n5) = (((Nat.succ (Nat.succ 0)) * n1) + n0))) → (∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * (Nat.succ (Nat.succ 0)))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)))))))) ∧ ((∃ n6 : Nat, ((n5 + n6) = (((Nat.succ (Nat.succ 0)) * n1) + n0))) ∧ (∃ n6 : Nat, (((Nat.succ (((Nat.succ (Nat.succ 0)) * n1) + n0)) + n6) = (n5 * (Nat.succ (Nat.succ 0)))))))))))) → (n2 = (Nat.succ n4)))))) → ((((n1 = 0) → (n3 = 0)) ∧ (((n1 = 0) → False) → (∀ n4 : Nat, ((((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ 0))) → (n4 = 0)) ∧ (((n1 = 0) → (n4 = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ (Nat.succ 0)))) → ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n1)) → (∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * (Nat.succ (Nat.succ 0)))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)))))))) ∧ ((∃ n6 : Nat, ((n5 + n6) = n1)) ∧ (∃ n6 : Nat, (((Nat.succ n1) + n6) = (n5 * (Nat.succ (Nat.succ 0)))))))))))) → (n3 = (Nat.succ n4)))))) → (n2 = (Nat.succ n3)))))))))) :=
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
