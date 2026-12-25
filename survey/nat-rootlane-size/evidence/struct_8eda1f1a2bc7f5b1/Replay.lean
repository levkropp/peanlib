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
= 93 0
imp 157 6
all 158
imp 159 6
imp 156 160
all 161
v n7
= 45 163
imp 164 6
all 165
imp 166 6
imp 167 88
all 168
all 169
v n5
s 171
* 172 0
s 173
= 93 174
imp 175 6
all 176
imp 177 6
* 3 174
+ 179 24
= 16 180
imp 181 6
all 182
imp 183 6
imp 184 6
imp 178 185
imp 186 6
imp 187 6
imp 170 188
imp 189 6
imp 190 6
imp 43 191
imp 192 6
imp 193 6
all 194
imp 195 6
imp 196 6
all 197
imp 198 6
= 122 16
imp 200 6
all 201
imp 202 6
imp 199 203
all 204
imp 162 205
imp 205 162
imp 207 6
imp 206 208
imp 209 6
all 210
all 211"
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
imp 1394 562
imp 956 1720
imp 1578 1721
imp 945 1722
imp 1500 1723
all 1724
all 1725
all 1726
all 1727
all 1728
imp 1306 191
all 1730
all 1723
all 1732
all 1733
all 1734
all 1735
imp 562 956
imp 1394 1737
imp 1578 1738
imp 1500 1739
all 1740
all 1741
all 1742
all 1743
all 1744
imp 510 1674
all 1746
all 1747
imp 1748 547
imp 1749 89
imp 1750 89
imp 232 1751
imp 1752 89
imp 1753 89
all 1754
imp 1755 89
imp 1756 89
all 1757
imp 1758 89
imp 1759 204
all 1760
= 330 5
imp 1762 89
all 1763
imp 1764 89
imp 1715 1765
all 1766
imp 1761 1767
imp 1767 1761
hyp
imp 1709 89
all 1771
= 330 1659
imp 1773 89
all 1774
imp 1775 89
imp 1776 89
imp 451 1777
imp 1778 89
imp 1779 89
imp 1688 1780
imp 1781 89
imp 1782 89
all 1783
imp 1784 89
imp 387 1785
imp 1658 1786
imp 1787 89
imp 394 1788
imp 1789 89
imp 1790 89
imp 1654 1791
imp 1792 89
imp 1793 89
all 1794
imp 1795 89
spec 1336 216 1770
spec 1796 5 1797
imp 1507 191
imp 1507 89
= 127 0
imp 1801 191
= 8 395
imp 1803 89
all 1804
imp 1805 89
+ 748 1
= 1807 1659
imp 1808 89
all 1809
imp 1810 89
imp 1811 89
imp 1806 1812
imp 1813 89
imp 1814 89
imp 1688 1815
imp 1816 89
imp 1817 89
all 1818
imp 1819 89
imp 1487 1820
imp 1658 1821
imp 1822 89
imp 1802 1823
imp 1824 89
imp 1825 89
imp 1654 1826
imp 1827 89
imp 1828 194
all 1829
imp 1800 1830
imp 1831 89
imp 1799 1832
imp 1833 89
imp 1834 89
all 1835
spec 1718 17 1770
= 113 127
imp 1838 89
all 1839
imp 1840 89
= 169 511
imp 1842 89
all 1843
imp 1844 89
imp 1845 1674
all 1846
all 1847
s 309
* 1849 5
s 1850
= 1557 1851
imp 1852 89
all 1853
imp 1854 89
* 1 1851
+ 1856 252
= 17 1857
imp 1858 89
all 1859
imp 1860 89
imp 1861 89
imp 1855 1862
imp 1863 89
imp 1864 89
imp 1848 1865
imp 1866 89
imp 1867 89
imp 232 1868
imp 1869 89
imp 1870 89
all 1871
imp 1872 89
imp 1873 89
all 1874
imp 1875 89
= 1501 17
imp 1877 89
all 1878
imp 1879 89
imp 1653 393
imp 1507 393
= 1557 1659
imp 1883 89
all 1884
imp 1885 89
imp 1886 89
imp 1556 1887
imp 1888 89
imp 1889 89
imp 1759 1890
imp 1891 89
imp 1892 89
all 1893
imp 1894 89
imp 945 1895
imp 1658 1896
imp 1897 89
imp 1882 1898
imp 1899 89
imp 1900 89
imp 1881 1901
imp 1902 89
imp 1653 505
imp 1801 505
imp 1445 1674
all 1906
all 1907
imp 1908 1541
imp 1909 89
imp 1910 89
imp 232 1911
imp 1912 89
imp 1913 89
all 1914
imp 1915 89
imp 1916 89
all 1917
imp 1918 89
imp 1919 1815
imp 1920 89
imp 1921 89
all 1922
imp 1923 89
imp 1487 1924
imp 1658 1925
imp 1926 89
imp 1905 1927
imp 1928 89
imp 1929 89
imp 1904 1930
imp 1931 89
+ 395 1
= 1933 112
imp 1934 89
all 1935
imp 1936 89
= 169 1509
imp 1938 89
all 1939
imp 1940 89
imp 1941 1674
all 1942
all 1943
s 400
* 1945 5
s 1946
= 330 1947
imp 1948 89
all 1949
imp 1950 89
* 1 1947
+ 1952 112
= 17 1953
imp 1954 89
all 1955
imp 1956 89
imp 1957 89
imp 1951 1958
imp 1959 89
imp 1960 89
imp 1944 1961
imp 1962 89
imp 1963 89
imp 232 1964
imp 1965 89
imp 1966 89
all 1967
imp 1968 89
imp 1969 89
all 1970
imp 1971 89
imp 1972 1556
imp 1937 1973
imp 1932 1974
imp 1487 1975
= 304 395
imp 1977 89
all 1978
imp 1979 89
imp 1653 1507
= 252 0
imp 1982 1507
= 330 1851
imp 1984 89
all 1985
imp 1986 89
+ 1856 112
= 17 1988
imp 1989 89
all 1990
imp 1991 89
imp 1992 89
imp 1987 1993
imp 1994 89
imp 1995 89
imp 1848 1996
imp 1997 89
imp 1998 89
imp 232 1999
imp 2000 89
imp 2001 89
all 2002
imp 2003 89
imp 2004 89
all 2005
imp 2006 89
= 8 309
imp 2008 89
all 2009
imp 2010 89
+ 1849 1
= 2012 1659
imp 2013 89
all 2014
imp 2015 89
imp 2016 89
imp 2011 2017
imp 2018 89
imp 2019 89
imp 2007 2020
imp 2021 89
imp 2022 89
all 2023
imp 2024 89
imp 1980 2025
imp 1658 2026
imp 2027 89
imp 1983 2028
imp 2029 89
imp 2030 89
imp 1981 2031
imp 2032 89
= 25 127
imp 2034 89
all 2035
imp 2036 89
imp 1688 1806
imp 2037 2038
imp 2033 2039
imp 1980 2040
all 2041
= 304 309
imp 2043 89
all 2044
imp 2045 89
= 395 0
imp 2047 505
= 8 400
imp 2049 89
all 2050
imp 2051 89
+ 1945 1
= 2053 1659
imp 2054 89
all 2055
imp 2056 89
imp 2057 89
imp 2052 2058
imp 2059 89
imp 2060 89
imp 1919 2061
imp 2062 89
imp 2063 89
all 2064
imp 2065 89
imp 2046 2066
imp 1658 2067
imp 2068 89
imp 2048 2069
imp 2070 89
imp 2071 89
imp 1904 2072
imp 2073 89
imp 1688 2011
imp 956 2075
imp 2074 2076
imp 2046 2077
all 2078
all 2079
imp 1919 1890
imp 2081 89
imp 2082 89
all 2083
imp 2084 89
imp 945 2085
imp 1658 2086
imp 2087 89
imp 1508 2088
imp 2089 89
imp 2090 89
imp 1904 2091
imp 2092 89
imp 1688 562
imp 956 2094
imp 2093 2095
imp 945 2096
all 2097
all 2098
all 2099
spec 1735 216 1770
spec 2100 112 2101
spec 2080 5 2102
spec 2042 127 2103
spec 1976 17 2104
= 0 112
imp 2106 89
= 2 127
imp 2108 89
all 2109
imp 2110 89
= 0 1
imp 2112 89
imp 2113 308
imp 97 2114
spec 210 0 1770
spec 2115 112 2116
spec 97 112 1770
mp 2111 2117 2118
refl 0
law 2120
subst 191 0 112 1770 2121
mp 1507 1770 2122
intro 2123
mp 2107 2119 2124
mp 945 2105 2125
mp 1903 2126 1770
= 1557 168
imp 2128 89
all 2129
imp 2130 89
= 1807 6
imp 2132 89
all 2133
imp 2134 89
= 1933 5
imp 2136 89
all 2137
imp 2138 89
imp 2135 2139
spec 896 127 1770
spec 2140 5 2141
= 1807 5
imp 2143 89
all 2144
imp 2145 89
mp 1831 1770 1770
intro 2147
intro 2148
mp 1833 1770 2149
intro 2150
dne 2151
mp 1800 2152 1770
spec 1829 5 2153
mp 1903 2154 1770
imp 1801 89
imp 1982 191
imp 1688 2020
imp 2158 89
imp 2159 89
all 2160
imp 2161 89
imp 1980 2162
imp 1658 2163
imp 2164 89
imp 2157 2165
imp 2166 89
imp 2167 89
imp 1654 2168
imp 2169 89
imp 2170 194
all 2171
imp 2156 2172
imp 2173 89
imp 1802 2174
imp 2175 89
imp 2176 2146
spec 2177 1 1770
mp 1834 2178 1770
subst 2146 1 6 2155 2179
mp 2131 2142 2180
mp 1880 2127 2181
mp 1876 2182 1770
mp 1841 1770 2183
intro 2184
gen 2185
mp 1836 1837 2186
intro 2187
dne 2188
mp 956 1770 2189
intro 2190
gen 2191
mp 1772 1798 2192
intro 2193
dne 2194
mp 204 1770 2195
intro 2196
imp 505 89
imp 1688 1890
imp 2199 89
imp 2200 89
all 2201
imp 2202 89
imp 945 2203
imp 1658 2204
imp 2205 89
imp 1799 2206
imp 2207 89
imp 2208 89
imp 1654 2209
imp 2210 89
imp 2211 194
all 2212
imp 2198 2213
imp 2214 89
imp 1629 2215
imp 2216 89
imp 2217 89
all 2218
spec 1718 5 1770
= 563 127
imp 2221 89
all 2222
imp 2223 89
spec 181 112 1770
= 563 0
imp 2226 89
all 2227
imp 2228 89
= 1557 0
imp 2230 89
all 2231
imp 2232 89
= 1557 5
imp 2234 89
all 2235
imp 2236 89
imp 97 2237
imp 2233 2238
= 1807 17
imp 2240 89
all 2241
imp 2242 89
imp 108 2146
imp 2243 2244
all 2245
spec 125 329 1770
spec 2246 0 2247
spec 2239 112 2248
mp 1629 1770 1770
intro 2250
intro 2251
mp 2216 1770 2252
intro 2253
dne 2254
mp 505 2255 1770
imp 1834 2237
spec 2257 1 1770
mp 2217 2258 1770
subst 2237 1 0 2256 2259
mp 2229 2249 2260
mp 2111 2261 2118
mp 2224 2225 2262
intro 2263
dne 2264
mp 956 1770 2265
intro 2266
gen 2267
mp 2219 2220 2268
intro 2269
dne 2270
mp 204 1770 2271
intro 2272
mp 1649 2197 2273
intro 2274
dne 2275
intro 2276
gen 2277
intro 2278
mp 1769 1770 2279
imp 1919 89
all 2281
imp 1688 89
all 2283
imp 2284 89
spec 1349 216 1770
spec 2285 17 2286
= 563 17
imp 2288 89
all 2289
imp 2290 89
imp 2211 89
all 2292
spec 1796 17 1797
= 1557 112
imp 2295 89
all 2296
imp 2297 89
= 1 112
= 112 193
imp 1828 2300
all 2301
imp 1800 2302
imp 2303 89
imp 1508 2304
mp 2303 1770 1770
intro 2306
intro 2307
mp 2305 1770 2308
intro 2309
dne 2310
mp 1800 2311 1770
spec 2301 1 2312
mp 2211 2313 1770
refl 17
law 2315
subst 2299 17 193 2314 2316
= 1501 5
imp 2318 89
all 2319
imp 2320 89
imp 2139 2135
spec 175 127 1770
spec 2322 1 2323
= 563 1851
imp 2325 89
all 2326
imp 2327 89
+ 1856 127
= 17 2329
imp 2330 89
all 2331
imp 2332 89
imp 2333 89
imp 2328 2334
imp 2335 89
imp 2336 89
imp 1848 2337
imp 2338 89
imp 2339 89
imp 232 2340
imp 2341 89
imp 2342 89
all 2343
imp 2344 89
imp 2345 89
all 2346
imp 2347 89
imp 1801 393
imp 1759 1815
imp 2350 89
imp 2351 89
all 2352
imp 2353 89
imp 1487 2354
imp 1658 2355
imp 2356 89
imp 2349 2357
imp 2358 89
imp 2359 89
imp 1881 2360
imp 2361 89
= 1933 17
imp 2363 89
all 2364
imp 2365 89
imp 1556 2366
imp 1972 2367
imp 2362 2368
imp 1658 2369
imp 1982 505
imp 1919 2020
imp 2372 89
imp 2373 89
all 2374
imp 2375 89
imp 1980 2376
imp 1658 2377
imp 2378 89
imp 2371 2379
imp 2380 89
imp 2381 89
imp 1904 2382
imp 2383 89
imp 1806 956
imp 1688 2385
imp 2384 2386
imp 1658 2387
all 2388
imp 2011 956
imp 1688 2390
imp 2074 2391
imp 1658 2392
all 2393
all 2394
imp 1688 1737
imp 2093 2396
imp 1658 2397
all 2398
all 2399
all 2400
spec 1744 216 1770
spec 2401 112 2402
spec 2395 1 2403
spec 2389 127 2404
spec 2370 5 2405
spec 92 216 1770
mp 1658 2406 2407
mp 2211 2408 1770
mp 2348 2409 1770
spec 1973 5 1770
mp 2348 2411 1770
mp 2037 2410 2412
mp 2321 2324 2413
subst 2146 193 17 2317 2414
mp 2298 1770 2415
intro 2416
gen 2417
mp 2293 2294 2418
intro 2419
dne 2420
mp 2291 1770 2421
intro 2422
gen 2423
mp 2282 2287 2424
intro 2425
dne 2426
mp 1765 1770 2427
intro 2428
spec 181 0 1770
imp 108 308
imp 387 2431
all 2432
spec 125 51 1770
spec 2433 1 2434
spec 2432 0 2435
imp 2007 308
imp 1688 308
all 2438
= 304 216
imp 2440 89
all 2441
imp 2442 89
spec 835 216 1770
spec 483 51 1770
mp 2443 2444 2445
spec 2439 112 2446
spec 2437 1 2447
mp 1919 2448 1770
mp 308 2436 2449
imp 2007 562
spec 2451 1 1770
mp 1919 2452 1770
subst 108 17 0 1770 2453
mp 1306 2450 2454
mp 1302 2430 2455
intro 2456
dne 2457
mp 2291 1770 2458
intro 2459
gen 2460
mp 2282 2287 2461
intro 2462
dne 2463
mp 1765 1770 2464
intro 2465
mp 1649 2429 2466
intro 2467
dne 2468
intro 2469
gen 2470
intro 2471
mp 1768 2280 2472
intro 2473
gen 2474
gen 2475
intro 2476
imp 1582 89
imp 1586 89
imp 2479 562
spec 490 17 1770
spec 2480 5 2481
= 1557 17
imp 2483 89
all 2484
imp 2485 89
imp 108 2237
imp 2486 2487
spec 2246 1 2247
spec 2488 112 2489
= 217 395
imp 2491 89
all 2492
imp 2493 89
= 1933 51
imp 2495 89
all 2496
imp 2497 89
imp 2498 1507
imp 1801 1507
v n11
* 5 2501
s 2502
+ 2503 1
= 2504 258
imp 2505 89
all 2506
imp 2507 89
+ 263 2502
= 127 2509
imp 2510 89
all 2511
imp 2512 89
imp 2513 89
imp 2508 2514
imp 2515 89
imp 251 2516
imp 1845 2517
all 2518
all 2519
imp 2520 1996
imp 2521 89
imp 2522 89
imp 232 2523
imp 2524 89
imp 2525 89
all 2526
imp 2527 89
imp 2528 89
all 2529
imp 2530 89
= 1807 310
imp 2532 89
all 2533
imp 2534 89
imp 2535 89
imp 1806 2536
imp 2537 89
imp 2538 89
imp 2531 2539
imp 2540 89
imp 2541 89
all 2542
imp 2543 89
imp 1487 2544
imp 2494 2545
imp 2546 89
imp 2500 2547
imp 2548 89
imp 2549 89
imp 2499 2550
imp 2551 89
imp 510 1525
all 2553
all 2554
imp 2555 547
imp 2556 89
imp 2557 89
imp 232 2558
imp 2559 89
imp 2560 89
all 2561
imp 2562 89
imp 2563 89
all 2564
imp 2565 89
imp 2566 2237
imp 840 2567
imp 2552 2568
imp 1487 2569
imp 2494 2570
= 217 309
imp 2572 89
all 2573
imp 2574 89
+ 309 1
= 2576 51
imp 2577 89
all 2578
imp 2579 89
imp 2580 1801
imp 1982 1801
v n12
* 5 2583
s 2584
+ 2585 1
= 2586 258
imp 2587 89
all 2588
imp 2589 89
+ 263 2584
= 127 2591
imp 2592 89
all 2593
imp 2594 89
imp 2595 89
imp 2590 2596
imp 2597 89
imp 251 2598
imp 1941 2599
all 2600
all 2601
imp 2602 1961
imp 2603 89
imp 2604 89
imp 232 2605
imp 2606 89
imp 2607 89
all 2608
imp 2609 89
imp 2610 89
all 2611
imp 2612 89
= 2012 401
imp 2614 89
all 2615
imp 2616 89
imp 2617 89
imp 2011 2618
imp 2619 89
imp 2620 89
imp 2613 2621
imp 2622 89
imp 2623 89
all 2624
imp 2625 89
imp 1980 2626
imp 2575 2627
imp 2628 89
imp 2582 2629
imp 2630 89
imp 2631 89
imp 2581 2632
imp 2633 89
imp 399 2517
all 2635
all 2636
imp 2637 436
imp 2638 89
imp 2639 89
imp 232 2640
imp 2641 89
imp 2642 89
all 2643
imp 2644 89
imp 2645 89
all 2646
imp 2647 89
imp 2648 2146
imp 2486 2649
imp 2634 2650
imp 1980 2651
imp 2575 2652
all 2653
= 217 400
imp 2655 89
all 2656
imp 2657 89
+ 400 1
= 2659 51
imp 2660 89
all 2661
imp 2662 89
imp 2663 505
v n13
* 5 2665
s 2666
+ 2667 1
= 2668 258
imp 2669 89
all 2670
imp 2671 89
+ 263 2666
= 127 2673
imp 2674 89
all 2675
imp 2676 89
imp 2677 89
imp 2672 2678
imp 2679 89
imp 251 2680
imp 1445 2681
all 2682
all 2683
imp 2684 1541
imp 2685 89
imp 2686 89
imp 232 2687
imp 2688 89
imp 2689 89
all 2690
imp 2691 89
imp 2692 89
all 2693
imp 2694 89
= 2053 512
imp 2696 89
all 2697
imp 2698 89
imp 2699 89
imp 2052 2700
imp 2701 89
imp 2702 89
imp 2695 2703
imp 2704 89
imp 2705 89
all 2706
imp 2707 89
imp 2046 2708
imp 2658 2709
imp 2710 89
imp 2048 2711
imp 2712 89
imp 2713 89
imp 2664 2714
imp 2715 89
imp 399 2599
all 2717
all 2718
imp 2719 436
imp 2720 89
imp 2721 89
imp 232 2722
imp 2723 89
imp 2724 89
all 2725
imp 2726 89
imp 2727 89
all 2728
imp 2729 89
= 2012 5
imp 2731 89
all 2732
imp 2733 89
imp 2730 2734
imp 1582 2735
imp 2716 2736
imp 2046 2737
imp 2658 2738
all 2739
all 2740
= 217 511
imp 2742 89
all 2743
imp 2744 89
+ 511 1
= 2746 51
imp 2747 89
all 2748
imp 2749 89
imp 2750 505
v n14
* 5 2752
s 2753
+ 2754 1
= 2755 258
imp 2756 89
all 2757
imp 2758 89
+ 263 2753
= 127 2760
imp 2761 89
all 2762
imp 2763 89
imp 2764 89
imp 2759 2765
imp 2766 89
imp 251 2767
imp 1445 2768
all 2769
all 2770
imp 2771 1541
imp 2772 89
imp 2773 89
imp 232 2774
imp 2775 89
imp 2776 89
all 2777
imp 2778 89
imp 2779 89
all 2780
imp 2781 89
= 1557 1510
imp 2783 89
all 2784
imp 2785 89
imp 2786 89
imp 1556 2787
imp 2788 89
imp 2789 89
imp 2782 2790
imp 2791 89
imp 2792 89
all 2793
imp 2794 89
imp 945 2795
imp 2745 2796
imp 2797 89
imp 1508 2798
imp 2799 89
imp 2800 89
imp 2751 2801
imp 2802 89
imp 399 2681
all 2804
all 2805
imp 2806 436
imp 2807 89
imp 2808 89
imp 232 2809
imp 2810 89
imp 2811 89
all 2812
imp 2813 89
imp 2814 89
all 2815
imp 2816 89
imp 2817 1586
imp 1582 2818
imp 2803 2819
imp 945 2820
imp 2745 2821
all 2822
all 2823
all 2824
spec 1595 127 1770
spec 2825 112 2826
spec 2741 17 2827
spec 2654 5 2828
spec 2571 1 2829
mp 1500 2830 1770
spec 2432 112 2435
imp 2566 308
imp 2648 308
all 2834
spec 835 127 1770
imp 1253 308
imp 2443 2837
spec 2433 216 2434
spec 2838 127 2839
spec 102 51 1770
mp 2443 2840 2841
mp 1500 2842 1770
mp 1487 2836 2843
spec 2835 5 2844
spec 2833 1 2845
mp 1394 2846 1770
mp 308 2832 2847
mp 562 2848 1770
mp 945 2831 2849
mp 1578 2850 1770
mp 1582 2851 1770
mp 1394 2852 1770
mp 1586 2490 2853
mp 562 2854 1770
mp 2224 2225 2855
intro 2856
mp 2478 2482 2857
intro 2858
intro 2859
intro 2860
intro 2861
gen 2862
gen 2863
gen 2864
gen 2865
gen 2866
mp 1745 2477 2867
intro 2868
imp 1505 89
imp 2566 1556
imp 1841 2871
imp 2552 2872
imp 1487 2873
imp 2494 2874
= 25 252
imp 2876 89
all 2877
imp 2878 89
imp 2648 1806
imp 2879 2880
imp 2634 2881
imp 1980 2882
imp 2575 2883
all 2884
imp 2730 2011
imp 956 2886
imp 2716 2887
imp 2046 2888
imp 2658 2889
all 2890
all 2891
imp 2817 562
imp 956 2893
imp 2803 2894
imp 945 2895
imp 2745 2896
all 2897
all 2898
all 2899
spec 1728 127 1770
spec 2900 112 2901
spec 2892 17 2902
spec 2885 5 2903
spec 2875 1 2904
imp 2139 89
= 7 395
imp 2907 89
all 2908
imp 2909 89
imp 2906 2910
spec 486 127 1770
spec 2911 51 2912
mp 2870 2913 1770
mp 1500 2905 2914
mp 945 2915 1770
mp 1578 2916 1770
mp 956 2917 1770
mp 1394 2918 1770
mp 562 1770 2919
intro 2920
= 1 5
imp 236 527
all 2923
all 2924
imp 2925 343
imp 2926 89
imp 2927 89
imp 232 2928
imp 2929 89
imp 2930 89
all 2931
imp 2932 89
imp 2933 89
all 2934
imp 2935 89
imp 236 1525
all 2937
all 2938
imp 2939 343
imp 2940 89
imp 2941 89
imp 232 2942
imp 2943 89
imp 2944 89
all 2945
imp 2946 89
imp 2947 89
all 2948
imp 2949 89
imp 2950 721
spec 723 127 1770
spec 2951 1 2952
imp 1069 1525
all 2954
all 2955
* 329 5
s 2957
= 563 2958
imp 2959 89
all 2960
imp 2961 89
* 1 2958
+ 2963 127
= 17 2964
imp 2965 89
all 2966
imp 2967 89
imp 2968 89
imp 2962 2969
imp 2970 89
imp 2971 89
imp 2956 2972
imp 2973 89
imp 2974 89
imp 232 2975
imp 2976 89
imp 2977 89
all 2978
imp 2979 89
imp 2980 89
all 2981
imp 2982 89
= 25 0
imp 2984 89
all 2985
imp 2986 89
spec 1730 5 1770
imp 2498 191
imp 2648 2539
imp 2990 89
imp 2991 89
all 2992
imp 2993 89
imp 1487 2994
imp 2494 2995
imp 2996 89
imp 1802 2997
imp 2998 89
imp 2999 89
imp 2989 3000
imp 3001 89
imp 3002 191
imp 2498 3003
imp 2580 191
= 330 401
imp 3006 89
all 3007
imp 3008 89
imp 3009 89
imp 451 3010
imp 3011 89
imp 3012 89
imp 2730 3013
imp 3014 89
imp 3015 89
all 3016
imp 3017 89
imp 387 3018
imp 2575 3019
imp 3020 89
imp 394 3021
imp 3022 89
imp 3023 89
imp 3005 3024
imp 3025 89
imp 3026 191
imp 2580 3027
all 3028
spec 1626 127 1770
spec 3029 112 3030
spec 3004 17 3031
mp 1505 3032 1770
mp 1578 3033 1770
subst 121 17 0 3034 1770
mp 2987 2988 3035
subst 2983 5 0 3036 1770
mp 2936 2953 3037
refl 1
law 3039
subst 2922 1 51 3038 3040
subst 1556 51 1 3041 1770
mp 562 1770 3042
intro 3043
mp 2870 2921 3044
intro 3045
dne 3046
intro 3047
intro 3048
intro 3049
intro 3050
gen 3051
gen 3052
gen 3053
gen 3054
gen 3055
mp 1736 2869 3056
intro 3057
spec 214 1 1770
spec 213 0 3059
mp 1306 3060 1770
spec 97 1 1770
mp 97 3061 3062
intro 3063
gen 3064
mp 1731 3058 3065
intro 3066
imp 3002 2994
imp 1487 3068
imp 2494 3069
imp 3026 3018
imp 387 3071
imp 2575 3072
all 3073
spec 478 127 1770
spec 3074 112 3075
spec 3070 17 3076
mp 1500 3077 1770
mp 945 3078 1770
mp 1578 3079 1770
= 128 17
imp 3081 89
all 3082
imp 3083 89
imp 108 1117
imp 3084 3085
all 3086
spec 125 5 1770
spec 3087 1 3088
spec 123 127 3089
imp 2555 1363
imp 3091 89
imp 3092 89
imp 232 3093
imp 3094 89
imp 3095 89
all 3096
imp 3097 89
imp 3098 89
all 3099
imp 3100 89
= 128 252
imp 3102 89
all 3103
imp 3104 89
imp 1445 2517
all 3106
all 3107
= 1557 1450
imp 3109 89
all 3110
imp 3111 89
+ 1455 252
= 17 3113
imp 3114 89
all 3115
imp 3116 89
imp 3117 89
imp 3112 3118
imp 3119 89
imp 3120 89
imp 3108 3121
imp 3122 89
imp 3123 89
imp 232 3124
imp 3125 89
imp 3126 89
all 3127
imp 3128 89
imp 3129 89
all 3130
imp 3131 89
imp 2531 121
imp 3132 3133
imp 3105 3134
imp 2046 3135
= 304 400
imp 3137 89
all 3138
imp 3139 89
= 1501 395
imp 3141 89
all 3142
imp 3143 89
imp 1845 2599
all 3145
all 3146
imp 3147 2337
imp 3148 89
imp 3149 89
imp 232 3150
imp 3151 89
imp 3152 89
all 3153
imp 3154 89
imp 3155 89
all 3156
imp 3157 89
imp 2613 108
imp 3158 3159
imp 3144 3160
imp 3140 3161
all 3162
= 304 511
imp 3164 89
all 3165
imp 3166 89
imp 1941 2681
all 3168
all 3169
= 563 1947
imp 3171 89
all 3172
imp 3173 89
+ 1952 127
= 17 3175
imp 3176 89
all 3177
imp 3178 89
imp 3179 89
imp 3174 3180
imp 3181 89
imp 3182 89
imp 3170 3183
imp 3184 89
imp 3185 89
imp 232 3186
imp 3187 89
imp 3188 89
all 3189
imp 3190 89
imp 3191 89
all 3192
imp 3193 89
imp 510 2681
all 3195
all 3196
imp 3197 547
imp 3198 89
imp 3199 89
imp 232 3200
imp 3201 89
imp 3202 89
all 3203
imp 3204 89
imp 3205 89
all 3206
imp 3207 89
imp 3208 108
imp 3194 3209
imp 1937 3210
imp 3167 3211
all 3212
all 3213
= 304 1509
imp 3215 89
all 3216
imp 3217 89
imp 2771 1464
imp 3219 89
imp 3220 89
imp 232 3221
imp 3222 89
imp 3223 89
all 3224
imp 3225 89
imp 3226 89
all 3227
imp 3228 89
imp 510 2768
all 3230
all 3231
imp 3232 547
imp 3233 89
imp 3234 89
imp 232 3235
imp 3236 89
imp 3237 89
all 3238
imp 3239 89
imp 3240 89
all 3241
imp 3242 89
imp 3243 108
imp 3229 3244
imp 132 3245
imp 3218 3246
all 3247
all 3248
all 3249
spec 1495 252 1770
spec 3250 17 3251
spec 3214 112 3252
spec 3163 5 3253
spec 3136 1 3254
spec 2838 252 2839
mp 2443 3256 2841
mp 2494 3257 1770
mp 1980 3255 3258
mp 1841 3259 1770
mp 3101 3260 1770
mp 1552 3261 1770
mp 108 3090 3262
mp 1556 3263 1770
intro 3264
mp 1561 1770 1770
intro 3266
intro 3267
mp 1563 1770 3268
intro 3269
dne 3270
mp 1561 3265 3271
intro 3272
mp 1556 1770 1770
intro 3274
intro 3275
mp 1563 1770 3276
intro 3277
dne 3278
mp 1556 3273 3279
intro 3280
mp 1564 1770 1770
intro 3282
intro 3283
mp 1566 1770 3284
intro 3285
dne 3286
mp 1564 3281 3287
intro 3288
mp 1552 1770 1770
intro 3290
intro 3291
mp 1566 1770 3292
intro 3293
dne 3294
mp 1552 3289 3295
intro 3296
mp 1567 3297 1770
mp 2879 1770 3298
intro 3299
gen 3300
mp 1569 3080 3301
intro 3302
dne 3303
intro 3304
intro 3305
intro 3306
intro 3307
intro 3308
gen 3309
gen 3310
gen 3311
gen 3312
gen 3313
mp 1729 3067 3314
intro 3315
spec 1796 1 1797
imp 2219 89
= 193 0
imp 393 3319
= 6 193
imp 1709 3321
all 3322
imp 1649 3323
imp 3324 89
imp 3320 3325
imp 3326 89
spec 2218 193 1770
mp 393 1770 1770
intro 3329
dne 3330
intro 3331
mp 3320 1770 3332
= 168 193
imp 1759 1696
imp 3335 89
imp 3336 89
all 3337
imp 3338 89
imp 499 3339
imp 1658 3340
imp 3341 89
imp 506 3342
imp 3343 89
imp 3344 89
imp 1881 3345
imp 3346 89
= 17 1
imp 2211 3348
imp 2093 3349
imp 1828 104
imp 2362 3351
all 3352
imp 1709 104
imp 3347 3354
all 3355
all 3356
spec 1647 216 1770
spec 3357 17 3358
spec 3353 5 3359
spec 3350 1 3360
mp 3347 3361 1770
mp 1709 3362 1770
refl 6
law 3364
subst 3334 5 1 3363 3365
intro 3366
gen 3367
intro 3368
mp 3324 3333 3369
intro 3370
mp 3327 3328 3371
intro 3372
mp 3318 1770 3373
intro 3374
gen 3375
mp 1795 3317 3376
intro 3377
dne 3378
mp 1718 1770 3379
intro 3380
= 0 193
imp 1793 3382
all 3383
imp 192 3384
imp 3385 89
imp 299 3386
imp 3387 89
spec 1716 0 1770
intro 2121
mp 299 1770 3390
mp 191 1770 1770
intro 3392
dne 3393
intro 3394
mp 3385 3391 3395
intro 3396
mp 3388 3389 3397
intro 3398
mp 1718 1770 3399
intro 3400
mp 192 3381 3401
intro 3402
dne 3403
gen 3404
mp 1719 3316 3405
intro 3406
imp 503 89
imp 451 3348
imp 121 3409
spec 214 5 1770
spec 3410 1 3411
imp 292 89
spec 490 1 1770
spec 489 5 3414
imp 1505 191
imp 399 1525
all 3417
all 3418
imp 3419 436
imp 3420 89
imp 3421 89
imp 232 3422
imp 3423 89
imp 3424 89
all 3425
imp 3426 89
imp 3427 89
all 3428
imp 3429 89
imp 3430 1565
imp 3431 89
imp 3432 89
all 3433
imp 3434 89
imp 945 3435
imp 1500 3436
imp 3437 89
imp 1799 3438
imp 3439 89
imp 3440 89
imp 3416 3441
imp 3442 89
imp 3443 3435
imp 945 3444
imp 1500 3445
= 330 310
imp 3447 89
all 3448
imp 3449 89
imp 3450 89
imp 451 3451
imp 3452 89
imp 3453 89
imp 2648 3454
imp 3455 89
imp 3456 89
all 3457
imp 3458 89
imp 387 3459
imp 2494 3460
imp 3461 89
imp 394 3462
imp 3463 89
imp 3464 89
imp 2989 3465
imp 3466 89
imp 3467 3459
imp 387 3468
imp 2494 3469
all 3470
spec 478 112 1770
spec 3471 17 3472
spec 3446 5 3473
mp 495 3474 1770
mp 499 3475 1770
mp 584 3476 1770
imp 1505 393
imp 2566 1565
imp 3479 89
imp 3480 89
all 3481
imp 3482 89
imp 945 3483
imp 1500 3484
imp 3485 89
imp 1882 3486
imp 3487 89
imp 3488 89
imp 3478 3489
imp 3490 89
imp 2498 505
imp 3108 1541
imp 3493 89
imp 3494 89
imp 232 3495
imp 3496 89
imp 3497 89
all 3498
imp 3499 89
imp 3500 89
all 3501
imp 3502 89
imp 3503 2539
imp 3504 89
imp 3505 89
all 3506
imp 3507 89
imp 1487 3508
imp 2494 3509
imp 3510 89
imp 1905 3511
imp 3512 89
imp 3513 89
imp 3492 3514
imp 3515 89
= 330 127
imp 3517 89
all 3518
imp 3519 89
imp 1552 2237
imp 3520 3521
imp 3516 3522
imp 1487 3523
imp 2494 3524
imp 2580 1507
imp 3147 1996
imp 3527 89
imp 3528 89
imp 232 3529
imp 3530 89
imp 3531 89
all 3532
imp 3533 89
imp 3534 89
all 3535
imp 3536 89
imp 3537 2621
imp 3538 89
imp 3539 89
all 3540
imp 3541 89
imp 1980 3542
imp 2575 3543
imp 3544 89
imp 1983 3545
imp 3546 89
imp 3547 89
imp 3526 3548
imp 3549 89
imp 2291 2649
imp 3550 3551
imp 1980 3552
imp 2575 3553
all 3554
spec 2741 5 2827
spec 3555 17 3556
spec 3525 1 3557
mp 1500 3558 1770
mp 945 3559 1770
mp 3491 3560 1770
mp 1201 3561 1770
mp 558 3562 1770
mp 1586 2490 3563
mp 562 3564 1770
mp 2224 2225 3565
intro 3566
mp 567 1770 1770
intro 3568
intro 3569
mp 569 1770 3570
intro 3571
dne 3572
mp 567 3567 3573
intro 3574
mp 562 1770 1770
intro 3576
intro 3577
mp 569 1770 3578
intro 3579
dne 3580
mp 562 3575 3581
intro 3582
mp 570 1770 1770
intro 3584
intro 3585
mp 572 1770 3586
intro 3587
dne 3588
mp 570 3583 3589
intro 3590
mp 558 1770 1770
intro 3592
intro 3593
mp 572 1770 3594
intro 3595
dne 3596
mp 558 3591 3597
intro 3598
mp 573 3599 1770
mp 89 1770 3600
intro 3601
gen 3602
mp 575 3477 3603
intro 3604
dne 3605
intro 3606
mp 3413 3415 3607
mp 108 3412 3608
imp 1765 89
imp 3610 451
spec 490 5 1770
spec 3611 1 3612
spec 3446 1 3473
mp 495 3614 1770
mp 499 3615 1770
mp 1642 3616 1770
mp 945 2831 1770
mp 1578 3618 1770
mp 1582 3619 1770
mp 1394 3620 1770
mp 1586 2490 3621
mp 562 3622 1770
mp 2224 2225 3623
intro 3624
mp 567 3625 3573
intro 3626
mp 562 3627 3581
intro 3628
mp 1630 1770 3586
intro 3630
dne 3631
mp 570 3629 3632
intro 3633
mp 1394 1770 1770
intro 3635
intro 3636
mp 1630 1770 3637
intro 3638
dne 3639
mp 1394 3634 3640
intro 3641
mp 1631 3642 1770
mp 89 1770 3643
intro 3644
gen 3645
mp 1633 3617 3646
intro 3647
dne 3648
intro 3649
mp 488 3613 3650
mp 204 3609 3651
intro 3652
= 0 17
imp 3654 89
= 2 112
imp 3656 89
all 3657
imp 3658 89
spec 2115 17 2116
spec 97 17 1770
mp 3659 3660 3661
subst 191 0 17 1770 2121
mp 505 1770 3663
intro 3664
mp 3655 3662 3665
mp 499 3653 3666
intro 3667
imp 2321 89
= 7 252
imp 3670 89
all 3671
imp 3672 89
imp 3669 3673
spec 486 112 1770
spec 3674 51 3675
mp 3408 3676 1770
mp 495 3668 3677
mp 104 1770 3678
intro 3679
= 304 253
imp 3681 89
all 3682
imp 3683 89
imp 3684 89
imp 1306 3685
imp 3686 89
imp 3687 89
imp 1394 3688
imp 3689 89
imp 3690 89
all 3691
imp 3692 89
imp 1302 3693
imp 495 3694
imp 3695 89
imp 1598 3696
imp 3697 89
imp 3698 89
imp 1628 3699
imp 3700 89
= 304 691
imp 3702 89
all 3703
imp 3704 89
imp 3705 89
imp 1306 3706
imp 3707 89
imp 3708 89
imp 3430 3709
imp 3710 89
imp 3711 89
all 3712
imp 3713 89
imp 1302 3714
imp 1500 3715
imp 3716 89
imp 1598 3717
imp 3718 89
imp 3719 89
imp 3416 3720
imp 3721 89
imp 3722 191
spec 1621 112 1770
spec 3723 1 3724
= 169 691
imp 3726 89
all 3727
imp 3728 89
imp 3729 89
imp 204 3730
imp 3731 89
imp 3732 89
imp 2566 3733
imp 3734 89
imp 3735 89
all 3736
imp 3737 89
imp 308 3738
imp 1500 3739
imp 3740 89
imp 855 3741
imp 3742 89
imp 3743 89
imp 3478 3744
imp 3745 89
subst 3746 17 0 1770 1770
mp 3701 3725 3747
subst 2922 1 0 3748 3040
imp 297 393
imp 558 3688
imp 3751 89
imp 3752 89
all 3753
imp 3754 89
imp 1302 3755
imp 495 3756
imp 3757 89
imp 3750 3758
imp 3759 89
imp 3760 89
imp 504 3761
imp 3762 89
spec 3723 5 3724
imp 191 505
imp 1552 3733
imp 3766 89
imp 3767 89
all 3768
imp 3769 89
imp 308 3770
imp 1500 3771
imp 3772 89
imp 3765 3773
imp 3774 89
imp 3775 89
imp 1506 3776
imp 3777 89
subst 3778 17 0 1770 1770
mp 3763 3764 3779
subst 3348 0 1 3749 3780
mp 104 1770 3781
intro 3782
mp 2198 3680 3783
intro 3784
dne 3785
mp 104 1770 3786
intro 3787
imp 3443 191
imp 1505 3789
imp 3467 191
imp 2498 3791
all 3792
spec 1626 112 1770
spec 3793 17 3794
spec 3790 1 3795
mp 503 3796 1770
mp 1642 3797 1770
subst 2922 1 0 3798 3040
spec 3790 5 3795
mp 503 3800 1770
mp 584 3801 1770
subst 3348 0 1 3799 3802
mp 104 1770 3803
intro 3804
mp 3408 3788 3805
intro 3806
dne 3807
intro 3808
intro 3809
gen 3810
gen 3811
gen 3812
gen 3813
mp 1648 3407 3814
intro 3815
mp 392 1770 1770
intro 3817
intro 3818
mp 472 1770 3819
intro 3820
dne 3821
mp 391 3822 1770
intro 3823
intro 3824
gen 3825
gen 3826
gen 3827
mp 1627 3816 3828
intro 3829
mp 1616 1770 1770
intro 3831
intro 3832
mp 1618 1770 3833
intro 3834
dne 3835
mp 1598 1770 1770
intro 3837
intro 3838
mp 1615 3836 3839
intro 3840
dne 3841
mp 297 3842 2121
intro 3843
gen 3844
gen 3845
mp 1622 3830 3846
intro 3847
+ 691 1
= 3849 17
imp 3850 89
all 3851
imp 3852 89
* 17 309
= 1807 3854
imp 3855 89
all 3856
imp 3857 89
+ 3854 1
= 3859 5
imp 3860 89
all 3861
imp 3862 89
imp 3863 2146
imp 3858 3864
= 2012 17
imp 3866 89
all 3867
imp 3868 89
imp 108 2734
imp 3869 3870
all 3871
* 1 252
spec 125 420 1770
spec 3872 3873 3874
spec 3865 5 3875
mp 1561 3876 1770
= 169 1945
imp 3878 89
all 3879
imp 3880 89
imp 3881 1525
all 3882
all 3883
* 112 400
s 3885
+ 3886 1
s 748
* 3888 5
s 3889
= 3887 3890
imp 3891 89
all 3892
imp 3893 89
* 1 3890
+ 3895 3885
= 17 3896
imp 3897 89
all 3898
imp 3899 89
imp 3900 89
imp 3894 3901
imp 3902 89
imp 3903 89
imp 3884 3904
imp 3905 89
imp 3906 89
imp 232 3907
imp 3908 89
imp 3909 89
all 3910
imp 3911 89
imp 3912 89
all 3913
imp 3914 89
= 1557 127
imp 3916 89
all 3917
imp 3918 89
s 511
= 169 3920
imp 3921 89
all 3922
imp 3923 89
imp 3924 2517
all 3925
all 3926
* 127 511
s 3928
+ 3929 1
s 1849
* 3931 5
s 3932
= 3930 3933
imp 3934 89
all 3935
imp 3936 89
* 1 3933
+ 3938 3928
= 17 3939
imp 3940 89
all 3941
imp 3942 89
imp 3943 89
imp 3937 3944
imp 3945 89
imp 3946 89
imp 3927 3947
imp 3948 89
imp 3949 89
imp 232 3950
imp 3951 89
imp 3952 89
all 3953
imp 3954 89
imp 3955 89
all 3956
imp 3957 89
imp 3503 3863
imp 3958 3959
imp 3919 3960
imp 2046 3961
= 1807 252
imp 3963 89
all 3964
imp 3965 89
s 1509
= 169 3967
imp 3968 89
all 3969
imp 3970 89
imp 3971 2599
all 3972
all 3973
s 1945
* 3975 5
s 3976
= 563 3977
imp 3978 89
all 3979
imp 3980 89
* 1 3977
+ 3982 127
= 17 3983
imp 3984 89
all 3985
imp 3986 89
imp 3987 89
imp 3981 3988
imp 3989 89
imp 3990 89
imp 3974 3991
imp 3992 89
imp 3993 89
imp 232 3994
imp 3995 89
imp 3996 89
all 3997
imp 3998 89
imp 3999 89
all 4000
imp 4001 89
imp 3537 108
imp 4002 4003
imp 3966 4004
imp 3140 4005
all 4006
= 2012 112
imp 4008 89
all 4009
imp 4010 89
s 2501
= 169 4012
imp 4013 89
all 4014
imp 4015 89
imp 4016 2681
all 4017
all 4018
s 3920
* 4020 5
s 4021
= 563 4022
imp 4023 89
all 4024
imp 4025 89
* 1 4022
+ 4027 127
= 17 4028
imp 4029 89
all 4030
imp 4031 89
imp 4032 89
imp 4026 4033
imp 4034 89
imp 4035 89
imp 4019 4036
imp 4037 89
imp 4038 89
imp 232 4039
imp 4040 89
imp 4041 89
all 4042
imp 4043 89
imp 4044 89
all 4045
imp 4046 89
imp 4047 3209
imp 4011 4048
imp 3167 4049
all 4050
all 4051
spec 3250 329 3251
spec 4052 17 4053
spec 4007 3873 4054
spec 3962 5 4055
mp 1980 4056 3258
mp 840 4057 1770
* 112 511
s 4059
+ 4060 1
= 4061 3933
imp 4062 89
all 4063
imp 4064 89
+ 3938 4059
= 17 4066
imp 4067 89
all 4068
imp 4069 89
imp 4070 89
imp 4065 4071
imp 4072 89
imp 4073 89
imp 3927 4074
imp 4075 89
imp 4076 89
imp 232 4077
imp 4078 89
imp 4079 89
all 4080
imp 4081 89
imp 4082 89
all 4083
imp 4084 89
imp 2531 4085
imp 752 2599
all 4087
all 4088
* 112 1509
s 4090
+ 4091 1
= 4092 758
imp 4093 89
all 4094
imp 4095 89
+ 763 4090
= 17 4097
imp 4098 89
all 4099
imp 4100 89
imp 4101 89
imp 4096 4102
imp 4103 89
imp 4104 89
imp 4089 4105
imp 4106 89
imp 4107 89
imp 232 4108
imp 4109 89
imp 4110 89
all 4111
imp 4112 89
imp 4113 89
all 4114
imp 4115 89
imp 2730 4116
all 4117
spec 1248 252 1770
spec 4118 112 4119
spec 4086 1 4120
mp 1552 4121 1770
mp 3915 4058 4122
mp 3101 4123 1770
mp 3853 3877 4124
intro 4125
mp 1561 4126 3271
intro 4127
mp 1556 4128 3279
intro 4129
mp 1564 4130 3287
intro 4131
mp 1552 4132 3295
intro 4133
mp 1567 4134 1770
mp 2486 1770 4135
intro 4136
gen 4137
mp 1569 3080 4138
intro 4139
dne 4140
intro 4141
intro 4142
intro 4143
intro 4144
intro 4145
gen 4146
gen 4147
gen 4148
gen 4149
gen 4150
mp 1596 3848 4151
intro 4152
= 882 5
imp 4154 89
all 4155
imp 4156 89
imp 192 121
imp 4157 4158
spec 1344 5 1770
spec 4159 1 4160
= 1501 127
imp 4162 89
all 4163
imp 4164 89
imp 1845 1525
all 4166
all 4167
imp 4168 1865
imp 4169 89
imp 4170 89
imp 232 4171
imp 4172 89
imp 4173 89
all 4174
imp 4175 89
imp 4176 89
all 4177
imp 4178 89
imp 1552 4157
imp 4179 4180
imp 4165 4181
= 1933 252
imp 4183 89
all 4184
imp 4185 89
imp 1941 2517
all 4187
all 4188
imp 4189 3183
imp 4190 89
imp 4191 89
imp 232 4192
imp 4193 89
imp 4194 89
all 4195
imp 4196 89
imp 4197 89
all 4198
imp 4199 89
imp 2531 1341
imp 4200 4201
imp 4186 4202
all 4203
= 2576 112
imp 4205 89
all 4206
imp 4207 89
= 169 2501
imp 4209 89
all 4210
imp 4211 89
imp 4212 2599
all 4213
all 4214
* 3920 5
s 4216
= 563 4217
imp 4218 89
all 4219
imp 4220 89
* 1 4217
+ 4222 127
= 17 4223
imp 4224 89
all 4225
imp 4226 89
imp 4227 89
imp 4221 4228
imp 4229 89
imp 4230 89
imp 4215 4231
imp 4232 89
imp 4233 89
imp 232 4234
imp 4235 89
imp 4236 89
all 4237
imp 4238 89
imp 4239 89
all 4240
imp 4241 89
imp 510 2599
all 4243
all 4244
imp 4245 547
imp 4246 89
imp 4247 89
imp 232 4248
imp 4249 89
imp 4250 89
all 4251
imp 4252 89
imp 4253 89
all 4254
imp 4255 89
imp 4256 1341
imp 4242 4257
imp 4208 4258
all 4259
all 4260
imp 2684 1464
imp 4262 89
imp 4263 89
imp 232 4264
imp 4265 89
imp 4266 89
all 4267
imp 4268 89
imp 4269 89
all 4270
imp 4271 89
imp 3208 1341
imp 4272 4273
imp 132 4274
all 4275
all 4276
all 4277
spec 1482 127 1770
spec 4278 112 4279
spec 4261 17 4280
spec 4204 5 4281
spec 4182 1 4282
mp 132 4283 1770
mp 1475 4284 1770
mp 558 4285 1770
mp 1341 4161 4286
imp 308 2113
spec 189 0 1770
spec 4288 1 4289
imp 1552 308
mp 1487 2836 1770
spec 2835 17 4292
spec 4291 1 4293
mp 558 4294 1770
mp 308 4290 4295
subst 2922 1 0 1770 3040
mp 2112 4296 4297
intro 4298
mp 192 4287 4299
intro 4300
intro 4301
intro 4302
intro 4303
gen 4304
gen 4305
gen 4306
gen 4307
gen 4308
mp 1496 4153 4309
intro 4310
imp 2648 89
all 4312
imp 2730 89
all 4314
imp 4315 89
spec 1349 252 1770
spec 4316 1 4317
* 127 1
= 4319 112
imp 4320 89
all 4321
imp 4322 89
* 252 1
= 4324 5
imp 4325 89
all 4326
imp 4327 89
imp 2520 1865
imp 4329 89
imp 4330 89
imp 232 4331
imp 4332 89
imp 4333 89
all 4334
imp 4335 89
imp 4336 89
all 4337
imp 4338 89
* 395 112
s 4340
+ 4341 1
= 4342 1851
imp 4343 89
all 4344
imp 4345 89
+ 1856 4340
= 17 4347
imp 4348 89
all 4349
imp 4350 89
imp 4351 89
imp 4346 4352
imp 4353 89
imp 4354 89
imp 2520 4355
imp 4356 89
imp 4357 89
imp 232 4358
imp 4359 89
imp 4360 89
all 4361
imp 4362 89
imp 4363 89
all 4364
imp 4365 89
* 309 127
s 4367
+ 4368 1
= 4369 1947
imp 4370 89
all 4371
imp 4372 89
+ 1952 4367
= 17 4374
imp 4375 89
all 4376
imp 4377 89
imp 4378 89
imp 4373 4379
imp 4380 89
imp 4381 89
imp 2602 4382
imp 4383 89
imp 4384 89
imp 232 4385
imp 4386 89
imp 4387 89
all 4388
imp 4389 89
imp 4390 89
all 4391
imp 4392 89
* 127 5
= 4394 1
imp 2613 4395
imp 4393 4396
imp 4212 2681
all 4398
all 4399
imp 4400 4231
imp 4401 89
imp 4402 89
imp 232 4403
imp 4404 89
imp 4405 89
all 4406
imp 4407 89
imp 4408 89
all 4409
imp 4410 89
= 330 4217
imp 4412 89
all 4413
imp 4414 89
+ 4222 112
= 17 4416
imp 4417 89
all 4418
imp 4419 89
imp 4420 89
imp 4415 4421
imp 4422 89
imp 4423 89
imp 4400 4424
imp 4425 89
imp 4426 89
imp 232 4427
imp 4428 89
imp 4429 89
all 4430
imp 4431 89
imp 4432 89
all 4433
imp 4434 89
imp 4435 104
imp 4411 4436
all 4437
imp 3232 1363
imp 4439 89
imp 4440 89
imp 232 4441
imp 4442 89
imp 4443 89
all 4444
imp 4445 89
imp 4446 89
all 4447
imp 4448 89
imp 3243 104
imp 4449 4450
all 4451
all 4452
spec 1379 395 1770
spec 4453 127 4454
spec 4438 882 4455
spec 4397 17 4456
imp 1069 2599
all 4458
all 4459
= 4369 2958
imp 4461 89
all 4462
imp 4463 89
+ 2963 4367
= 17 4465
imp 4466 89
all 4467
imp 4468 89
imp 4469 89
imp 4464 4470
imp 4471 89
imp 4472 89
imp 4460 4473
imp 4474 89
imp 4475 89
imp 232 4476
imp 4477 89
imp 4478 89
all 4479
imp 4480 89
imp 4481 89
all 4482
imp 4483 89
+ 2501 309
= 169 4485
imp 4486 89
all 4487
imp 4488 89
imp 4489 2599
all 4490
all 4491
* 309 112
s 4493
+ 4494 1
+ 511 252
s 4496
* 4497 5
s 4498
= 4495 4499
imp 4500 89
all 4501
imp 4502 89
* 1 4499
+ 4504 4493
= 17 4505
imp 4506 89
all 4507
imp 4508 89
imp 4509 89
imp 4503 4510
imp 4511 89
imp 4512 89
imp 4492 4513
imp 4514 89
imp 4515 89
imp 232 4516
imp 4517 89
imp 4518 89
all 4519
imp 4520 89
imp 4521 89
all 4522
imp 4523 89
imp 4256 4524
+ 2583 395
= 169 4526
imp 4527 89
all 4528
imp 4529 89
imp 4530 2681
all 4531
all 4532
* 400 112
s 4534
+ 4535 1
+ 1509 127
s 4537
* 4538 5
s 4539
= 4536 4540
imp 4541 89
all 4542
imp 4543 89
* 1 4540
+ 4545 4534
= 17 4546
imp 4547 89
all 4548
imp 4549 89
imp 4550 89
imp 4544 4551
imp 4552 89
imp 4553 89
imp 4533 4554
imp 4555 89
imp 4556 89
imp 232 4557
imp 4558 89
imp 4559 89
all 4560
imp 4561 89
imp 4562 89
all 4563
imp 4564 89
imp 2817 4565
all 4566
= 1807 1947
imp 4568 89
all 4569
imp 4570 89
+ 1952 395
= 17 4572
imp 4573 89
all 4574
imp 4575 89
imp 4576 89
imp 4571 4577
imp 4578 89
imp 4579 89
imp 4189 4580
imp 4581 89
imp 4582 89
imp 232 4583
imp 4584 89
imp 4585 89
all 4586
imp 4587 89
imp 4588 89
all 4589
imp 4590 89
imp 4215 4424
imp 4592 89
imp 4593 89
imp 232 4594
imp 4595 89
imp 4596 89
all 4597
imp 4598 89
imp 4599 89
all 4600
imp 4601 89
imp 399 2768
all 4603
all 4604
imp 4605 436
imp 4606 89
imp 4607 89
imp 232 4608
imp 4609 89
imp 4610 89
all 4611
imp 4612 89
imp 4613 89
all 4614
imp 4615 89
+ 2665 395
= 169 4617
imp 4618 89
all 4619
imp 4620 89
imp 4621 2768
all 4622
all 4623
+ 2501 127
s 4625
* 4626 5
s 4627
= 1405 4628
imp 4629 89
all 4630
imp 4631 89
* 1 4628
+ 4633 1403
= 17 4634
imp 4635 89
all 4636
imp 4637 89
imp 4638 89
imp 4632 4639
imp 4640 89
imp 4641 89
imp 4624 4642
imp 4643 89
imp 4644 89
imp 232 4645
imp 4646 89
imp 4647 89
all 4648
imp 4649 89
imp 4650 89
all 4651
imp 4652 89
imp 4616 4653
all 4654
all 4655
imp 4602 4656
v n15
* 5 4658
s 4659
+ 4660 1
= 4661 258
imp 4662 89
all 4663
imp 4664 89
+ 263 4659
= 127 4666
imp 4667 89
all 4668
imp 4669 89
imp 4670 89
imp 4665 4671
imp 4672 89
imp 251 4673
imp 399 4674
all 4675
all 4676
imp 4677 436
imp 4678 89
imp 4679 89
imp 232 4680
imp 4681 89
imp 4682 89
all 4683
imp 4684 89
imp 4685 89
all 4686
imp 4687 89
imp 1399 4674
all 4689
all 4690
imp 4691 1423
imp 4692 89
imp 4693 89
imp 232 4694
imp 4695 89
imp 4696 89
all 4697
imp 4698 89
imp 4699 89
all 4700
imp 4701 89
imp 4688 4702
all 4703
all 4704
imp 2817 4705
all 4706
spec 1440 395 1770
spec 4707 252 4708
spec 4657 112 4709
mp 4591 4710 1770
spec 4567 5 4711
spec 4525 1 4712
mp 2648 4713 1770
subst 4484 1037 127 1770 4714
mp 4366 4457 4715
mp 4339 4716 1770
= 882 882
= 4319 4394
imp 4719 89
spec 4720 1 1770
refl 882
law 4722
mp 4718 4721 4723
intro 4724
subst 4328 882 17 4717 4725
mp 4323 1770 4726
intro 4727
gen 4728
mp 4313 4318 4729
intro 4730
dne 4731
mp 886 1770 4732
intro 4733
gen 4734
mp 131 1770 4735
intro 4736
dne 4737
intro 4738
intro 4739
intro 4740
gen 4741
gen 4742
gen 4743
gen 4744
gen 4745
mp 1483 4311 4746
intro 4747
imp 752 527
all 4749
all 4750
imp 4751 772
imp 4752 89
imp 4753 89
imp 232 4754
imp 4755 89
imp 4756 89
all 4757
imp 4758 89
imp 4759 89
all 4760
imp 4761 89
+ 400 748
= 169 4763
imp 4764 89
all 4765
imp 4766 89
imp 4767 527
all 4768
all 4769
+ 395 420
s 4771
* 4772 5
s 4773
= 1405 4774
imp 4775 89
all 4776
imp 4777 89
* 1 4774
+ 4779 1403
= 17 4780
imp 4781 89
all 4782
imp 4783 89
imp 4784 89
imp 4778 4785
imp 4786 89
imp 4787 89
imp 4770 4788
imp 4789 89
imp 4790 89
imp 232 4791
imp 4792 89
imp 4793 89
all 4794
imp 4795 89
imp 4796 89
all 4797
imp 4798 89
imp 4762 4799
all 4800
imp 1436 4801
all 4802
imp 236 416
all 4804
all 4805
imp 4806 343
imp 4807 89
imp 4808 89
imp 232 4809
imp 4810 89
imp 4811 89
all 4812
imp 4813 89
imp 4814 89
all 4815
imp 4816 89
+ 309 0
= 169 4818
imp 4819 89
all 4820
imp 4821 89
imp 4822 416
all 4823
all 4824
* 127 112
s 4826
+ 4827 1
+ 252 0
s 4829
* 4830 5
s 4831
= 4828 4832
imp 4833 89
all 4834
imp 4835 89
* 1 4832
+ 4837 4826
= 17 4838
imp 4839 89
all 4840
imp 4841 89
imp 4842 89
imp 4836 4843
imp 4844 89
imp 4845 89
imp 4825 4846
imp 4847 89
imp 4848 89
imp 232 4849
imp 4850 89
imp 4851 89
all 4852
imp 4853 89
imp 4854 89
all 4855
imp 4856 89
imp 4817 4857
all 4858
ind 1436
+ 400 0
= 169 4861
imp 4862 89
all 4863
imp 4864 89
imp 4865 527
all 4866
all 4867
+ 395 0
s 4869
* 4870 5
s 4871
= 330 4872
imp 4873 89
all 4874
imp 4875 89
* 1 4872
+ 4877 112
= 17 4878
imp 4879 89
all 4880
imp 4881 89
imp 4882 89
imp 4876 4883
imp 4884 89
imp 4885 89
imp 4868 4886
imp 4887 89
imp 4888 89
imp 232 4889
imp 4890 89
imp 4891 89
all 4892
imp 4893 89
imp 4894 89
all 4895
imp 4896 89
= 1 69
= 70 17
imp 2936 721
spec 723 112 1770
spec 4900 1 4901
mp 4817 4902 1770
subst 2922 1 51 4903 3040
spec 53 5 1770
subst 4899 51 1 4904 4905
refl 59
law 4907
subst 4898 59 5 4906 4908
imp 1069 527
all 4910
all 4911
= 1557 2958
imp 4913 89
all 4914
imp 4915 89
+ 2963 252
= 17 4917
imp 4918 89
all 4919
imp 4920 89
imp 4921 89
imp 4916 4922
imp 4923 89
imp 4924 89
imp 4912 4925
imp 4926 89
imp 4927 89
imp 232 4928
imp 4929 89
imp 4930 89
all 4931
imp 4932 89
imp 4933 89
all 4934
imp 4935 89
+ 17 0
+ 112 0
= 1 4938
add0 17
law 4940
refl 4937
law 4942
subst 4939 4937 17 4941 4943
subst 4936 17 4937 4944 1770
subst 4897 5 59 4909 4945
intro 4946
gen 4947
mp 4859 4860 4948
= 5 3873
imp 4950 89
imp 2566 4951
imp 4952 89
imp 4953 89
all 4954
= 169 1849
imp 4956 89
all 4957
imp 4958 89
imp 4959 1525
all 4960
all 4961
s 531
* 4963 5
s 4964
= 330 4965
imp 4966 89
all 4967
imp 4968 89
* 1 4965
+ 4970 112
= 17 4971
imp 4972 89
all 4973
imp 4974 89
imp 4975 89
imp 4969 4976
imp 4977 89
imp 4978 89
imp 4962 4979
imp 4980 89
imp 4981 89
imp 232 4982
imp 4983 89
imp 4984 89
all 4985
imp 4986 89
imp 4987 89
all 4988
imp 4989 89
* 1 395
= 5 4991
imp 4992 89
imp 3503 4993
imp 4994 89
imp 4995 89
all 4996
imp 4997 89
imp 4990 4998
imp 752 2517
all 5000
all 5001
imp 5002 772
imp 5003 89
imp 5004 89
imp 232 5005
imp 5006 89
imp 5007 89
all 5008
imp 5009 89
imp 5010 89
all 5011
imp 5012 89
* 1 309
= 5 5014
imp 5015 89
imp 4256 5016
imp 5017 89
imp 5018 89
all 5019
imp 5020 89
imp 5013 5021
all 5022
spec 808 127 1770
spec 5023 5 5024
spec 4999 1 5025
mp 4762 5026 1770
+ 511 1849
= 169 5028
imp 5029 89
all 5030
imp 5031 89
imp 5032 1525
all 5033
all 5034
* 395 127
s 5036
+ 5037 1
+ 309 531
s 5039
* 5040 5
s 5041
= 5038 5042
imp 5043 89
all 5044
imp 5045 89
* 1 5042
+ 5047 5036
= 17 5048
imp 5049 89
all 5050
imp 5051 89
imp 5052 89
imp 5046 5053
imp 5054 89
imp 5055 89
imp 5035 5056
imp 5057 89
imp 5058 89
imp 232 5059
imp 5060 89
imp 5061 89
all 5062
imp 5063 89
imp 5064 89
all 5065
imp 5066 89
+ 1509 1945
= 169 5068
imp 5069 89
all 5070
imp 5071 89
imp 5072 2517
all 5073
all 5074
s 4763
* 5076 5
s 5077
= 330 5078
imp 5079 89
all 5080
imp 5081 89
* 1 5078
+ 5083 112
= 17 5084
imp 5085 89
all 5086
imp 5087 89
imp 5088 89
imp 5082 5089
imp 5090 89
imp 5091 89
imp 5075 5092
imp 5093 89
imp 5094 89
imp 232 5095
imp 5096 89
imp 5097 89
all 5098
imp 5099 89
imp 5100 89
all 5101
imp 5102 89
* 882 252
* 4394 395
= 5105 1
* 112 3873
* 127 691
= 5108 4319
= 1 17
refl 5
law 5111
subst 5110 5 3873 1770 5112
refl 5107
law 5114
subst 5109 3873 5 5113 5115
* 1 1219
= 1 5108
= 5108 1
* 798 252
* 452 1
* 5 4319
= 5121 5122
spec 86 1 1770
spec 85 112 5124
spec 5123 252 5125
= 5105 4991
* 1 127
= 4319 5128
spec 66 112 1770
spec 5129 1 5130
refl 5104
law 5132
subst 5127 882 798 5131 5133
= 1 5105
* 4394 1
* 127 59
= 5136 5137
* 252 5
* 5139 1
* 252 59
= 5140 5141
all 5142
spec 86 112 1770
spec 5143 1 5144
spec 5138 252 5145
subst 5135 5104 5107 5146 5133
subst 5119 5104 5120 5134 5147
subst 5119 5120 5117 5126 5148
subst 5118 5107 5117 5149 5115
subst 5106 5120 5117 5126 5134
subst 5106 5117 5107 5150 5151
subst 5106 5107 148 5116 5152
imp 1069 2517
all 5154
all 5155
* 4367 511
s 5157
+ 5158 1
= 5159 2958
imp 5160 89
all 5161
imp 5162 89
+ 2963 5157
= 17 5164
imp 5165 89
all 5166
imp 5167 89
imp 5168 89
imp 5163 5169
imp 5170 89
imp 5171 89
imp 5156 5172
imp 5173 89
imp 5174 89
imp 232 5175
imp 5176 89
imp 5177 89
all 5178
imp 5179 89
imp 5180 89
all 5181
imp 5182 89
s 133
+ 127 168
+ 252 112
s 5186
= 5187 1
+ 17 127
+ 51 5189
+ 252 329
= 1 5191
= 5191 1
+ 51 17
+ 127 5194
+ 51 112
+ 252 5196
= 5197 1
+ 51 133
+ 51 5186
= 5200 304
+ 1 252
= 1501 5202
spec 15 127 1770
spec 5203 17 5204
refl 5199
law 5206
subst 5201 133 5189 5205 5207
+ 252 304
+ 51 1501
= 5209 5210
+ 395 8
+ 5 1933
= 5212 5213
all 5214
spec 34 127 1770
spec 5215 51 5216
spec 5211 17 5217
subst 5198 5199 5190 5208 5218
= 5191 1501
= 329 1
+ 17 51
+ 1 112
= 113 5223
spec 15 17 1770
spec 5224 51 5225
+ 112 51
= 1 5227
= 5227 1
s 4937
s 4938
= 5231 193
refl 5230
law 5233
subst 5232 4937 17 4941 5234
addS 17 0
law 5236
subst 5229 5230 168 5235 5237
refl 5222
law 5239
subst 5228 5222 168 5238 5240
subst 5221 5222 5194 5226 5241
refl 5185
law 5243
subst 5220 168 5194 5242 5244
subst 5193 5195 5190 5219 5245
subst 5192 5185 5190 5246 5244
+ 5189 51
+ 112 252
+ 5249 51
= 5250 1
+ 51 127
+ 17 5252
+ 112 304
+ 51 113
= 5254 5255
+ 127 8
+ 5 128
= 5257 5258
all 5259
spec 34 17 1770
spec 5260 51 5261
spec 5256 127 5262
+ 127 51
+ 17 5264
+ 252 51
+ 112 5266
= 5267 113
spec 5203 51 5204
refl 5265
law 5270
subst 5268 5264 5252 5269 5271
+ 5249 1
+ 112 1501
= 5273 5274
+ 127 5
+ 5276 1
= 5277 5257
all 5278
spec 23 17 1770
spec 5279 127 5280
spec 5275 51 5281
subst 5251 5265 5253 5272 5282
subst 5251 5253 5190 5263 5283
s 5189
= 1 5250
+ 5189 0
s 5287
+ 5249 0
s 5289
= 5290 193
add0 5189
law 5292
refl 5288
law 5294
subst 5291 5287 5189 5293 5295
addS 5189 0
law 5297
subst 5251 5288 5285 5296 5298
refl 5248
law 5300
subst 5286 5248 5285 5299 5301
= 5187 193
refl 5184
law 5304
subst 5303 133 5189 5205 5305
subst 5188 5285 5248 5302 5306
subst 5188 5248 5190 5284 5307
subst 5188 5190 5185 5247 5308
+ 511 309
= 169 5310
imp 5311 89
all 5312
imp 5313 89
imp 5314 1525
all 5315
all 5316
+ 309 252
s 5318
* 5319 5
s 5320
= 4342 5321
imp 5322 89
all 5323
imp 5324 89
* 1 5321
+ 5326 4340
= 17 5327
imp 5328 89
all 5329
imp 5330 89
imp 5331 89
imp 5325 5332
imp 5333 89
imp 5334 89
imp 5317 5335
imp 5336 89
imp 5337 89
imp 232 5338
imp 5339 89
imp 5340 89
all 5341
imp 5342 89
imp 5343 89
all 5344
imp 5345 89
+ 1509 400
= 169 5347
imp 5348 89
all 5349
imp 5350 89
imp 5351 2517
all 5352
all 5353
s 1395
* 5355 5
s 5356
= 330 5357
imp 5358 89
all 5359
imp 5360 89
* 1 5357
+ 5362 112
= 17 5363
imp 5364 89
all 5365
imp 5366 89
imp 5367 89
imp 5361 5368
imp 5369 89
imp 5370 89
imp 5354 5371
imp 5372 89
imp 5373 89
imp 232 5374
imp 5375 89
imp 5376 89
all 5377
imp 5378 89
imp 5379 89
all 5380
imp 5381 89
s 5347
= 169 5383
imp 5384 89
all 5385
imp 5386 89
imp 5387 2517
all 5388
all 5389
s 5355
* 5391 5
s 5392
= 4061 5393
imp 5394 89
all 5395
imp 5396 89
* 1 5393
+ 5398 4059
= 17 5399
imp 5400 89
all 5401
imp 5402 89
imp 5403 89
imp 5397 5404
imp 5405 89
imp 5406 89
imp 5390 5407
imp 5408 89
imp 5409 89
imp 232 5410
imp 5411 89
imp 5412 89
all 5413
imp 5414 89
imp 5415 89
all 5416
imp 5417 89
imp 5382 5418
spec 4118 133 4119
spec 5419 882 5420
= 4495 5357
imp 5422 89
all 5423
imp 5424 89
+ 5362 4493
= 17 5426
imp 5427 89
all 5428
imp 5429 89
imp 5430 89
imp 5425 5431
imp 5432 89
imp 5433 89
imp 5354 5434
imp 5435 89
imp 5436 89
imp 232 5437
imp 5438 89
imp 5439 89
all 5440
imp 5441 89
imp 5442 89
all 5443
imp 5444 89
imp 3503 5445
spec 5446 1 1770
mp 2566 5447 1770
mp 5346 5421 5448
subst 5183 5184 5185 5309 5449
subst 5103 5104 148 5153 5450
intro 5451
mp 4950 1770 1770
intro 5453
intro 5454
mp 4952 1770 5455
intro 5456
dne 5457
mp 4950 5452 5458
intro 5459
mp 2566 1770 1770
intro 5461
intro 5462
mp 4952 1770 5463
intro 5464
dne 5465
mp 2566 5460 5466
intro 5467
mp 4953 5468 1770
mp 5067 1770 5469
intro 5470
gen 5471
mp 4955 5027 5472
intro 5473
dne 5474
intro 5475
gen 5476
intro 5477
gen 5478
mp 4803 4949 5479
intro 5480
gen 5481
gen 5482
gen 5483
mp 1441 4748 5484
intro 5485
imp 4959 416
all 5487
all 5488
= 563 4965
imp 5490 89
all 5491
imp 5492 89
+ 4970 127
= 17 5494
imp 5495 89
all 5496
imp 5497 89
imp 5498 89
imp 5493 5499
imp 5500 89
imp 5501 89
imp 5489 5502
imp 5503 89
imp 5504 89
imp 232 5505
imp 5506 89
imp 5507 89
all 5508
imp 5509 89
imp 5510 89
all 5511
imp 5512 89
imp 5489 4979
imp 5514 89
imp 5515 89
imp 232 5516
imp 5517 89
imp 5518 89
all 5519
imp 5520 89
imp 5521 89
all 5522
imp 5523 89
imp 5524 104
imp 5513 5525
all 5526
all 5527
imp 1378 5528
all 5529
= 563 219
imp 5531 89
all 5532
imp 5533 89
+ 224 127
= 17 5535
imp 5536 89
all 5537
imp 5538 89
imp 5539 89
imp 5534 5540
imp 5541 89
imp 5542 89
imp 328 5543
imp 5544 89
imp 5545 89
imp 232 5546
imp 5547 89
imp 5548 89
all 5549
imp 5550 89
imp 5551 89
all 5552
imp 5553 89
imp 354 104
imp 5554 5555
all 5556
all 5557
ind 1378
imp 4817 721
spec 723 17 1770
spec 5560 1 5561
mp 354 5562 1770
subst 2922 1 51 5563 3040
spec 5560 5 5561
mp 5554 5565 1770
subst 3348 51 1 5564 5566
intro 5567
intro 5568
gen 5569
gen 5570
mp 5558 5559 5571
imp 1448 1541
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
= 17 5128
imp 5584 89
imp 5583 5585
imp 5586 89
imp 5587 89
all 5588
imp 3881 527
all 5590
all 5591
= 330 3890
imp 5593 89
all 5594
imp 5595 89
+ 3895 112
= 17 5597
imp 5598 89
all 5599
imp 5600 89
imp 5601 89
imp 5596 5602
imp 5603 89
imp 5604 89
imp 5592 5605
imp 5606 89
imp 5607 89
imp 232 5608
imp 5609 89
imp 5610 89
all 5611
imp 5612 89
imp 5613 89
all 5614
imp 5615 89
imp 4168 1996
imp 5617 89
imp 5618 89
imp 232 5619
imp 5620 89
imp 5621 89
all 5622
imp 5623 89
imp 5624 89
all 5625
imp 5626 89
imp 5627 4951
imp 5628 89
imp 5629 89
all 5630
imp 5631 89
imp 5616 5632
imp 752 1525
all 5634
all 5635
imp 5636 772
imp 5637 89
imp 5638 89
imp 232 5639
imp 5640 89
imp 5641 89
all 5642
imp 5643 89
imp 5644 89
all 5645
imp 5646 89
imp 510 2517
all 5648
all 5649
imp 5650 547
imp 5651 89
imp 5652 89
imp 232 5653
imp 5654 89
imp 5655 89
all 5656
imp 5657 89
imp 5658 89
all 5659
imp 5660 89
imp 5661 4993
imp 5662 89
imp 5663 89
all 5664
imp 5665 89
imp 5647 5666
all 5667
spec 808 112 1770
spec 5668 17 5669
spec 5633 5 5670
mp 5513 5671 1770
= 17 3873
imp 5673 89
imp 5627 5674
imp 5675 89
imp 5676 89
all 5677
= 563 3890
imp 5679 89
all 5680
imp 5681 89
+ 3895 127
= 17 5683
imp 5684 89
all 5685
imp 5686 89
imp 5687 89
imp 5682 5688
imp 5689 89
imp 5690 89
imp 5592 5691
imp 5692 89
imp 5693 89
imp 232 5694
imp 5695 89
imp 5696 89
all 5697
imp 5698 89
imp 5699 89
all 5700
imp 5701 89
imp 3924 1525
all 5703
all 5704
= 330 3933
imp 5706 89
all 5707
imp 5708 89
+ 3938 112
= 17 5710
imp 5711 89
all 5712
imp 5713 89
imp 5714 89
imp 5709 5715
imp 5716 89
imp 5717 89
imp 5705 5718
imp 5719 89
imp 5720 89
imp 232 5721
imp 5722 89
imp 5723 89
all 5724
imp 5725 89
imp 5726 89
all 5727
imp 5728 89
imp 4189 1961
imp 5730 89
imp 5731 89
imp 232 5732
imp 5733 89
imp 5734 89
all 5735
imp 5736 89
imp 5737 89
all 5738
imp 5739 89
imp 5740 4993
imp 5741 89
imp 5742 89
all 5743
imp 5744 89
imp 5729 5745
spec 5023 112 5024
spec 5746 5 5747
mp 5702 5748 1770
= 112 17
= 127 1
* 17 395
= 5752 1
mp 5673 1770 1770
intro 5754
intro 5755
mp 5675 1770 5756
intro 5757
dne 5758
subst 2299 17 3873 5759 2316
= 5752 4991
imp 4168 2337
imp 5762 89
imp 5763 89
imp 232 5764
imp 5765 89
imp 5766 89
all 5767
imp 5768 89
imp 5769 89
all 5770
imp 5771 89
= 1557 1947
imp 5773 89
all 5774
imp 5775 89
+ 1952 252
= 17 5777
imp 5778 89
all 5779
imp 5780 89
imp 5781 89
imp 5776 5782
imp 5783 89
imp 5784 89
imp 4189 5785
imp 5786 89
imp 5787 89
imp 232 5788
imp 5789 89
imp 5790 89
all 5791
imp 5792 89
imp 5793 89
all 5794
imp 5795 89
imp 5740 3348
imp 5796 5797
imp 4602 104
imp 4242 5799
all 5800
spec 5801 5 1770
spec 5798 1 5802
= 112 253
imp 5804 89
imp 5772 5805
mp 5772 1770 1770
intro 5807
intro 5808
mp 5806 1770 5809
intro 5810
dne 5811
mp 5772 5803 5812
mp 5627 1770 1770
intro 5814
intro 5815
mp 5675 1770 5816
intro 5817
dne 5818
mp 5627 5813 5819
refl 253
law 5821
subst 5761 5 1 5820 5822
subst 5753 3873 17 5760 5823
mp 5804 1770 1770
intro 5825
intro 5826
mp 5806 1770 5827
intro 5828
dne 5829
subst 5751 253 17 5824 5830
mp 5750 1770 5831
intro 5832
gen 5833
mp 5678 5749 5834
intro 5835
dne 5836
mp 37 1770 5837
intro 5838
gen 5839
mp 5589 5672 5840
intro 5841
dne 5842
intro 5843
intro 5844
gen 5845
gen 5846
intro 5847
gen 5848
mp 5530 5572 5849
gen 5850
mp 1380 5486 5851
intro 5852
imp 783 89
all 5854
imp 5855 89
imp 1348 5856
all 5857
imp 720 89
all 5859
imp 5860 89
ind 1348
spec 5859 51 1770
spec 287 1 1770
mp 287 5863 5864
intro 5865
mp 5861 5862 5866
imp 5524 89
all 5868
imp 5869 89
* 1 17
spec 5868 5871 1770
* 112 395
s 5873
+ 5874 1
= 5875 4965
imp 5876 89
all 5877
imp 5878 89
+ 4970 5873
= 17 5880
imp 5881 89
all 5882
imp 5883 89
imp 5884 89
imp 5879 5885
imp 5886 89
imp 5887 89
imp 5489 5888
imp 5889 89
imp 5890 89
imp 232 5891
imp 5892 89
imp 5893 89
all 5894
imp 5895 89
imp 5896 89
all 5897
imp 5898 89
imp 797 5899
* 112 309
s 5901
+ 5902 1
= 5903 758
imp 5904 89
all 5905
imp 5906 89
+ 763 5901
= 17 5908
imp 5909 89
all 5910
imp 5911 89
imp 5912 89
imp 5907 5913
imp 5914 89
imp 5915 89
imp 4751 5916
imp 5917 89
imp 5918 89
imp 232 5919
imp 5920 89
imp 5921 89
all 5922
imp 5923 89
imp 5924 89
all 5925
imp 5926 89
imp 1394 5927
all 5928
spec 1248 17 1770
spec 5929 5 5930
spec 5900 1 5931
mp 831 5932 1770
mp 1245 5872 5933
intro 5934
mp 5870 1770 5935
intro 5936
gen 5937
mp 1347 1770 5938
intro 5939
dne 5940
intro 5941
gen 5942
mp 5858 5867 5943
gen 5944
mp 1350 5853 5945
intro 5946
+ 148 1
= 5948 17
imp 5949 89
all 5950
imp 5951 89
= 113 148
imp 5953 89
all 5954
imp 5955 89
= 128 146
imp 5957 89
all 5958
imp 5959 89
= 147 5
imp 5961 89
all 5962
imp 5963 89
imp 5964 1117
imp 5960 5965
imp 108 2321
imp 1880 5967
all 5968
spec 125 17 1770
spec 5969 70 5970
spec 5966 5 5971
= 128 4394
imp 5973 89
all 5974
imp 5975 89
imp 308 5976
spec 903 17 1770
spec 5977 1 5978
spec 2115 1 2116
mp 97 5980 3062
subst 191 0 1 1770 2121
mp 191 1770 5982
intro 5983
mp 2113 5981 5984
mp 308 5979 5985
mp 5956 5972 5986
= 148 1
imp 5988 5964
spec 110 70 1770
spec 5989 5 5990
mp 1338 5991 1770
mp 5952 5987 5992
intro 5993
* 17 0
mul0 17
law 5996
= 148 882
refl 70
law 5999
subst 5998 1 0 1770 6000
subst 5988 5995 0 5997 6001
= 1 148
subst 6003 70 5 1770 6000
subst 3348 70 0 6002 6004
mp 393 1770 6005
intro 6006
mp 192 5994 6007
mp 117 1770 6008
intro 6009
gen 6010
mp 1340 1770 6011
intro 6012
dne 6013
intro 6014
intro 6015
gen 6016
gen 6017
mp 1345 5947 6018
intro 6019
imp 296 89
spec 198 1 1770
mp 192 6022 1770
imp 1642 89
all 6024
imp 6025 89
= 330 691
imp 6027 89
all 6028
imp 6029 89
imp 6030 89
imp 451 6031
imp 6032 89
imp 6033 89
imp 3430 6034
imp 6035 89
imp 6036 89
all 6037
imp 6038 89
imp 387 6039
imp 1500 6040
imp 6041 89
imp 394 6042
imp 6043 89
imp 6044 89
imp 3416 6045
imp 6046 89
imp 6047 89
all 6048
imp 6049 89
subst 5110 5 193 1770 5112
= 1265 691
imp 6052 89
all 6053
imp 6054 89
imp 6055 89
imp 1263 6056
imp 6057 89
imp 6058 89
imp 3430 6059
imp 6060 89
imp 6061 89
all 6062
imp 6063 89
imp 1259 6064
imp 1500 6065
imp 6066 89
imp 1255 6067
imp 6068 89
imp 6069 89
imp 3416 6070
imp 6071 89
imp 6072 89
all 6073
imp 6074 89
spec 1291 17 1770
imp 391 89
imp 1117 89
= 7 127
imp 6079 89
all 6080
imp 6081 89
imp 6078 6082
spec 486 17 1770
spec 6083 51 6084
mp 6077 6085 1770
mp 383 6076 6086
spec 6075 1 6087
subst 6050 193 5 6051 6088
mp 6026 1770 6089
intro 6090
gen 6091
mp 196 6023 6092
intro 6093
dne 6094
mp 1335 1770 6095
intro 6096
spec 1333 0 1770
imp 391 297
imp 4817 863
imp 6100 89
imp 6101 89
all 6102
imp 6103 89
imp 308 6104
imp 383 6105
imp 6106 89
imp 299 6107
imp 6108 89
imp 6109 89
imp 6099 6110
imp 6111 89
spec 1328 5 1770
subst 6112 0 1 4297 6113
mp 376 6098 6114
intro 6115
mp 1335 1770 6116
intro 6117
mp 192 6097 6118
intro 6119
dne 6120
mp 1335 1770 6121
intro 6122
imp 391 6112
spec 1331 5 1770
spec 6124 1 6125
mp 296 6126 1770
mp 376 6098 6127
intro 6128
mp 1335 1770 6129
intro 6130
mp 6021 6123 6131
intro 6132
dne 6133
gen 6134
gen 6135
mp 1337 6020 6136
intro 6137
mp 298 1770 3390
spec 181 51 1770
imp 121 1253
imp 383 6141
imp 108 1253
imp 303 6143
all 6144
spec 125 216 1770
spec 6145 5 6146
spec 6142 51 6147
mp 303 6148 1770
mp 296 6149 1770
mp 1653 6140 6150
intro 6151
dne 6152
intro 6153
intro 6154
mp 370 3391 6155
intro 6156
mp 373 6139 6157
intro 6158
intro 6159
gen 6160
gen 6161
mp 1332 6138 6162
intro 6163
mp 1297 1770 3390
mp 1298 1770 3390
= 2 0
imp 6167 89
all 6168
imp 6169 89
imp 97 308
imp 1302 6171
spec 2433 0 2434
spec 6172 0 6173
mp 1302 6174 1770
spec 92 0 1770
mp 6170 6175 6176
mp 1302 2430 6177
intro 6178
dne 6179
intro 6180
intro 6181
mp 1322 6166 6182
intro 6183
mp 1325 6165 6184
intro 6185
gen 6186
mp 1329 6164 6187
intro 6188
s 6
= 6190 0
imp 6191 191
= 304 256
imp 6193 89
all 6194
imp 6195 89
= 8 1264
imp 6197 89
all 6198
imp 6199 89
s 1264
+ 6201 1
= 6202 452
imp 6203 89
all 6204
imp 6205 89
imp 6206 89
imp 6200 6207
imp 6208 89
imp 6209 89
imp 447 6210
imp 6211 89
imp 6212 89
all 6213
imp 6214 89
imp 6196 6215
imp 383 6216
imp 6217 89
imp 6192 6218
imp 6219 89
imp 6220 89
imp 392 6221
imp 6222 89
imp 6223 89
all 6224
imp 6225 89
imp 1289 6226
all 6227
= 51 0
imp 6229 191
= 304 51
imp 6231 89
all 6232
imp 6233 89
= 217 355
imp 6235 89
all 6236
imp 6237 89
imp 6238 89
imp 1296 6239
imp 6240 89
imp 6241 89
imp 831 6242
imp 6243 89
imp 6244 89
all 6245
imp 6246 89
imp 6234 6247
imp 303 6248
imp 6249 89
imp 6230 6250
imp 6251 89
imp 6252 89
imp 1597 6253
imp 6254 89
imp 6255 89
all 6256
imp 6257 89
ind 1289
imp 6229 297
= 217 1307
imp 6261 89
all 6262
imp 6263 89
imp 6264 89
imp 1296 6265
imp 6266 89
imp 6267 89
imp 720 6268
imp 6269 89
imp 6270 89
all 6271
imp 6272 89
imp 6234 6273
imp 1253 6274
imp 6275 89
imp 6260 6276
imp 6277 89
imp 6278 89
imp 1297 6279
imp 6280 89
spec 6256 0 1770
spec 378 1 1770
spec 377 51 6283
mp 1253 6284 1770
mp 6281 6282 6285
intro 6286
mp 6258 6259 6287
= 256 0
imp 6289 191
= 304 1264
imp 6291 89
all 6292
imp 6293 89
= 8 756
imp 6295 89
all 6296
imp 6297 89
s 756
+ 6299 1
= 6300 253
imp 6301 89
all 6302
imp 6303 89
imp 6304 89
imp 6298 6305
imp 6306 89
imp 6307 89
imp 1394 6308
imp 6309 89
imp 6310 89
all 6311
imp 6312 89
imp 6294 6313
imp 495 6314
imp 6315 89
imp 6290 6316
imp 6317 89
imp 6318 89
imp 1628 6319
imp 6320 89
imp 6321 89
all 6322
imp 6323 89
= 304 329
imp 6325 89
all 6326
imp 6327 89
= 168 0
imp 6329 191
= 8 420
imp 6331 89
all 6332
imp 6333 89
+ 756 1
= 6335 253
imp 6336 89
all 6337
imp 6338 89
imp 6339 89
imp 6334 6340
imp 6341 89
imp 6342 89
imp 1394 6343
imp 6344 89
imp 6345 89
all 6346
imp 6347 89
imp 6328 6348
imp 495 6349
imp 6350 89
imp 6330 6351
imp 6352 89
imp 6353 89
imp 1628 6354
imp 6355 89
imp 6356 6348
imp 6328 6357
imp 495 6358
imp 6047 6039
imp 387 6360
imp 1500 6361
all 6362
spec 478 17 1770
spec 6363 6 6364
spec 6359 1 6365
mp 383 6366 1770
spec 483 5 1770
mp 1259 6367 6368
mp 1286 6369 1770
= 1264 0
imp 6371 191
= 304 756
imp 6373 89
all 6374
imp 6375 89
= 8 4963
imp 6377 89
all 6378
imp 6379 89
s 4963
+ 6381 1
= 6382 691
imp 6383 89
all 6384
imp 6385 89
imp 6386 89
imp 6380 6387
imp 6388 89
imp 6389 89
imp 3430 6390
imp 6391 89
imp 6392 89
all 6393
imp 6394 89
imp 6376 6395
imp 1500 6396
imp 6397 89
imp 6372 6398
imp 6399 89
imp 6400 89
imp 3416 6401
imp 6402 89
imp 6403 89
all 6404
imp 6405 89
imp 503 1254
imp 6289 1254
imp 4959 527
all 6409
all 6410
imp 6411 4979
imp 6412 89
imp 6413 89
imp 232 6414
imp 6415 89
imp 6416 89
all 6417
imp 6418 89
imp 6419 89
all 6420
imp 6421 89
imp 6422 6308
imp 6423 89
imp 6424 89
all 6425
imp 6426 89
imp 6294 6427
imp 495 6428
imp 6429 89
imp 6408 6430
imp 6431 89
imp 6432 89
imp 6407 6433
imp 6434 89
spec 6404 6 1770
imp 1505 6329
imp 191 6329
imp 3884 5605
imp 6439 89
imp 6440 89
imp 232 6441
imp 6442 89
imp 6443 89
all 6444
imp 6445 89
imp 6446 89
all 6447
imp 6448 89
imp 6449 3733
imp 6450 89
imp 6451 89
all 6452
imp 6453 89
imp 308 6454
imp 1500 6455
imp 6456 89
imp 6438 6457
imp 6458 89
imp 6459 89
imp 6437 6460
imp 6461 89
+ 452 1
= 6463 1264
imp 6464 89
all 6465
imp 6466 89
* 17 252
+ 6468 1
= 6469 5
imp 6470 89
all 6471
imp 6472 89
= 8 6468
imp 6474 89
all 6475
imp 6476 89
= 452 1
imp 6477 6478
imp 6473 6479
spec 214 798 1770
spec 6480 256 6481
= 6300 5
imp 6483 89
all 6484
imp 6485 89
imp 6486 89
imp 6487 6298
spec 490 256 1770
spec 6488 798 6489
mp 6207 6490 1770
mp 6467 6482 6491
mp 1269 6492 1770
imp 752 416
all 6494
all 6495
= 5875 758
imp 6497 89
all 6498
imp 6499 89
+ 763 5873
= 17 6501
imp 6502 89
all 6503
imp 6504 89
imp 6505 89
imp 6500 6506
imp 6507 89
imp 6508 89
imp 6496 6509
imp 6510 89
imp 6511 89
imp 232 6512
imp 6513 89
imp 6514 89
all 6515
imp 6516 89
imp 6517 89
all 6518
imp 6519 89
imp 6422 6462
imp 1500 6521
imp 2498 393
= 169 310
imp 6524 89
all 6525
imp 6526 89
imp 6527 89
imp 204 6528
imp 6529 89
imp 6530 89
imp 5661 6531
imp 6532 89
imp 6533 89
all 6534
imp 6535 89
imp 308 6536
imp 2494 6537
imp 6538 89
imp 855 6539
imp 6540 89
imp 6541 89
imp 6523 6542
imp 6543 89
imp 3430 6544
imp 2494 6545
all 6546
spec 880 112 1770
spec 6547 6 6548
spec 6522 798 6549
mp 495 6550 1770
= 5903 4965
imp 6552 89
all 6553
imp 6554 89
+ 4970 5901
= 17 6556
imp 6557 89
all 6558
imp 6559 89
imp 6560 89
imp 6555 6561
imp 6562 89
imp 6563 89
imp 6411 6564
imp 6565 89
imp 6566 89
imp 232 6567
imp 6568 89
imp 6569 89
all 6570
imp 6571 89
imp 6572 89
all 6573
imp 6574 89
imp 558 6575
= 3887 758
imp 6577 89
all 6578
imp 6579 89
+ 763 3885
= 17 6581
imp 6582 89
all 6583
imp 6584 89
imp 6585 89
imp 6580 6586
imp 6587 89
imp 6588 89
imp 5636 6589
imp 6590 89
imp 6591 89
imp 232 6592
imp 6593 89
imp 6594 89
all 6595
imp 6596 89
imp 6597 89
all 6598
imp 6599 89
imp 3430 6600
all 6601
spec 1248 112 1770
spec 6602 5 6603
spec 6576 1 6604
mp 447 6605 1770
mp 6520 6551 6606
subst 6462 798 256 6493 6607
mp 6435 6436 6608
intro 6609
mp 6406 1770 6610
intro 6611
imp 6289 393
imp 558 6308
imp 6614 89
imp 6615 89
all 6616
imp 6617 89
imp 6294 6618
imp 495 6619
imp 6620 89
imp 6613 6621
imp 6622 89
imp 6623 89
imp 504 6624
imp 6625 89
spec 6404 5 1770
imp 6371 505
imp 1552 6390
imp 6629 89
imp 6630 89
all 6631
imp 6632 89
imp 6376 6633
imp 1500 6634
imp 6635 89
imp 6628 6636
imp 6637 89
imp 6638 89
imp 1506 6639
imp 6640 89
imp 6304 6641
imp 6298 6642
imp 558 6643
imp 6376 6644
imp 1500 6645
= 304 4963
imp 6647 89
all 6648
imp 6649 89
= 756 0
imp 6651 393
= 8 3888
imp 6653 89
all 6654
imp 6655 89
s 3888
+ 6657 1
= 6658 310
imp 6659 89
all 6660
imp 6661 89
imp 6662 89
imp 6656 6663
imp 6664 89
imp 6665 89
imp 5661 6666
imp 6667 89
imp 6668 89
all 6669
imp 6670 89
imp 6650 6671
imp 2494 6672
imp 6673 89
imp 6652 6674
imp 6675 89
imp 6676 89
imp 6523 6677
imp 6678 89
imp 6386 6679
imp 6380 6680
imp 3430 6681
imp 6650 6682
imp 2494 6683
all 6684
imp 2580 393
= 563 401
imp 6687 89
all 6688
imp 6689 89
imp 6690 89
imp 562 6691
imp 6692 89
imp 6693 89
imp 4256 6694
imp 6695 89
imp 6696 89
all 6697
imp 6698 89
imp 499 6699
imp 2575 6700
imp 6701 89
imp 506 6702
imp 6703 89
imp 6704 89
imp 6686 6705
imp 6706 89
imp 3450 6707
imp 451 6708
imp 2648 6709
imp 499 6710
imp 2575 6711
all 6712
all 6713
spec 592 112 1770
spec 6714 256 6715
spec 6685 5 6716
spec 6646 1 6717
mp 495 6718 1770
spec 483 168 1770
mp 6294 6719 6720
mp 447 6721 1770
= 330 1264
imp 6723 89
all 6724
imp 6725 89
= 25 420
imp 6727 89
all 6728
imp 6729 89
imp 1586 108
imp 6730 6731
spec 125 1 1770
spec 124 168 6733
spec 6732 256 6734
mp 1263 6735 1770
spec 102 168 1770
mp 6726 6736 6737
mp 6200 6722 6738
mp 6206 6739 1770
mp 6626 6627 6740
intro 6741
mp 6406 1770 6742
intro 6743
mp 6207 6612 6744
intro 6745
dne 6746
intro 6747
mp 1269 1770 1770
intro 6749
intro 6750
mp 1271 1770 6751
intro 6752
dne 6753
mp 1269 6748 6754
intro 6755
mp 1263 1770 1770
intro 6757
intro 6758
mp 1271 1770 6759
intro 6760
dne 6761
mp 1263 6756 6762
intro 6763
mp 1272 1770 1770
intro 6765
intro 6766
mp 1274 1770 6767
intro 6768
dne 6769
mp 1272 6764 6770
intro 6771
mp 447 1770 1770
intro 6773
intro 6774
mp 1274 1770 6775
intro 6776
dne 6777
mp 447 6772 6778
intro 6779
mp 1275 6780 1770
mp 6406 1770 6781
intro 6782
gen 6783
mp 1277 6370 6784
intro 6785
dne 6786
mp 6324 1770 6787
intro 6788
gen 6789
mp 1288 1770 6790
intro 6791
dne 6792
intro 6793
gen 6794
mp 6228 6288 6795
intro 6796
gen 6797
mp 1292 6189 6798
intro 6799
* 127 395
s 6801
+ 6802 1
= 6803 4965
imp 6804 89
all 6805
imp 6806 89
+ 4970 6801
= 17 6808
imp 6809 89
all 6810
imp 6811 89
imp 6812 89
imp 6807 6813
imp 6814 89
imp 6815 89
imp 5489 6816
imp 6817 89
imp 6818 89
imp 232 6819
imp 6820 89
imp 6821 89
all 6822
imp 6823 89
imp 6824 89
all 6825
imp 6826 89
* 252 309
s 6828
+ 6829 1
= 6830 3890
imp 6831 89
all 6832
imp 6833 89
+ 3895 6828
= 17 6835
imp 6836 89
all 6837
imp 6838 89
imp 6839 89
imp 6834 6840
imp 6841 89
imp 6842 89
imp 5592 6843
imp 6844 89
imp 6845 89
imp 232 6846
imp 6847 89
imp 6848 89
all 6849
imp 6850 89
imp 6851 89
all 6852
imp 6853 89
= 7 958
imp 6855 89
all 6856
imp 6857 89
* 1 958
+ 6859 5
= 395 6860
imp 6861 89
all 6862
imp 6863 89
imp 6864 89
imp 6858 6865
imp 6866 89
imp 6867 251
imp 3881 6868
all 6869
all 6870
imp 6871 89
imp 6842 6872
imp 6873 89
imp 6874 89
all 6875
imp 6876 89
imp 6877 89
all 6878
imp 1084 251
imp 3924 6880
all 6881
all 6882
imp 6883 89
imp 5717 6884
imp 6885 89
imp 6886 89
all 6887
imp 6888 89
imp 6889 89
all 6890
imp 6891 89
* 17 127
= 511 1154
imp 6894 89
all 6895
imp 6896 89
imp 6897 89
imp 1152 6898
imp 6899 89
imp 6900 251
imp 399 6901
all 6902
all 6903
imp 6904 89
imp 435 6905
imp 6906 89
imp 6907 89
all 6908
imp 6909 89
imp 6910 89
all 6911
imp 6912 89
all 6913
all 6914
spec 1177 5 1770
spec 6915 1 6916
spec 1175 329 6917
spec 6892 6893 6918
* 395 400
s 6920
+ 6921 1
= 6922 3933
imp 6923 89
all 6924
imp 6925 89
+ 3938 6920
= 17 6927
imp 6928 89
all 6929
imp 6930 89
imp 6931 89
imp 6926 6932
imp 6933 89
imp 6934 89
imp 5705 6935
imp 6936 89
imp 6937 89
imp 232 6938
imp 6939 89
imp 6940 89
all 6941
imp 6942 89
imp 6943 89
all 6944
imp 6945 89
imp 3971 2517
all 6947
all 6948
* 309 511
s 6950
+ 6951 1
= 6952 3977
imp 6953 89
all 6954
imp 6955 89
+ 3982 6950
= 17 6957
imp 6958 89
all 6959
imp 6960 89
imp 6961 89
imp 6956 6962
imp 6963 89
imp 6964 89
imp 6949 6965
imp 6966 89
imp 6967 89
imp 232 6968
imp 6969 89
imp 6970 89
all 6971
imp 6972 89
imp 6973 89
all 6974
imp 6975 89
= 112 225
imp 6977 89
all 6978
imp 6979 89
imp 6980 89
imp 223 6981
imp 6982 89
= 252 244
imp 6984 89
all 6985
imp 6986 89
imp 6987 89
imp 242 6988
imp 6989 89
= 252 1517
imp 6991 89
all 6992
imp 6993 89
imp 6994 89
imp 1516 6995
imp 6996 89
imp 6990 6997
imp 3924 6998
all 6999
all 7000
= 112 6927
imp 7002 89
all 7003
imp 7004 89
imp 7005 89
imp 6926 7006
imp 7007 89
imp 7008 89
imp 7001 7009
imp 7010 89
imp 7011 89
imp 6983 7012
imp 7013 89
imp 7014 89
all 7015
imp 7016 89
spec 6974 5 1770
spec 7015 1 1770
* 51 112
s 7020
= 217 7021
imp 7022 89
all 7023
imp 7024 89
* 1 7021
+ 7026 51
= 127 7027
imp 7028 89
all 7029
imp 7030 89
imp 7031 89
imp 7025 7032
imp 7033 89
= 304 748
imp 7035 89
all 7036
imp 7037 89
= 304 1849
imp 7039 89
all 7040
imp 7041 89
* 51 127
s 7043
= 7 7044
imp 7045 89
all 7046
imp 7047 89
* 1 7044
+ 7049 5
= 252 7050
imp 7051 89
all 7052
imp 7053 89
imp 7054 89
imp 7048 7055
imp 7056 89
* 51 17
s 7058
= 7 7059
imp 7060 89
all 7061
imp 7062 89
* 1 7059
+ 7064 5
= 112 7065
imp 7066 89
all 7067
imp 7068 89
imp 7069 89
imp 7063 7070
imp 7071 89
imp 7057 7072
imp 7042 7073
spec 6870 0 1770
spec 7074 51 7075
spec 483 252 1770
mp 7038 7076 7077
mp 7034 7078 1770
mp 232 1770 7079
= 5 309
imp 7081 89
* 256 252
s 7083
= 514 7084
imp 7085 89
all 7086
imp 7087 89
* 1 7084
+ 7089 512
= 395 7090
imp 7091 89
all 7092
imp 7093 89
imp 7094 89
imp 7088 7095
imp 7096 89
+ 256 1
= 7098 1945
imp 7099 89
all 7100
imp 7101 89
= 1265 3920
imp 7103 89
all 7104
imp 7105 89
* 1264 395
s 7107
= 7 7108
imp 7109 89
all 7110
imp 7111 89
* 1 7108
+ 7113 5
= 309 7114
imp 7115 89
all 7116
imp 7117 89
imp 7118 89
imp 7112 7119
imp 7120 89
* 1264 127
s 7122
= 7 7123
imp 7124 89
all 7125
imp 7126 89
* 1 7123
+ 7128 5
= 252 7129
imp 7130 89
all 7131
imp 7132 89
imp 7133 89
imp 7127 7134
imp 7135 89
imp 7121 7136
imp 7106 7137
* 1 400
imp 1161 6867
imp 3971 7140
all 7141
spec 7142 6 1770
spec 7138 7139 7143
= 1265 6
imp 7145 89
all 7146
imp 7147 89
imp 1765 7148
spec 175 6 1770
spec 7149 309 7150
mp 1445 7151 1770
mp 7102 7144 7152
= 330 511
imp 7154 89
all 7155
imp 7156 89
* 329 395
s 7158
= 7 7159
imp 7160 89
all 7161
imp 7162 89
* 1 7159
+ 7164 5
= 309 7165
imp 7166 89
all 7167
imp 7168 89
imp 7169 89
imp 7163 7170
imp 7171 89
= 1512 7108
imp 7173 89
all 7174
imp 7175 89
+ 7113 1510
= 309 7177
imp 7178 89
all 7179
imp 7180 89
imp 7181 89
imp 7176 7182
imp 7183 89
imp 7172 7184
imp 7157 7185
* 256 309
s 7187
= 2504 7188
imp 7189 89
all 7190
imp 7191 89
* 1 7188
+ 7193 2502
= 400 7194
imp 7195 89
all 7196
imp 7197 89
imp 7198 89
imp 7192 7199
imp 7200 89
imp 1161 7201
imp 1941 7202
all 7203
spec 7204 5 1770
spec 7186 1 7205
mp 1445 7206 1770
all 7142
imp 4016 1194
all 7209
all 7210
= 330 3920
imp 7212 89
all 7213
imp 7214 89
imp 683 7172
imp 7215 7216
imp 7211 7217
s 2583
= 169 7219
imp 7220 89
all 7221
imp 7222 89
* 168 511
s 7224
= 7 7225
imp 7226 89
all 7227
imp 7228 89
* 1 7225
+ 7230 5
= 1509 7231
imp 7232 89
all 7233
imp 7234 89
imp 7235 89
imp 7229 7236
imp 7237 89
imp 7238 1161
imp 7223 7239
all 7240
all 7241
imp 6867 1161
imp 3971 7243
imp 7242 7244
all 7245
* 168 1509
s 7247
= 7 7248
imp 7249 89
all 7250
imp 7251 89
* 1 7248
+ 7253 5
= 2501 7254
imp 7255 89
all 7256
imp 7257 89
imp 7258 89
imp 7252 7259
imp 7260 89
imp 7261 1193
imp 1069 7262
all 7263
all 7264
imp 1084 1193
imp 1201 7266
imp 7265 7267
all 7268
all 7269
* 168 2501
s 7271
= 7 7272
imp 7273 89
all 7274
imp 7275 89
* 1 7272
+ 7277 5
= 2583 7278
imp 7279 89
all 7280
imp 7281 89
imp 7282 89
imp 7276 7283
imp 7284 89
= 1509 1077
imp 7286 89
all 7287
imp 7288 89
imp 7289 89
imp 1075 7290
imp 7291 89
imp 7285 7292
imp 1069 7293
all 7294
all 7295
= 400 1125
imp 7297 89
all 7298
imp 7299 89
imp 7300 89
imp 1123 7301
imp 7302 89
imp 7303 7238
imp 1201 7304
imp 7296 7305
all 7306
all 7307
all 7308
* 168 2583
s 7310
= 7 7311
imp 7312 89
all 7313
imp 7314 89
* 1 7311
+ 7316 5
= 2665 7317
imp 7318 89
all 7319
imp 7320 89
imp 7321 89
imp 7315 7322
imp 7323 89
imp 7324 1084
imp 1069 7325
all 7326
all 7327
imp 1208 7261
imp 1201 7329
imp 7328 7330
all 7331
all 7332
all 7333
all 7334
= 2752 1186
imp 7336 89
all 7337
imp 7338 89
imp 7339 89
imp 1184 7340
imp 7341 89
imp 7342 1084
imp 1069 7343
all 7344
all 7345
= 2583 1077
imp 7347 89
all 7348
imp 7349 89
imp 7350 89
imp 1075 7351
imp 7352 89
imp 1208 7353
imp 1201 7354
imp 7346 7355
all 7356
all 7357
all 7358
all 7359
all 7360
spec 1217 252 1770
spec 7361 127 7362
spec 7335 112 7363
spec 7309 17 7364
spec 7270 1849 7365
spec 7246 5 7366
spec 7218 1 7367
mp 7208 7368 1770
mp 3881 7369 1770
mp 251 7370 1770
mp 6867 7207 7371
mp 7097 7153 7372
intro 7373
= 25 400
imp 7375 89
all 7376
imp 7377 89
imp 3348 89
imp 7379 1765
imp 121 7380
spec 210 5 1770
spec 7381 309 7382
= 330 6
imp 7384 89
all 7385
imp 7386 89
imp 7387 121
spec 896 5 1770
spec 7388 309 7389
mp 3881 7390 1770
mp 7378 7383 7391
mp 7082 7392 1770
mp 1445 7374 7393
mp 526 1770 7394
intro 7395
* 17 1509
s 7397
+ 7398 1
* 6190 127
s 7400
= 7399 7401
imp 7402 89
all 7403
imp 7404 89
* 1 7401
+ 7406 7397
= 252 7407
imp 7408 89
all 7409
imp 7410 89
imp 7411 89
imp 7405 7412
imp 7413 89
subst 5110 5 309 1770 5112
* 4020 127
s 7416
= 1512 7417
imp 7418 89
all 7419
imp 7420 89
* 1 7417
+ 7422 1510
= 252 7423
imp 7424 89
all 7425
imp 7426 89
imp 7427 89
imp 7421 7428
imp 7429 89
* 1945 112
s 7431
= 7 7432
imp 7433 89
all 7434
imp 7435 89
* 1 7432
+ 7437 5
= 127 7438
imp 7439 89
all 7440
imp 7441 89
imp 7442 89
imp 7436 7443
imp 7444 89
= 2012 7432
imp 7446 89
all 7447
imp 7448 89
+ 7437 309
= 127 7450
imp 7451 89
all 7452
imp 7453 89
imp 7454 89
imp 7449 7455
imp 7456 89
* 3920 127
s 7458
= 2053 7459
imp 7460 89
all 7461
imp 7462 89
* 1 7459
+ 7464 400
= 252 7465
imp 7466 89
all 7467
imp 7468 89
imp 7469 89
imp 7463 7470
imp 7471 89
= 7 7459
imp 7473 89
all 7474
imp 7475 89
+ 7464 5
= 252 7477
imp 7478 89
all 7479
imp 7480 89
imp 7481 89
imp 7476 7482
imp 7483 89
= 309 1
imp 7484 7485
imp 7472 7486
* 3967 252
s 7488
= 169 7489
imp 7490 89
all 7491
imp 7492 89
* 1 7489
+ 7494 17
= 395 7495
imp 7496 89
all 7497
imp 7498 89
imp 7499 89
imp 7493 7500
imp 7501 89
= 7 7489
imp 7503 89
all 7504
imp 7505 89
+ 7494 5
= 395 7507
imp 7508 89
all 7509
imp 7510 89
imp 7511 89
imp 7506 7512
imp 7513 89
imp 7514 104
imp 7502 7515
all 7516
= 169 7159
imp 7518 89
all 7519
imp 7520 89
+ 7164 17
= 309 7522
imp 7523 89
all 7524
imp 7525 89
imp 7526 89
imp 7521 7527
imp 7528 89
imp 7172 104
imp 7529 7530
all 7531
all 7532
= 400 664
imp 7534 89
all 7535
imp 7536 89
imp 7537 89
imp 662 7538
imp 7539 89
= 400 676
imp 7541 89
all 7542
imp 7543 89
imp 7544 89
imp 675 7545
imp 7546 89
imp 7547 104
imp 7540 7548
all 7549
all 7550
all 7551
spec 689 112 1770
spec 7552 17 7553
spec 7533 309 7554
spec 7517 395 7555
spec 7487 1 7556
* 1945 252
s 7558
= 2012 7559
imp 7560 89
all 7561
imp 7562 89
* 1 7559
+ 7564 309
= 395 7565
imp 7566 89
all 7567
imp 7568 89
imp 7569 89
imp 7563 7570
imp 7571 89
= 2053 1945
imp 7573 89
all 7574
imp 7575 89
+ 3920 1
= 7577 3920
imp 7578 89
all 7579
imp 7580 89
* 3920 395
s 7582
= 7 7583
imp 7584 89
all 7585
imp 7586 89
* 1 7583
+ 7588 5
= 309 7589
imp 7590 89
all 7591
imp 7592 89
imp 7593 89
imp 7587 7594
imp 7595 89
imp 7596 7484
imp 7581 7597
spec 7142 309 1770
spec 7598 395 7599
spec 92 1849 1770
mp 7576 7600 7601
mp 7572 7602 1770
mp 7457 7557 7603
= 169 1002
imp 7605 89
all 7606
imp 7607 89
* 1 1002
+ 7609 17
= 252 7610
imp 7611 89
all 7612
imp 7613 89
imp 7614 89
imp 7608 7615
imp 7616 89
subst 7617 5 309 1770 1770
mp 7445 7604 7618
subst 7430 395 1 7619 1770
subst 7414 309 5 7415 7620
mp 526 1770 7621
intro 7622
mp 7082 7396 7623
intro 7624
dne 7625
intro 7626
intro 7627
gen 7628
gen 7629
mp 5592 1770 7630
mp 6842 7631 1770
intro 7632
mp 6845 7080 7633
intro 7634
mp 6848 7019 7635
intro 7636
mp 7017 7018 7637
intro 7638
intro 7639
mp 6871 1770 1770
intro 7641
intro 7642
mp 6873 1770 7643
intro 7644
dne 7645
mp 6871 7640 7646
intro 7647
mp 6842 1770 1770
intro 7649
intro 7650
mp 6873 1770 7651
intro 7652
dne 7653
mp 6842 7648 7654
intro 7655
mp 6874 7656 1770
mp 6976 1770 7657
intro 7658
gen 7659
mp 6876 1770 7660
intro 7661
dne 7662
mp 6946 1770 7663
intro 7664
gen 7665
mp 6879 6919 7666
intro 7667
dne 7668
intro 7669
mp 435 1770 1770
intro 7671
intro 7672
mp 821 1770 7673
intro 7674
dne 7675
mp 435 7670 7676
intro 7677
mp 820 1770 1770
intro 7679
intro 7680
mp 821 1770 7681
intro 7682
dne 7683
mp 820 7678 7684
intro 7685
mp 822 1770 1770
intro 7687
intro 7688
mp 824 1770 7689
intro 7690
dne 7691
mp 822 7686 7692
intro 7693
mp 232 1770 1770
intro 7695
intro 7696
mp 824 1770 7697
intro 7698
dne 7699
mp 232 7694 7700
intro 7701
mp 825 7702 1770
mp 6854 1770 7703
intro 7704
gen 7705
mp 827 1770 7706
intro 7707
dne 7708
mp 6827 1770 7709
intro 7710
gen 7711
mp 830 1770 7712
intro 7713
dne 7714
intro 7715
gen 7716
gen 7717
gen 7718
mp 1249 6800 7719
intro 7720
* 329 309
s 7722
= 7 7723
imp 7724 89
all 7725
imp 7726 89
* 1 7723
+ 7728 5
= 400 7729
imp 7730 89
all 7731
imp 7732 89
imp 7733 89
imp 7727 7734
imp 7735 89
imp 7736 89
all 7737
imp 1193 89
all 7739
imp 7740 89
= 1509 244
imp 7742 89
all 7743
imp 7744 89
imp 7745 89
imp 242 7746
imp 7747 89
imp 7748 89
all 7749
imp 7750 89
all 7751
spec 746 395 1770
spec 7752 252 7753
spec 7741 5 7754
= 169 7723
imp 7756 89
all 7757
imp 7758 89
+ 7728 17
= 400 7760
imp 7761 89
all 7762
imp 7763 89
imp 7764 89
imp 7759 7765
imp 7766 89
* 420 400
s 7768
= 7 7769
imp 7770 89
all 7771
imp 7772 89
* 1 7769
+ 7774 5
= 511 7775
imp 7776 89
all 7777
imp 7778 89
imp 7779 89
imp 7773 7780
imp 7781 89
= 169 961
imp 7783 89
all 7784
imp 7785 89
* 1 961
+ 7787 17
= 395 7788
imp 7789 89
all 7790
imp 7791 89
imp 7792 89
imp 7786 7793
imp 7794 89
= 7 961
imp 7796 89
all 7797
imp 7798 89
+ 7787 5
= 395 7800
imp 7801 89
all 7802
imp 7803 89
imp 7804 89
imp 7799 7805
imp 7806 89
* 420 395
s 7808
= 169 7809
imp 7810 89
all 7811
imp 7812 89
* 1 7809
+ 7814 17
= 309 7815
imp 7816 89
all 7817
imp 7818 89
imp 7819 89
imp 7813 7820
imp 7821 89
= 7 7809
imp 7823 89
all 7824
imp 7825 89
+ 7814 5
= 309 7827
imp 7828 89
all 7829
imp 7830 89
imp 7831 89
imp 7826 7832
imp 7833 89
imp 7834 104
imp 7822 7835
* 531 309
s 7837
= 169 7838
imp 7839 89
all 7840
imp 7841 89
* 1 7838
+ 7843 17
= 400 7844
imp 7845 89
all 7846
imp 7847 89
imp 7848 89
imp 7842 7849
imp 7850 89
= 7 7838
imp 7852 89
all 7853
imp 7854 89
+ 7843 5
= 400 7856
imp 7857 89
all 7858
imp 7859 89
imp 7860 89
imp 7855 7861
imp 7862 89
imp 7863 104
imp 7851 7864
all 7865
* 329 400
s 7867
= 169 7868
imp 7869 89
all 7870
imp 7871 89
* 1 7868
+ 7873 17
= 511 7874
imp 7875 89
all 7876
imp 7877 89
imp 7878 89
imp 7872 7879
imp 7880 89
= 7 7868
imp 7882 89
all 7883
imp 7884 89
+ 7873 5
= 511 7886
imp 7887 89
all 7888
imp 7889 89
imp 7890 89
imp 7885 7891
imp 7892 89
imp 7893 104
imp 7881 7894
all 7895
all 7896
= 1509 664
imp 7898 89
all 7899
imp 7900 89
imp 7901 89
imp 662 7902
imp 7903 89
= 1509 676
imp 7905 89
all 7906
imp 7907 89
imp 7908 89
imp 675 7909
imp 7910 89
imp 7911 104
imp 7904 7912
all 7913
all 7914
all 7915
spec 689 252 1770
spec 7916 127 7917
spec 7897 17 7918
spec 7866 1 7919
spec 7836 5 7920
= 563 252
imp 7922 89
all 7923
imp 7924 89
imp 7782 7834
imp 7925 7926
imp 399 7239
all 7928
spec 7929 17 1770
spec 7927 1 7930
mp 3520 7931 1770
mp 7736 7932 1770
mp 7807 7921 7933
mp 7795 7934 1770
subst 7782 1 5 7935 1770
mp 7767 1770 7936
intro 7937
gen 7938
mp 7738 7755 7939
intro 7940
dne 7941
intro 7942
intro 7943
intro 7944
gen 7945
gen 7946
gen 7947
gen 7948
gen 7949
gen 7950
gen 7951
mp 1218 7721 7952
intro 7953
imp 562 908
imp 308 7955
all 7956
+ 252 17
+ 7958 1
= 7959 5
imp 7960 89
all 7961
imp 7962 89
imp 7963 89
imp 7957 7964
imp 7965 89
imp 7966 89
imp 308 7967
imp 7968 89
imp 7969 89
all 7970
+ 395 112
+ 7972 1
= 7973 5
imp 7974 89
all 7975
imp 7976 89
imp 7977 89
imp 911 7978
imp 7979 89
imp 7980 89
imp 308 7981
imp 7982 89
imp 7983 89
all 7984
imp 7985 89
spec 921 113 1770
spec 7986 5 7987
imp 1193 251
imp 510 7989
all 7990
all 7991
imp 7992 89
imp 1362 7993
imp 7994 89
imp 7995 89
all 7996
imp 7997 89
imp 7998 89
all 7999
imp 8000 89
imp 1161 1132
imp 399 8002
all 8003
all 8004
imp 8005 89
all 8006
imp 1556 908
imp 308 8008
all 8009
imp 1193 1132
imp 510 8011
all 8012
all 8013
imp 8014 89
all 8015
imp 8016 89
imp 2139 8017
imp 8010 8018
imp 308 8019
= 2576 5
imp 8021 89
all 8022
imp 8023 89
imp 7238 1132
imp 1069 8025
all 8026
all 8027
imp 8028 89
all 8029
imp 8030 89
imp 8024 8031
imp 911 8032
imp 308 8033
all 8034
= 2659 5
imp 8036 89
all 8037
imp 8038 89
= 2501 1077
imp 8040 89
all 8041
imp 8042 89
imp 8043 89
imp 1075 8044
imp 8045 89
imp 8046 1132
imp 1069 8047
all 8048
all 8049
imp 8050 89
all 8051
imp 8052 89
imp 8039 8053
imp 911 8054
imp 308 8055
all 8056
all 8057
spec 1145 127 1770
spec 8058 112 8059
spec 8035 17 8060
spec 8020 1 8061
mp 308 8062 1770
mp 7957 8063 1770
= 1501 7958
imp 8065 89
all 8066
imp 8067 89
= 1933 7972
imp 8069 89
all 8070
imp 8071 89
imp 7977 2139
imp 8072 8073
= 2576 17
imp 8075 89
all 8076
imp 8077 89
imp 108 8024
imp 8078 8079
all 8080
spec 125 127 1770
spec 8081 5276 8082
spec 8074 1 8083
= 5276 5276
spec 8066 5 1770
refl 5276
law 8087
mp 8085 8086 8088
intro 8089
mp 8068 8084 8090
mp 7963 8091 1770
mp 2321 8064 8092
imp 7238 251
imp 1445 8094
all 8095
all 8096
imp 8097 89
imp 3120 8098
imp 8099 89
imp 8100 89
all 8101
imp 8102 89
imp 8103 89
all 8104
imp 8105 89
* 531 112
s 8107
= 563 8108
imp 8109 89
all 8110
imp 8111 89
* 1 8108
+ 8113 127
= 5 8114
imp 8115 89
all 8116
imp 8117 89
imp 8118 89
imp 8112 8119
imp 8120 89
= 127 6860
imp 8122 89
all 8123
imp 8124 89
imp 8125 89
imp 6858 8126
imp 8127 89
= 112 6860
imp 8129 89
all 8130
imp 8131 89
imp 8132 89
imp 6858 8133
imp 8134 89
imp 8128 8135
imp 510 8136
all 8137
all 8138
imp 8139 89
imp 8121 8140
imp 8141 89
imp 8142 89
all 8143
imp 1556 993
imp 308 8145
all 8146
imp 1806 1055
imp 308 8148
all 8149
* 748 127
s 8151
= 169 8152
imp 8153 89
all 8154
imp 8155 89
* 1 8152
+ 8157 17
= 5 8158
imp 8159 89
all 8160
imp 8161 89
imp 8162 89
imp 8156 8163
imp 8164 89
= 252 1077
imp 8166 89
all 8167
imp 8168 89
imp 8169 89
imp 1075 8170
imp 8171 89
imp 8172 1091
imp 1445 8173
all 8174
all 8175
imp 8176 89
imp 8165 8177
imp 8178 89
imp 8179 89
all 8180
imp 8181 89
imp 451 8182
imp 8150 8183
imp 499 8184
imp 451 949
imp 308 8186
all 8187
= 5 7788
imp 8189 89
all 8190
imp 8191 89
imp 8192 89
imp 7786 8193
imp 8194 89
= 395 1154
imp 8196 89
all 8197
imp 8198 89
imp 8199 89
imp 1152 8200
imp 8201 89
= 112 1154
imp 8203 89
all 8204
imp 8205 89
imp 8206 89
imp 1152 8207
imp 8208 89
imp 8202 8209
imp 1069 8210
all 8211
all 8212
imp 8213 89
imp 8195 8214
imp 8215 89
imp 8216 89
all 8217
imp 8218 89
imp 562 8219
imp 8188 8220
imp 945 8221
all 8222
spec 1107 1 1770
spec 1106 5 8224
spec 8223 112 8225
spec 8185 17 8226
mp 387 8227 1770
mp 8147 8228 1770
= 7973 17
imp 8230 89
all 8231
imp 8232 89
= 113 7972
imp 8234 89
all 8235
imp 8236 89
+ 309 127
= 128 8238
imp 8239 89
all 8240
imp 8241 89
+ 8238 1
= 8243 5
imp 8244 89
all 8245
imp 8246 89
imp 8247 1117
imp 8242 8248
spec 5969 7958 5970
spec 8249 5 8250
+ 17 252
= 8252 7958
spec 8235 252 1770
spec 5224 252 5225
mp 8253 8254 8255
intro 8256
mp 8237 8251 8257
mp 8233 8258 1770
mp 117 8229 8259
= 1807 1851
imp 8261 89
all 8262
imp 8263 89
+ 1856 395
= 17 8265
imp 8266 89
all 8267
imp 8268 89
imp 8269 89
imp 8264 8270
imp 8271 89
imp 7261 251
imp 1845 8273
all 8274
all 8275
imp 8276 89
imp 8272 8277
imp 8278 89
imp 8279 89
all 8280
imp 8281 89
imp 8282 89
all 8283
imp 8284 89
spec 8283 1 1770
imp 1193 8135
imp 510 8287
all 8288
all 8289
imp 8290 89
imp 8121 8291
imp 8292 89
spec 8101 17 1770
mp 8121 1770 1770
= 330 400
imp 8296 89
all 8297
imp 8298 89
= 252 7165
imp 8300 89
all 8301
imp 8302 89
imp 8303 89
imp 7163 8304
imp 8305 89
= 127 7165
imp 8307 89
all 8308
imp 8309 89
imp 8310 89
imp 7163 8311
imp 8312 89
imp 8306 8313
imp 8299 8314
= 252 1154
imp 8316 89
all 8317
imp 8318 89
imp 8319 89
imp 1152 8320
imp 8321 89
imp 8202 8322
imp 1845 8323
all 8324
spec 8325 5 1770
spec 8315 1 8326
mp 510 8327 1770
* 329 511
s 8329
= 7 8330
imp 8331 89
all 8332
imp 8333 89
* 1 8330
+ 8335 5
= 1509 8336
imp 8337 89
all 8338
imp 8339 89
imp 8340 89
imp 8334 8341
imp 8342 89
imp 8343 8306
imp 8299 8344
imp 7261 8202
imp 1845 8346
all 8347
spec 8348 5 1770
spec 8345 1 8349
mp 510 8350 1770
mp 1193 8351 1770
mp 8128 8328 8352
intro 8353
intro 8354
gen 8355
gen 8356
mp 8290 8295 8357
intro 8358
mp 8293 8294 8359
intro 8360
mp 8103 8286 8361
intro 8362
intro 8363
mp 8139 1770 1770
intro 8365
intro 8366
mp 8141 1770 8367
intro 8368
dne 8369
mp 8139 8364 8370
intro 8371
intro 8295
intro 8373
mp 8141 1770 8374
intro 8375
dne 8376
mp 8121 8372 8377
intro 8378
mp 8142 8379 1770
mp 8285 1770 8380
intro 8381
gen 8382
mp 8144 8260 8383
intro 8384
dne 8385
mp 8106 1770 8386
intro 8387
gen 8388
mp 8007 8093 8389
intro 8390
dne 8391
intro 8392
mp 7963 1770 1770
intro 8394
intro 8395
mp 7965 1770 8396
intro 8397
dne 8398
mp 7963 8393 8399
intro 8400
mp 7957 1770 1770
intro 8402
intro 8403
mp 7965 1770 8404
intro 8405
dne 8406
mp 7957 8401 8407
intro 8408
mp 7966 1770 1770
intro 8410
intro 8411
mp 7968 1770 8412
intro 8413
dne 8414
mp 7966 8409 8415
intro 8416
mp 308 1770 1770
intro 8418
intro 8419
mp 7968 1770 8420
intro 8421
dne 8422
mp 308 8417 8423
intro 8424
mp 7969 8425 1770
mp 8001 1770 8426
intro 8427
gen 8428
mp 7971 7988 8429
intro 8430
dne 8431
gen 8432
gen 8433
gen 8434
gen 8435
mp 1178 7954 8436
intro 8437
= 169 127
imp 8439 89
all 8440
imp 8441 89
imp 1161 8135
imp 8442 8443
all 8444
all 8445
imp 8446 89
all 8447
imp 8448 89
imp 451 8449
all 8450
= 25 17
imp 8452 89
all 8453
imp 8454 89
spec 8450 5 1770
spec 92 5 1770
mp 8455 8456 8457
intro 8458
= 169 420
imp 8460 89
all 8461
imp 8462 89
imp 8463 8443
all 8464
all 8465
imp 8466 89
all 8467
imp 8468 89
imp 1000 8469
imp 8450 8470
all 8471
= 2 17
imp 8473 89
all 8474
imp 8475 89
imp 236 1133
all 8477
all 8478
imp 8479 89
all 8480
imp 8481 89
imp 8476 8482
ind 8450
= 0 244
imp 8485 89
all 8486
imp 8487 89
imp 8488 89
imp 242 8489
imp 8490 89
imp 6867 8491
imp 236 8492
all 8493
all 8494
spec 8480 0 1770
= 169 17
imp 8497 89
all 8498
imp 8499 89
spec 181 5 1770
= 330 0
imp 8502 89
all 8503
imp 8504 89
imp 97 1765
imp 8505 8506
imp 108 1586
imp 2291 8508
all 8509
spec 125 6 1770
spec 8510 0 8511
spec 8507 5 8512
mp 236 8513 1770
spec 97 5 1770
mp 8476 8514 8515
mp 8500 8501 8516
intro 8517
dne 8518
intro 8519
intro 8520
gen 8521
gen 8522
mp 8495 8496 8523
intro 8524
intro 8525
mp 8483 8484 8526
mp 451 1770 1770
= 169 531
imp 8529 89
all 8530
imp 8531 89
imp 1193 1091
imp 8532 8533
all 8534
all 8535
imp 8536 89
all 8537
imp 8538 89
imp 7172 89
all 8540
imp 1161 89
all 8542
imp 8543 89
= 511 244
imp 8545 89
all 8546
imp 8547 89
imp 8548 89
imp 242 8549
imp 8550 89
imp 8551 89
all 8552
imp 8553 89
all 8554
spec 746 252 1770
spec 8555 127 8556
spec 8544 5 8557
imp 7238 8209
imp 752 8559
all 8560
all 8561
imp 8562 89
all 8563
imp 8564 89
* 420 252
s 8566
= 169 8567
imp 8568 89
all 8569
imp 8570 89
* 1 8567
+ 8572 17
= 5 8573
imp 8574 89
all 8575
imp 8576 89
imp 8577 89
imp 8571 8578
imp 8579 89
imp 8322 8209
imp 399 8581
all 8582
all 8583
imp 8584 89
imp 8580 8585
imp 8586 89
imp 8587 89
all 8588
= 59 395
imp 8590 89
all 8591
imp 8592 89
imp 1556 8593
imp 308 8594
all 8595
* 531 395
s 8597
= 169 8598
imp 8599 89
all 8600
imp 8601 89
* 1 8598
+ 8603 17
= 5 8604
imp 8605 89
all 8606
imp 8607 89
imp 8608 89
imp 8602 8609
imp 8610 89
= 395 1186
imp 8612 89
all 8613
imp 8614 89
imp 8615 89
imp 1184 8616
imp 8617 89
= 112 1186
imp 8619 89
all 8620
imp 8621 89
imp 8622 89
imp 1184 8623
imp 8624 89
imp 8618 8625
imp 510 8626
all 8627
all 8628
imp 8629 89
imp 8611 8630
imp 8631 89
imp 8632 89
all 8633
imp 8634 89
imp 1556 8635
imp 8596 8636
imp 1487 8637
= 59 309
imp 8639 89
all 8640
imp 8641 89
imp 451 8642
imp 308 8643
all 8644
= 5 7760
imp 8646 89
all 8647
imp 8648 89
imp 8649 89
imp 7759 8650
imp 8651 89
= 309 7231
imp 8653 89
all 8654
imp 8655 89
imp 8656 89
imp 7229 8657
imp 8658 89
= 112 7231
imp 8660 89
all 8661
imp 8662 89
imp 8663 89
imp 7229 8664
imp 8665 89
imp 8659 8666
imp 1069 8667
all 8668
all 8669
imp 8670 89
imp 8652 8671
imp 8672 89
imp 8673 89
all 8674
imp 8675 89
imp 1806 8676
imp 8645 8677
imp 1980 8678
all 8679
= 400 1077
imp 8681 89
all 8682
imp 8683 89
imp 8684 89
imp 1075 8685
imp 8686 89
imp 8687 1091
imp 1069 8688
all 8689
all 8690
imp 8691 89
imp 1065 8692
imp 8693 89
imp 8694 89
all 8695
imp 8696 89
imp 451 8697
imp 1058 8698
imp 499 8699
all 8700
all 8701
spec 1107 5 1770
spec 8702 112 8703
spec 8680 17 8704
spec 8638 1 8705
mp 945 8706 1770
imp 2011 8593
imp 308 8708
spec 8709 1 1770
mp 308 8710 1770
= 128 395
imp 8712 89
all 8713
imp 8714 89
imp 2321 108
imp 2879 8716
spec 124 112 6733
spec 8717 252 8718
mp 562 8719 1770
mp 8715 8720 1770
mp 1806 8711 8721
intro 8722
intro 8723
gen 8724
mp 952 8707 8725
= 2576 127
imp 8727 89
all 8728
imp 8729 89
imp 8039 108
imp 7378 8731
spec 124 395 6733
spec 8732 112 8733
* 420 309
s 8735
= 7 8736
imp 8737 89
all 8738
imp 8739 89
* 1 8736
+ 8741 5
= 400 8742
imp 8743 89
all 8744
imp 8745 89
imp 8746 89
imp 8740 8747
imp 8748 89
imp 8749 2052
= 8 511
imp 8751 89
all 8752
imp 8753 89
imp 1193 8754
all 8755
= 8 1509
imp 8757 89
all 8758
imp 8759 89
imp 7748 8760
all 8761
all 8762
spec 1112 395 1770
spec 8763 252 8764
spec 8756 17 8765
spec 8750 1 8766
mp 7172 8767 1770
mp 2011 8734 8768
mp 8730 8769 1770
mp 562 8726 8770
imp 7261 8625
imp 4959 8772
all 8773
all 8774
imp 8775 89
all 8776
imp 8777 89
spec 8776 1 1770
= 5 252
imp 8780 89
= 330 309
imp 8782 89
all 8783
imp 8784 89
= 395 7886
imp 8786 89
all 8787
imp 8788 89
imp 8789 89
imp 7885 8790
imp 8791 89
= 127 7886
imp 8793 89
all 8794
imp 8795 89
imp 8796 89
imp 7885 8797
imp 8798 89
imp 8792 8799
imp 8785 8800
= 252 7231
imp 8802 89
all 8803
imp 8804 89
imp 8805 89
imp 7229 8806
imp 8807 89
imp 8659 8808
imp 1445 8809
all 8810
spec 8811 5 1770
spec 8801 1 8812
mp 399 8813 1770
* 329 1509
s 8815
= 7 8816
imp 8817 89
all 8818
imp 8819 89
* 1 8816
+ 8821 5
= 2501 8822
imp 8823 89
all 8824
imp 8825 89
imp 8826 89
imp 8820 8827
imp 8828 89
imp 8829 8792
imp 8785 8830
imp 7285 8659
imp 1445 8832
all 8833
spec 8834 5 1770
spec 8831 1 8835
mp 399 8836 1770
mp 7238 8837 1770
mp 8322 8814 8838
intro 8839
= 25 395
imp 8841 89
all 8842
imp 8843 89
spec 7381 252 7382
spec 7388 252 7389
mp 752 8846 1770
mp 8844 8845 8847
mp 8781 8848 1770
mp 399 8840 8849
mp 8209 1770 8850
intro 8851
* 6 400
s 8853
= 169 8854
imp 8855 89
all 8856
imp 8857 89
* 1 8854
+ 8859 17
= 127 8860
imp 8861 89
all 8862
imp 8863 89
imp 8864 89
imp 8858 8865
imp 8866 89
subst 5110 5 252 1770 5112
* 748 511
s 8869
= 7 8870
imp 8871 89
all 8872
imp 8873 89
* 1 8870
+ 8875 5
= 1509 8876
imp 8877 89
all 8878
imp 8879 89
imp 8880 89
imp 8874 8881
imp 8882 89
* 1849 400
s 8884
= 7 8885
imp 8886 89
all 8887
imp 8888 89
* 1 8885
+ 8890 5
= 127 8891
imp 8892 89
all 8893
imp 8894 89
imp 8895 89
imp 8889 8896
imp 8897 89
= 563 8870
imp 8899 89
all 8900
imp 8901 89
+ 8875 127
= 1509 8903
imp 8904 89
all 8905
imp 8906 89
imp 8907 89
imp 8902 8908
imp 8909 89
* 1849 1509
s 8911
= 1557 8912
imp 8913 89
all 8914
imp 8915 89
* 1 8912
+ 8917 252
= 2501 8918
imp 8919 89
all 8920
imp 8921 89
imp 8922 89
imp 8916 8923
imp 8924 89
= 7 8912
imp 8926 89
all 8927
imp 8928 89
+ 8917 5
= 2501 8930
imp 8931 89
all 8932
imp 8933 89
imp 8934 89
imp 8929 8935
imp 8936 89
imp 8937 5751
imp 8925 8938
* 1945 2501
s 8940
= 169 8941
imp 8942 89
all 8943
imp 8944 89
* 1 8941
+ 8946 17
= 2583 8947
imp 8948 89
all 8949
imp 8950 89
imp 8951 89
imp 8945 8952
imp 8953 89
= 7 8941
imp 8955 89
all 8956
imp 8957 89
+ 8946 5
= 2583 8959
imp 8960 89
all 8961
imp 8962 89
imp 8963 89
imp 8958 8964
imp 8965 89
imp 8966 104
imp 8954 8967
all 8968
* 329 2583
s 8970
= 169 8971
imp 8972 89
all 8973
imp 8974 89
* 1 8971
+ 8976 17
= 2665 8977
imp 8978 89
all 8979
imp 8980 89
imp 8981 89
imp 8975 8982
imp 8983 89
= 7 8971
imp 8985 89
all 8986
imp 8987 89
+ 8976 5
= 2665 8989
imp 8990 89
all 8991
imp 8992 89
imp 8993 89
imp 8988 8994
imp 8995 89
imp 8996 104
imp 8984 8997
all 8998
all 8999
= 2752 664
imp 9001 89
all 9002
imp 9003 89
imp 9004 89
imp 662 9005
imp 9006 89
= 2752 676
imp 9008 89
all 9009
imp 9010 89
imp 9011 89
imp 675 9012
imp 9013 89
imp 9014 104
imp 9007 9015
all 9016
all 9017
all 9018
spec 689 511 1770
spec 9019 400 9020
spec 9000 252 9021
spec 8969 112 9022
spec 8939 1 9023
mp 8910 9024 1770
mp 8883 9025 1770
subst 8898 112 1 9026 1770
intro 9027
* 6 1509
s 9029
= 169 9030
imp 9031 89
all 9032
imp 9033 89
* 1 9030
+ 9035 17
= 2501 9036
imp 9037 89
all 9038
imp 9039 89
imp 9040 89
imp 9034 9041
imp 9042 89
= 1 395
refl 252
law 9045
subst 9044 252 5 8868 9046
subst 9043 5 252 9047 1770
mp 8883 9028 9048
subst 8867 252 5 8868 9049
mp 8209 1770 9050
intro 9051
mp 8781 8852 9052
intro 9053
dne 9054
intro 9055
intro 9056
gen 9057
gen 9058
mp 8562 8779 9059
intro 9060
intro 9061
mp 8584 1770 1770
intro 9063
intro 9064
mp 8586 1770 9065
intro 9066
dne 9067
mp 8584 9062 9068
intro 9069
mp 8580 1770 1770
intro 9071
intro 9072
mp 8586 1770 9073
intro 9074
dne 9075
mp 8580 9070 9076
intro 9077
mp 8587 9078 1770
mp 8778 1770 9079
intro 9080
gen 9081
mp 8589 8771 9082
intro 9083
dne 9084
mp 8565 1770 9085
intro 9086
gen 9087
mp 8541 8558 9088
intro 9089
dne 9090
mp 8539 1770 9091
intro 9092
gen 9093
mp 8448 8528 9094
intro 9095
dne 9096
intro 9097
= 25 168
imp 9099 89
all 9100
imp 9101 89
imp 186 108
imp 9102 9103
spec 124 193 6733
spec 9104 17 9105
spec 102 1 1770
mp 102 9106 9107
mp 1000 9108 1770
mp 451 9098 9109
intro 9110
intro 9111
gen 9112
mp 8472 8527 9113
mp 8451 8459 9114
intro 9115
intro 9116
intro 9117
gen 9118
gen 9119
gen 9120
gen 9121
mp 1146 8438 9122
intro 9123
mp 248 1770 1770
intro 9125
intro 9126
mp 250 1770 9127
intro 9128
dne 9129
+ 5 243
= 9131 127
spec 2877 243 1770
* 5 658
+ 17 9134
= 9135 1
= 1 252
refl 127
law 9138
subst 9137 127 244 1770 9139
= 25 42
spec 15 5 1770
spec 9141 243 9142
subst 9136 244 127 9140 9143
mp 9132 9133 9144
intro 9145
mp 2879 1770 9146
intro 9147
gen 9148
mp 247 9130 9149
intro 9150
dne 9151
intro 9152
gen 9153
gen 9154
gen 9155
gen 9156
mp 1113 9124 9157
intro 9158
* 6 252
s 9160
* 9161 1
* 8567 17
s 9163
= 9162 9164
imp 9165 89
all 9166
imp 9167 89
imp 6082 9168
all 9169
imp 9170 89
all 9171
imp 204 949
imp 308 9173
all 9174
* 6 395
s 9176
* 9177 1
* 7159 17
s 9179
= 9178 9180
imp 9181 89
all 9182
imp 9183 89
imp 1000 9184
all 9185
imp 9186 89
all 9187
imp 9188 89
imp 9175 9189
imp 945 9190
spec 1017 17 1770
spec 9191 5 9192
mp 499 9193 1770
mp 1058 9194 1770
= 330 8567
imp 9196 89
all 9197
imp 9198 89
+ 8572 112
= 5 9200
imp 9201 89
all 9202
imp 9203 89
imp 9204 89
imp 9199 9205
imp 9206 89
imp 1161 8209
imp 399 9208
all 9209
all 9210
imp 9211 89
imp 9207 9212
imp 9213 89
imp 9214 89
all 9215
imp 9216 89
* 658 5
s 9218
* 657 252
+ 9220 17
* 9219 9221
+ 252 9222
= 9223 664
imp 9224 89
all 9225
imp 9226 89
imp 9227 89
imp 662 9228
imp 9229 89
* 8598 112
s 9231
* 8597 309
+ 9233 127
* 9232 9234
+ 309 9235
= 9236 1077
imp 9237 89
all 9238
imp 9239 89
imp 9240 89
imp 1075 9241
imp 9242 89
imp 1084 9243
imp 1069 9244
all 9245
all 9246
imp 9247 89
imp 9230 9248
imp 9249 89
s 643
* 237 127
+ 9252 5
* 9251 9253
+ 127 9254
spec 9215 9255 1770
= 25 657
imp 9257 89
all 9258
imp 9259 89
imp 121 7387
spec 175 5 1770
spec 9261 237 9262
= 128 657
imp 9264 89
all 9265
imp 9266 89
= 113 252
imp 9268 89
all 9269
imp 9270 89
imp 2321 121
imp 9271 9272
spec 3087 112 3088
spec 9273 237 9274
mp 2037 9275 1770
+ 7043 1
= 9277 657
imp 9278 89
all 9279
imp 9280 89
= 128 7043
imp 9282 89
all 9283
imp 9284 89
* 51 252
= 1501 9286
imp 9287 89
all 9288
imp 9289 89
+ 9286 1
= 9291 5
imp 9292 89
all 9293
imp 9294 89
imp 9295 2321
imp 9290 9296
imp 108 2139
imp 2366 9298
all 9299
spec 125 112 1770
spec 9300 7020 9301
spec 9297 237 9302
= 112 7020
imp 5751 2321
spec 110 112 1770
spec 9305 7020 9306
= 1 7043
spec 56 112 1770
refl 7020
law 9310
subst 9308 7020 112 9309 9311
mp 9304 9307 9312
mp 9285 9303 9313
= 128 127
imp 9315 89
all 9316
imp 9317 89
= 304 420
imp 9319 89
all 9320
imp 9321 89
= 9291 421
imp 9323 89
all 9324
imp 9325 89
imp 2321 9326
imp 9322 9327
= 304 531
imp 9329 89
all 9330
imp 9331 89
+ 7058 1
= 9333 532
imp 9334 89
all 9335
imp 9336 89
imp 108 9337
imp 9332 9338
all 9339
= 9333 148
imp 9341 89
all 9342
imp 9343 89
imp 108 9344
imp 499 9345
all 9346
all 9347
spec 157 51 1770
spec 9348 168 9349
spec 9340 112 9350
spec 9328 112 9351
spec 483 17 1770
mp 6328 9352 9353
spec 92 112 1770
mp 9318 9354 9355
mp 9281 9314 9356
mp 9267 9276 9357
mp 9260 9263 9358
mp 662 1770 9359
* 1 9253
+ 9361 127
* 9362 238
+ 9363 5
= 9255 9364
spec 9225 9362 1770
s 1032
* 9367 9221
+ 252 9368
* 1 9221
+ 9370 252
* 9371 658
+ 9372 17
= 9369 9373
* 8567 1
s 9375
* 8566 395
+ 9377 5
* 9376 9378
+ 395 9379
* 1 9378
+ 9381 395
* 9382 8567
+ 9383 5
= 9380 9384
all 9385
* 8598 1
s 9387
* 8597 17
+ 9389 5
* 9388 9390
+ 17 9391
* 1 9390
+ 9393 17
* 9394 8598
+ 9395 5
= 9392 9396
all 9397
all 9398
spec 1030 237 1770
spec 9399 127 9400
spec 9386 5 9401
spec 9374 1 9402
mp 9365 9366 9403
intro 9404
mp 9227 9360 9405
intro 9406
mp 9230 1770 9407
* 1071 1
= 9409 9235
imp 9410 89
all 9411
imp 9412 89
* 7723 1
= 9414 5
imp 9415 89
all 9416
imp 9417 89
+ 400 5
= 9419 7760
imp 9420 89
all 9421
imp 9422 89
imp 9423 89
imp 7759 9424
imp 9425 89
imp 9418 9426
imp 7767 9427
+ 9377 112
* 9164 9429
= 169 7769
imp 9431 89
all 9432
imp 9433 89
+ 7774 17
= 511 9435
imp 9436 89
all 9437
imp 9438 89
imp 9439 89
imp 9434 9440
imp 9441 89
* 7769 1
= 9443 5
imp 9444 89
all 9445
imp 9446 89
+ 511 5
= 9448 9435
imp 9449 89
all 9450
imp 9451 89
imp 9452 89
imp 9434 9453
imp 9454 89
imp 9447 9455
imp 9442 9456
all 9457
= 169 8330
imp 9459 89
all 9460
imp 9461 89
+ 8335 17
= 1509 9463
imp 9464 89
all 9465
imp 9466 89
imp 9467 89
imp 9462 9468
imp 9469 89
* 8330 1
= 9471 5
imp 9472 89
all 9473
imp 9474 89
+ 1509 5
= 9476 9463
imp 9477 89
all 9478
imp 9479 89
imp 9480 89
imp 9462 9481
imp 9482 89
imp 9475 9483
imp 9470 9484
all 9485
all 9486
= 2501 664
imp 9488 89
all 9489
imp 9490 89
imp 9491 89
imp 662 9492
imp 9493 89
+ 2501 5
= 9495 664
imp 9496 89
all 9497
imp 9498 89
imp 9499 89
imp 662 9500
imp 9501 89
imp 1036 9502
imp 9494 9503
all 9504
all 9505
all 9506
spec 1050 395 1770
spec 9507 252 9508
spec 9487 5 9509
spec 9458 1 9510
spec 9428 9430 9511
mp 1084 9512 1770
= 9409 9232
imp 9514 89
all 9515
imp 9516 89
* 748 309
s 9518
* 9519 127
s 9520
= 9414 9521
imp 9522 89
all 9523
imp 9524 89
* 9521 5
= 9414 9526
imp 9527 89
all 9528
imp 9529 89
imp 9525 9530
= 9443 17
imp 9532 89
all 9533
imp 9534 89
= 9443 69
imp 9536 89
all 9537
imp 9538 89
imp 9535 9539
all 9540
spec 893 9161 1770
spec 9541 9164 9542
spec 9531 9429 9543
* 6 309
s 9545
* 9546 1
= 9547 9521
imp 9548 89
all 9549
imp 9550 89
imp 2910 9551
spec 9552 5 1770
mp 1069 9553 1770
mp 9517 9544 9554
mp 9413 9513 9555
intro 9556
intro 9557
gen 9558
gen 9559
mp 9247 9408 9560
intro 9561
mp 9250 9256 9562
intro 9563
mp 9217 1770 9564
intro 9565
gen 9566
mp 9172 9195 9567
intro 9568
dne 9569
intro 9570
intro 9571
intro 9572
gen 9573
gen 9574
gen 9575
gen 9576
mp 1108 9159 9577
intro 9578
mp 662 1770 1770
intro 9580
intro 9581
mp 670 1770 9582
intro 9583
dne 9584
mp 662 1770 9585
mp 668 1770 1770
intro 9587
intro 9588
mp 670 1770 9589
intro 9590
dne 9591
+ 395 17
= 9593 9200
imp 9594 89
all 9595
imp 9596 89
= 9375 17
imp 9598 89
all 9599
+ 309 112
+ 8603 127
= 9601 9602
imp 9603 89
all 9604
imp 9605 89
* 8 8567
+ 9607 112
= 9593 9608
spec 9604 8 1770
* 18 8598
+ 9611 127
= 5223 9612
* 5 8567
+ 9614 112
= 1 309
refl 395
law 9617
subst 9616 395 9615 1770 9618
* 17 8598
+ 9620 127
+ 9621 1
= 9622 9612
* 8598 5
= 1 9624
refl 9375
law 9626
subst 9625 9375 17 1770 9627
subst 2299 17 9375 9628 2316
+ 9621 9624
= 9630 1
* 127 252
* 1 9632
* 5 9632
+ 253 112
+ 9634 9635
+ 5 9636
+ 3873 9637
+ 9633 9638
+ 1 9639
= 1 9612
= 9612 1
+ 9634 253
+ 5 9643
+ 3873 9644
+ 9633 9645
+ 1 9646
+ 9647 112
* 252 395
* 5 9649
* 17 9649
+ 9651 5752
+ 17 9652
+ 691 9653
+ 9650 9654
+ 5 9655
+ 9656 127
= 9657 1
+ 9646 112
+ 1 9659
+ 9655 127
+ 5 9661
= 9662 8
= 9661 1
+ 9645 112
+ 9633 9665
+ 9654 127
+ 9650 9667
+ 9650 1
= 9668 9669
= 9667 1
+ 9644 112
+ 3873 9672
+ 9653 127
+ 691 9674
= 9675 3849
= 9674 1
+ 9643 112
+ 5 9678
+ 9652 127
+ 17 9680
= 9681 25
+ 9652 1
+ 5752 1
+ 9651 9684
= 9683 9685
* 395 309
* 112 9687
+ 9688 5
+ 9689 1
+ 9688 8
= 9690 9691
all 9692
spec 23 9634 1770
spec 9693 253 9694
spec 9686 112 9695
refl 9679
law 9697
subst 9682 9678 9636 9696 9698
+ 9653 1
+ 17 9683
= 9700 9701
+ 112 8
= 159 9703
all 9704
spec 23 5 1770
spec 9705 9643 9706
spec 9702 112 9707
subst 9677 9679 9637 9699 9708
refl 9673
law 9710
subst 9676 9672 9637 9709 9711
+ 9654 1
+ 691 9700
= 9713 9714
+ 3854 5
+ 9716 1
+ 3854 8
= 9717 9718
all 9719
spec 23 3873 1770
spec 9720 9644 9721
spec 9715 112 9722
subst 9671 9673 9638 9712 9723
refl 9666
law 9725
subst 9670 9665 9638 9724 9726
+ 9655 1
+ 9650 9713
= 9728 9729
* 17 9687
+ 9731 5
+ 9732 1
+ 9731 8
= 9733 9734
all 9735
spec 23 9633 1770
spec 9736 9645 9737
spec 9730 112 9738
subst 9664 9666 9639 9727 9739
refl 9660
law 9741
subst 9663 9659 9639 9740 9742
+ 9656 1
+ 5 9728
= 9744 9745
spec 23 1 1770
spec 22 9646 9747
spec 9746 112 9748
subst 9658 9660 9640 9743 9749
+ 1 127
= 9612 9751
= 9611 1
+ 9632 252
+ 51 9754
* 13 9755
+ 5 17
+ 9649 395
+ 51 9758
* 9757 9759
= 9760 1
+ 9633 3873
+ 1 9762
+ 9763 9644
+ 9650 691
+ 5 9765
+ 9766 9653
= 9767 1
+ 9762 9644
+ 1 9769
+ 9765 9653
+ 5 9771
= 9772 8
+ 9765 1
+ 9650 3849
= 9774 9775
spec 9736 3873 9737
spec 9776 9644 9777
refl 9770
law 9779
subst 9773 9769 9646 9778 9780
+ 9766 1
+ 5 9774
= 9782 9783
spec 22 9762 9747
spec 9784 9644 9785
subst 9768 9770 9647 9781 9786
* 1 9755
* 5 9755
+ 9788 9789
* 5 9759
* 17 9759
+ 9791 9792
= 9793 1
+ 9763 9789
+ 9766 9792
= 9796 9782
= 9792 1
* 5 51
* 5 9754
+ 9799 9800
* 17 51
* 17 9758
+ 9802 9803
= 9804 1
+ 5 9800
+ 17 9803
= 9807 25
+ 9649 1
* 17 9809
+ 9651 70
= 9810 9811
* 112 8
+ 148 882
= 9813 9814
all 9815
spec 74 5 1770
spec 9816 9632 9817
spec 9812 252 9818
refl 9806
law 9820
subst 9808 9800 9643 9819 9821
+ 1 9803
= 9804 9823
refl 9801
law 9825
subst 9824 9799 5 4905 9826
subst 9805 9806 9644 9822 9827
* 17 304
+ 9802 70
= 9829 9830
spec 9816 51 9817
spec 9831 9754 9832
subst 9798 9801 9644 9828 9833
refl 9795
law 9835
subst 9797 9789 9644 9834 9836
+ 1 9792
= 9793 9838
= 9791 1
* 1 9754
+ 52 9841
* 5 9758
+ 9799 9843
= 9844 1
+ 1 9841
+ 5 9843
= 9847 8
* 5 9809
+ 9650 59
= 9849 9850
spec 74 1 1770
spec 73 9632 9852
spec 9851 252 9853
refl 9846
law 9855
subst 9848 9841 9762 9854 9856
+ 1 9843
= 9844 9858
spec 53 1 1770
refl 9842
law 9861
subst 9859 52 1 9860 9862
subst 9845 9846 9763 9857 9863
* 5 304
+ 9799 59
= 9865 9866
spec 73 51 9852
spec 9867 9754 9868
subst 9840 9842 9763 9864 9869
refl 9790
law 9871
subst 9839 9788 9763 9870 9872
subst 9794 9795 9764 9837 9873
* 9757 1
+ 59 70
= 9875 9876
spec 80 1 1770
spec 79 5 9878
spec 9877 9755 9879
subst 9761 9790 9764 9874 9880
subst 9761 9764 9647 9787 9881
* 13 8567
* 9757 8598
= 9884 9875
= 8598 1
+ 9754 51
+ 9758 51
= 9888 1
+ 51 252
+ 9632 9890
+ 9649 304
+ 51 9809
= 9892 9893
+ 9687 8
+ 9687 1
+ 5 9896
= 9895 9897
all 9898
spec 34 9632 1770
spec 9899 51 9900
spec 9894 252 9901
+ 9632 5266
+ 395 51
+ 9649 9904
= 9905 9809
+ 1 395
= 1933 9907
spec 15 252 1770
spec 9908 51 9909
refl 9903
law 9911
subst 9906 5266 9890 9910 9912
+ 9758 1
+ 9649 1933
= 9914 9915
+ 9687 5
+ 9917 1
= 9918 9895
all 9919
spec 23 9632 1770
spec 9920 252 9921
spec 9916 51 9922
subst 9889 9903 9891 9913 9923
subst 9889 9891 9755 9902 9924
s 9754
= 1 9888
+ 9754 0
s 9928
+ 9758 0
s 9930
= 9931 193
add0 9754
law 9933
refl 9929
law 9935
subst 9932 9928 9754 9934 9936
addS 9754 0
law 9938
subst 9889 9929 9926 9937 9939
refl 9887
law 9941
subst 9927 9887 9926 9940 9942
= 8598 193
= 8597 1
* 5252 252
* 9890 395
= 9947 1
+ 252 9632
spec 9908 9632 9909
+ 9286 9632
* 51 395
+ 9952 9649
+ 1 9649
= 9953 9954
spec 56 252 1770
refl 9951
law 9957
subst 9955 9286 252 9956 9958
* 9890 1
+ 55 4324
= 9960 9961
+ 51 5
* 9963 1
+ 55 59
= 9964 9965
all 9966
spec 80 51 1770
spec 9967 127 9968
spec 9962 252 9969
subst 9948 9951 9949 9959 9970
subst 9948 9949 9754 9950 9971
= 8597 4991
= 531 1
= 1 5266
= 5266 1
+ 127 0
s 9977
= 4830 193
add0 127
law 9980
refl 9978
law 9982
subst 9979 9977 127 9981 9983
addS 127 0
law 9985
subst 9976 9978 420 9984 9986
refl 5264
law 9988
subst 9975 5264 420 9987 9989
subst 9974 5264 5252 5269 9990
refl 8566
law 9992
subst 9973 420 5252 9991 9993
subst 9945 9946 9754 9972 9994
refl 8567
law 9996
subst 9944 8566 9754 9995 9997
subst 9886 9926 9887 9943 9998
subst 9886 9887 9755 9925 9999
refl 9883
law 10001
subst 9885 8567 9755 10000 10002
= 9611 8603
spec 9141 1 9142
refl 9607
law 10006
subst 10004 8 13 10005 10007
subst 9753 9883 9756 10003 10008
subst 9753 9756 9647 9882 10009
refl 9608
law 10011
subst 9752 9607 9647 10010 10012
subst 9642 9648 9640 9750 10013
subst 9641 9608 9640 10014 10012
+ 9637 9763
+ 5752 127
+ 9651 10017
+ 17 10018
+ 10019 9766
= 10020 1
+ 3873 9636
+ 9633 10022
+ 1 10023
+ 5 10024
+ 691 10018
+ 9650 10026
+ 5 10027
+ 17 10028
= 10029 1
+ 5 10023
+ 1 10031
+ 17 10027
+ 5 10033
= 10034 8
= 10033 1
+ 5 10022
+ 9633 10037
+ 17 10026
+ 9650 10039
= 10040 9669
+ 17 3849
+ 691 25
= 10042 10043
+ 5 113
= 9703 10045
all 10046
spec 34 5 1770
spec 10047 3873 10048
spec 10044 9636 10049
refl 10038
law 10051
subst 10041 10037 9638 10050 10052
+ 17 9669
+ 9650 25
= 10054 10055
spec 10047 9633 10048
spec 10056 10022 10057
subst 10036 10038 9639 10053 10058
refl 10032
law 10060
subst 10035 10031 9639 10059 10061
spec 10047 1 10048
spec 32 10023 10063
subst 10030 10032 9640 10062 10064
+ 9636 9763
+ 5 10066
+ 10018 9766
+ 17 10068
= 10069 25
= 10068 1
+ 3873 9635
+ 9633 10072
+ 1 10073
+ 9634 10074
+ 691 10017
+ 9650 10076
+ 5 10077
+ 9651 10078
= 10079 1
+ 9634 10073
+ 1 10081
+ 9651 10077
+ 5 10083
= 10084 8
= 10083 1
+ 9634 10072
+ 9633 10087
+ 9651 10076
+ 9650 10089
= 10090 9669
+ 9651 3849
+ 9651 1
+ 691 10093
= 10092 10094
+ 9688 1
+ 5 10096
= 9691 10097
all 10098
spec 34 9634 1770
spec 10099 3873 10100
spec 10095 9635 10101
refl 10088
law 10103
subst 10091 10087 10022 10102 10104
+ 9651 9669
+ 9650 10093
= 10106 10107
spec 10099 9633 10100
spec 10108 10072 10109
subst 10086 10088 10023 10105 10110
refl 10082
law 10112
subst 10085 10081 10023 10111 10113
+ 9651 8
+ 5 10093
= 10115 10116
spec 10099 1 10100
spec 10117 10073 10118
subst 10080 10082 10024 10114 10119
+ 9635 9763
+ 9634 10121
+ 10017 9766
+ 9651 10123
= 10124 10093
= 10123 1
+ 3873 112
+ 9633 10127
+ 1 10128
+ 253 10129
+ 691 127
+ 9650 10131
+ 5 10132
+ 5752 10133
= 10134 1
+ 253 10128
+ 1 10136
+ 5752 10132
+ 5 10138
= 10139 8
= 10138 1
+ 253 10127
+ 9633 10142
+ 5752 10131
+ 9650 10144
= 10145 9669
+ 5752 3849
+ 691 9684
= 10147 10148
+ 5901 8
+ 5901 1
+ 5 10151
= 10150 10152
all 10153
spec 34 253 1770
spec 10154 3873 10155
spec 10149 112 10156
refl 10143
law 10158
subst 10146 10142 10072 10157 10159
+ 5752 9669
+ 9650 9684
= 10161 10162
spec 10154 9633 10155
spec 10163 10127 10164
subst 10141 10143 10073 10160 10165
refl 10137
law 10167
subst 10140 10136 10073 10166 10168
+ 5752 8
+ 5 9684
= 10170 10171
spec 10154 1 10155
spec 10172 10128 10173
subst 10135 10137 10074 10169 10174
+ 112 9763
+ 253 10176
+ 127 9766
+ 5752 10178
= 10179 9684
= 10178 1
+ 112 9762
+ 1 10182
+ 127 9765
+ 5 10184
= 10185 8
= 10184 1
+ 112 3873
+ 9633 10188
+ 127 691
+ 9650 10190
= 10191 9669
= 128 9751
spec 15 112 1770
spec 10193 3873 10194
refl 10189
law 10196
subst 10192 10188 10127 10195 10197
+ 127 9669
+ 9650 128
= 10199 10200
+ 252 8
+ 5 1501
= 10202 10203
all 10204
spec 34 112 1770
spec 10205 9633 10206
spec 10201 3873 10207
subst 10187 10189 10128 10198 10208
refl 10183
law 10210
subst 10186 10182 10128 10209 10211
spec 10205 1 10206
spec 5259 9762 10213
subst 10181 10183 10129 10212 10214
refl 10177
law 10216
subst 10180 10176 10129 10215 10217
+ 10017 1
+ 5752 128
= 10219 10220
+ 5901 5
+ 10222 1
= 10223 10150
all 10224
spec 23 253 1770
spec 10225 112 10226
spec 10221 9763 10227
subst 10126 10177 10130 10218 10228
subst 10126 10130 10074 10175 10229
refl 10122
law 10231
subst 10125 10121 10074 10230 10232
+ 10018 1
+ 9651 10219
= 10234 10235
spec 9693 9635 9694
spec 10236 9763 10237
subst 10071 10122 10075 10233 10238
subst 10071 10075 10024 10120 10239
refl 10067
law 10241
subst 10070 10066 10024 10240 10242
+ 10019 1
+ 17 10234
= 10244 10245
spec 9705 9636 9706
spec 10246 9763 10247
subst 10021 10067 10025 10243 10248
subst 10021 10025 9640 10065 10249
+ 9637 9375
+ 10019 9624
= 10252 10244
= 9624 1
* 9755 1
* 9759 5
= 10256 1
* 9754 1
+ 55 10258
* 9758 5
+ 218 10260
= 10261 1
+ 1 10258
+ 5 10260
= 10264 8
= 10260 1
* 9632 1
+ 10267 4324
* 9649 5
* 395 5
+ 10269 10270
= 10271 1
+ 9633 4324
+ 9650 10270
= 10274 9669
* 395 1
= 10276 4991
spec 66 252 1770
spec 10277 1 10278
refl 10273
law 10280
subst 10275 4324 3873 10279 10281
+ 1 10270
= 10271 10283
= 10269 1
* 127 3873
* 252 691
= 10287 1
* 5128 252
* 253 1
* 5 4324
= 10290 10291
spec 85 127 5124
spec 10292 252 10293
* 4319 252
* 5139 395
= 10296 4991
= 4324 3873
spec 66 127 1770
spec 10298 1 10299
refl 10295
law 10301
subst 10297 4319 5128 10300 10302
= 1 10296
* 10270 1
* 395 59
= 10305 10306
all 10307
spec 86 127 1770
spec 10308 1 10309
spec 5142 252 10310
subst 10304 10295 10286 10311 10302
subst 10288 10295 10289 10303 10312
subst 10288 10289 9633 10294 10313
* 127 4324
* 252 10270
= 10316 4324
refl 10315
law 10318
subst 10317 4324 3873 10279 10319
* 9649 1
* 252 10276
= 10321 10322
spec 10308 252 10309
spec 10323 1 10324
subst 10285 10315 10286 10320 10325
subst 10285 10286 9633 10314 10326
refl 10268
law 10328
subst 10284 10267 9633 10327 10329
subst 10272 10273 9762 10282 10330
* 9758 1
+ 10321 10276
= 10332 10333
* 9917 1
* 9687 1
+ 10336 59
= 10335 10337
all 10338
spec 80 9632 1770
spec 10339 252 10340
spec 10334 1 10341
subst 10266 10268 9762 10331 10342
refl 10263
law 10344
subst 10265 10258 9762 10343 10345
+ 1 10260
= 10261 10347
spec 56 1 1770
refl 10259
law 10350
subst 10348 55 1 10349 10351
subst 10262 10263 9763 10346 10352
* 9759 1
+ 55 10332
= 10354 10355
spec 9967 9754 9968
spec 10356 1 10357
subst 10257 10259 9763 10353 10358
= 9624 64
subst 10360 8567 9755 10000 9627
subst 10254 10255 9763 10359 10361
refl 10251
law 10363
subst 10253 9375 9763 10362 10364
+ 1 9624
= 9630 10366
= 9621 1
= 9621 9751
= 9620 1
= 9620 70
refl 9614
law 10372
subst 10371 8567 9755 10000 10373
subst 10370 9789 9644 9834 10374
refl 9615
law 10376
subst 10369 9614 9644 10375 10377
subst 10368 9672 9637 9709 10378
+ 9615 9375
refl 10380
law 10381
subst 10367 9615 9637 10379 10382
subst 9631 10251 10016 10365 10383
subst 9631 10016 9640 10250 10384
subst 9631 9640 9608 10015 10385
subst 9623 9375 17 9629 10386
subst 9613 9615 395 9619 10387
mp 9609 9610 10388
intro 10389
mp 9606 1770 10390
intro 10391
gen 10392
mp 9600 1770 10393
intro 10394
dne 10395
mp 9597 1770 10396
intro 10397
gen 10398
mp 667 9592 10399
intro 10400
dne 10401
mp 1041 9586 10402
intro 10403
intro 10404
intro 10405
gen 10406
gen 10407
gen 10408
gen 10409
gen 10410
mp 1051 9579 10411
intro 10412
+ 4826 17
* 422 10414
+ 112 10415
= 10416 1
* 1 355
* 17 112
* 1 10419
* 112 112
* 17 10421
* 1 10422
+ 17 10419
+ 5 10424
+ 10423 10425
+ 10420 10426
+ 10418 10427
+ 64 10428
* 5 10414
+ 10430 112
* 10431 420
+ 10432 17
= 1 10433
= 10433 1
+ 10423 10424
+ 10420 10436
+ 10418 10437
+ 64 10438
+ 10439 5
* 5 6893
* 112 127
* 5 10442
* 127 127
* 112 10444
* 5 10445
+ 112 10442
+ 10446 10447
+ 10443 10448
+ 10441 10449
+ 1307 10450
+ 10451 17
= 10452 1
+ 10438 5
+ 64 10454
+ 10450 17
+ 1307 10456
+ 1307 1
= 10457 10458
= 10456 1
+ 10437 5
+ 10418 10461
+ 10449 17
+ 10441 10463
+ 10441 1
= 10464 10465
= 10463 1
+ 10436 5
+ 10420 10468
+ 10448 17
+ 10443 10470
+ 10443 1
= 10471 10472
= 10470 1
+ 10424 5
+ 10423 10475
+ 10447 17
+ 10446 10477
+ 10446 1
= 10478 10479
= 10477 1
+ 5 10419
+ 17 10482
+ 112 25
+ 17 113
= 10484 10485
spec 5260 5 5261
spec 10486 10419 10487
+ 10419 5
+ 17 10489
+ 10442 17
+ 112 10491
= 10492 113
+ 10442 1
+ 1 10442
= 10494 10495
spec 15 10419 1770
spec 10496 5 10497
refl 10490
law 10499
subst 10493 10489 10482 10498 10500
+ 10447 1
+ 112 10494
= 10502 10503
spec 5279 10419 5280
spec 10504 5 10505
subst 10481 10490 10483 10501 10506
subst 10481 10483 10425 10488 10507
refl 10476
law 10509
subst 10480 10475 10425 10508 10510
+ 10448 1
+ 10446 10502
= 10512 10513
* 252 252
* 127 10515
* 17 10516
+ 10517 5
+ 10518 1
+ 10517 8
= 10519 10520
all 10521
spec 23 10423 1770
spec 10522 10424 10523
spec 10514 5 10524
subst 10474 10476 10426 10511 10525
refl 10469
law 10527
subst 10473 10468 10426 10526 10528
+ 10449 1
+ 10443 10512
= 10530 10531
* 17 9632
+ 10533 5
+ 10534 1
+ 10533 8
= 10535 10536
all 10537
spec 23 10420 1770
spec 10538 10436 10539
spec 10532 5 10540
subst 10467 10469 10427 10529 10541
refl 10462
law 10543
subst 10466 10461 10427 10542 10544
+ 10450 1
+ 10441 10530
= 10546 10547
* 17 1219
+ 10549 5
+ 10550 1
+ 10549 8
= 10551 10552
all 10553
spec 23 10418 1770
spec 10554 10437 10555
spec 10548 5 10556
subst 10460 10462 10428 10545 10557
refl 10455
law 10559
subst 10459 10454 10428 10558 10560
+ 10451 1
+ 1307 10546
= 10562 10563
+ 10489 1
+ 10419 8
= 10565 10566
all 10567
spec 23 64 1770
spec 10568 10438 10569
spec 10564 5 10570
subst 10453 10455 10429 10561 10571
= 10433 42
= 10432 1
+ 10420 17
+ 64 10575
* 10576 5196
+ 10443 112
+ 1307 10578
* 10579 5252
= 10580 1
+ 64 10418
+ 10582 10437
+ 1307 10441
+ 10584 1
+ 1307 10465
= 10585 10586
spec 10568 10418 10569
spec 10587 10437 10588
* 64 5196
* 10575 5196
+ 10590 10591
* 1307 5252
* 10578 5252
+ 10593 10594
= 10595 1
+ 10582 10591
+ 10584 10594
= 10598 10585
= 10594 1
+ 10420 10423
+ 10601 10424
+ 10443 10446
+ 10603 1
+ 10443 10479
= 10604 10605
spec 10538 10423 10539
spec 10606 10424 10607
* 10420 5196
* 17 5196
+ 10609 10610
* 10443 5252
* 112 5252
+ 10612 10613
= 10614 1
+ 10601 10610
+ 10603 10613
= 10617 10604
= 10613 1
+ 9802 10419
* 112 51
+ 10621 10442
= 10622 10495
spec 53 17 1770
refl 10620
law 10625
subst 10623 9802 17 10624 10626
* 112 304
+ 10621 882
= 10628 10629
* 127 8
+ 4394 4319
= 10631 10632
all 10633
spec 74 17 1770
spec 10634 51 10635
spec 10630 112 10636
subst 10619 10620 10424 10627 10637
refl 10616
law 10639
subst 10618 10610 10424 10638 10640
+ 1 10613
= 10614 10642
= 10612 1
* 10420 51
* 10420 112
+ 10645 10646
* 10443 51
* 10443 127
+ 10648 10649
= 10650 1
+ 10420 10646
+ 10443 10649
= 10653 10472
= 10649 1
* 10419 112
* 1 10656
* 10442 127
* 5 10658
= 10659 59
* 10442 1
* 112 4319
= 10661 10662
all 5138
spec 86 17 1770
spec 10664 112 10665
spec 10663 112 10666
refl 10657
law 10668
subst 10660 10656 10422 10667 10669
* 10443 1
* 5 10661
= 10671 10672
spec 85 10419 5124
spec 10673 112 10674
subst 10655 10657 10423 10670 10675
refl 10652
law 10677
subst 10654 10646 10423 10676 10678
+ 1 10649
= 10650 10680
spec 53 10420 1770
refl 10647
law 10683
subst 10681 10645 10420 10682 10684
subst 10651 10652 10601 10679 10685
* 10443 304
+ 10648 10671
= 10687 10688
* 10533 8
* 10533 5
* 10533 1
+ 10691 10692
= 10690 10693
all 10694
spec 74 10420 1770
spec 10695 51 10696
spec 10689 112 10697
subst 10644 10647 10601 10686 10698
refl 10611
law 10700
subst 10643 10609 10601 10699 10701
subst 10615 10616 10602 10641 10702
* 10578 1
+ 10671 882
= 10704 10705
* 10534 1
+ 10692 59
= 10707 10708
all 10709
spec 80 10420 1770
spec 10710 17 10711
spec 10706 5196 10712
subst 10600 10611 10602 10703 10713
subst 10600 10602 10437 10608 10714
refl 10597
law 10716
subst 10599 10591 10437 10715 10717
+ 1 10594
= 10595 10719
= 10593 1
* 64 51
* 64 112
+ 10722 10723
* 1307 51
* 1307 127
+ 10725 10726
= 10727 1
+ 64 10723
+ 1307 10726
= 10730 10458
* 1307 1
* 5 70
= 10732 10733
spec 85 5 5124
spec 10734 112 10735
refl 10729
law 10737
subst 10731 10723 10418 10736 10738
+ 1 10726
= 10727 10740
spec 53 64 1770
refl 10724
law 10743
subst 10741 10722 64 10742 10744
subst 10728 10729 10582 10739 10745
* 1307 304
+ 10725 10732
= 10747 10748
* 10419 8
* 10419 5
* 10419 1
+ 10751 10752
= 10750 10753
all 10754
spec 74 64 1770
spec 10755 51 10756
spec 10749 112 10757
subst 10721 10724 10582 10746 10758
refl 10592
law 10760
subst 10720 10590 10582 10759 10761
subst 10596 10597 10583 10718 10762
* 10579 1
+ 10732 10704
= 10764 10765
* 10489 1
+ 10752 59
= 10767 10768
all 10769
spec 80 64 1770
spec 10770 10575 10771
spec 10766 5196 10772
subst 10581 10592 10583 10763 10773
subst 10581 10583 10439 10589 10774
* 10576 329
* 10579 420
= 10777 10764
= 420 1
spec 10193 51 10194
= 1 5264
= 5264 1
= 9978 193
add0 112
law 10784
refl 5231
law 10786
subst 10783 4938 112 10785 10787
addS 112 0
law 10789
subst 10782 5231 329 10788 10790
refl 5227
law 10792
subst 10781 5227 329 10791 10793
subst 10779 5227 5196 10780 10794
refl 10776
law 10796
subst 10778 329 5196 10795 10797
* 1 420
= 10432 10799
= 10431 1
+ 64 10420
+ 10802 17
+ 1307 10443
+ 10804 1
+ 1307 10472
= 10805 10806
spec 10568 10420 10569
spec 10807 17 10808
= 10431 5223
= 10430 1
* 1 10482
* 5 25
+ 1307 59
= 10813 10814
spec 73 5 9852
spec 10815 10419 10816
= 10430 59
= 10414 1
= 10414 42
spec 5129 17 5130
refl 1020
law 10822
subst 10820 934 10419 10821 10823
subst 10819 10489 10482 10498 10824
refl 1023
law 10826
subst 10818 1020 10482 10825 10827
subst 10811 10812 10802 10817 10828
refl 1024
law 10830
subst 10810 1023 10802 10829 10831
subst 10801 10803 10576 10809 10832
refl 1025
law 10834
subst 10800 1024 10576 10833 10835
subst 10574 10776 10577 10798 10836
subst 10574 10577 10439 10775 10837
refl 1026
law 10839
subst 10573 1025 10439 10838 10840
subst 10435 10440 10429 10572 10841
subst 10434 1026 10429 10842 10840
+ 10423 10482
+ 10420 10844
+ 10418 10845
+ 64 10846
+ 17 10847
+ 17 10442
+ 10446 10849
+ 10443 10850
+ 10441 10851
+ 1307 10852
+ 112 10853
= 10854 1
+ 17 10846
+ 64 10856
+ 112 10852
+ 1307 10858
= 10859 10458
= 10858 1
+ 17 10845
+ 10418 10862
+ 112 10851
+ 10441 10864
= 10865 10465
= 10864 1
+ 17 10844
+ 10420 10868
+ 112 10850
+ 10443 10870
= 10871 10472
= 10870 1
+ 10423 10483
+ 112 10849
+ 10446 10875
= 10876 10479
refl 10874
law 10878
subst 10877 10483 10425 10488 10879
+ 112 10479
+ 10446 113
= 10881 10882
spec 5260 10423 5261
spec 10883 10482 10884
subst 10873 10874 10426 10880 10885
refl 10869
law 10887
subst 10872 10868 10426 10886 10888
+ 112 10472
+ 10443 113
= 10890 10891
spec 5260 10420 5261
spec 10892 10844 10893
subst 10867 10869 10427 10889 10894
refl 10863
law 10896
subst 10866 10862 10427 10895 10897
+ 112 10465
+ 10441 113
= 10899 10900
spec 5260 10418 5261
spec 10901 10845 10902
subst 10861 10863 10428 10898 10903
refl 10857
law 10905
subst 10860 10856 10428 10904 10906
+ 112 10458
+ 1307 113
= 10908 10909
spec 5260 64 5261
spec 10910 10846 10911
subst 10855 10857 10429 10907 10912
= 10416 113
= 10415 1
+ 1 798
+ 51 10916
* 10917 10482
+ 5 452
+ 51 10919
* 10920 10849
= 10921 1
+ 10418 10601
+ 64 10923
+ 10482 10924
+ 10441 10603
+ 1307 10926
+ 10849 10927
= 10928 1
+ 10423 10419
+ 10420 10930
+ 10418 10931
+ 64 10932
+ 5 10933
+ 10446 10442
+ 10443 10935
+ 10441 10936
+ 1307 10937
+ 17 10938
= 10939 1
+ 5 10932
+ 64 10941
+ 17 10937
+ 1307 10943
= 10944 10458
= 10943 1
+ 5 10931
+ 10418 10947
+ 17 10936
+ 10441 10949
= 10950 10465
= 10949 1
+ 5 10930
+ 10420 10953
+ 17 10935
+ 10443 10955
= 10956 10472
+ 17 10479
+ 10446 25
= 10958 10959
spec 10047 10423 10048
spec 10960 10419 10961
refl 10954
law 10963
subst 10957 10953 10844 10962 10964
+ 17 10472
+ 10443 25
= 10966 10967
spec 10047 10420 10048
spec 10968 10930 10969
subst 10952 10954 10845 10965 10970
refl 10948
law 10972
subst 10951 10947 10845 10971 10973
+ 17 10465
+ 10441 25
= 10975 10976
spec 10047 10418 10048
spec 10977 10931 10978
subst 10946 10948 10846 10974 10979
refl 10942
law 10981
subst 10945 10941 10846 10980 10982
+ 17 10458
+ 1307 25
= 10984 10985
spec 10047 64 10048
spec 10986 10932 10987
subst 10940 10942 10847 10983 10988
+ 10419 10924
+ 5 10990
+ 10442 10927
+ 17 10992
= 10993 25
= 10992 1
+ 10419 10923
+ 64 10996
+ 10442 10926
+ 1307 10998
= 10999 10458
= 10998 1
+ 10419 10601
+ 10418 11002
+ 10442 10603
+ 10441 11004
= 11005 10465
= 11004 1
+ 10419 10423
+ 10420 11008
+ 10442 10446
+ 10443 11010
= 11011 10472
spec 10496 10423 10497
refl 11009
law 11014
subst 11012 11008 10930 11013 11015
+ 10442 10472
+ 10443 10494
= 11017 11018
+ 9632 8
+ 9632 1
+ 5 11021
= 11020 11022
all 11023
spec 34 10419 1770
spec 11024 10420 11025
spec 11019 10423 11026
subst 11007 11009 10931 11016 11027
refl 11003
law 11029
subst 11006 11002 10931 11028 11030
+ 10442 10465
+ 10441 10494
= 11032 11033
spec 11024 10418 11025
spec 11034 10601 11035
subst 11001 11003 10932 11031 11036
refl 10997
law 11038
subst 11000 10996 10932 11037 11039
+ 10442 10458
+ 1307 10494
= 11041 11042
spec 11024 64 11025
spec 11043 10923 11044
subst 10995 10997 10933 11040 11045
refl 10991
law 11047
subst 10994 10990 10933 11046 11048
+ 10849 1
+ 17 10494
= 11050 11051
spec 9705 10419 9706
spec 11052 10924 11053
subst 10929 10991 10934 11049 11054
subst 10929 10934 10847 10989 11055
* 51 10482
* 10916 10482
+ 11057 11058
* 51 10849
* 10919 10849
+ 11060 11061
= 11062 1
+ 10482 11058
+ 10849 11061
= 11065 11050
= 11061 1
+ 10418 10423
+ 10802 11068
+ 10441 10446
+ 10804 11070
= 11071 1
+ 10420 11068
+ 64 11073
+ 10443 11070
+ 1307 11075
= 11076 10458
+ 10443 10465
+ 10441 10472
= 11078 11079
+ 10533 1
+ 5 11081
= 10536 11082
all 11083
spec 34 10420 1770
spec 11084 10418 11085
spec 11080 10423 11086
refl 11074
law 11088
subst 11077 11073 10923 11087 11089
spec 10807 11068 10808
subst 11072 11074 10924 11090 11091
* 798 10482
+ 10812 11093
* 5 10849
* 452 10849
+ 11095 11096
= 11097 1
+ 10802 11093
+ 10804 11096
= 11100 10805
= 11096 1
* 798 5
* 798 10419
+ 11103 11104
* 452 17
* 452 10442
+ 11106 11107
= 11108 1
+ 10418 11104
+ 10441 11107
= 11111 10465
= 11107 1
* 112 10419
* 1 11114
* 127 10442
* 5 11116
= 11117 59
= 11116 1
* 934 112
* 4826 127
= 11121 5128
refl 11120
law 11123
subst 11122 934 10419 10821 11124
= 1 11121
* 4826 1
* 127 882
= 11127 11128
spec 5143 17 5144
spec 11129 112 11130
subst 11126 11120 11114 11131 11124
subst 11119 11120 10656 11125 11132
subst 11119 10656 10422 10667 11133
refl 11115
law 11135
subst 11118 11114 10422 11134 11136
spec 5123 10419 5125
subst 11113 11115 10423 11137 11138
refl 11110
law 11140
subst 11112 11104 10423 11139 11141
+ 1 11107
= 11108 11143
= 11106 1
* 1 148
* 5 146
= 11147 59
spec 5129 5 5130
refl 11146
law 11150
subst 11148 148 355 11149 11151
spec 5123 5 5125
subst 11145 11146 10418 11152 11153
refl 11105
law 11155
subst 11144 11103 10418 11154 11156
subst 11109 11110 11068 11142 11157
* 452 25
+ 11106 5121
= 11159 11160
* 6468 8
* 6468 5
* 6468 1
+ 11163 11164
= 11162 11165
all 11166
spec 74 798 1770
spec 11167 5 11168
spec 11161 10419 11169
subst 11102 11105 11068 11158 11170
refl 11099
law 11172
subst 11101 11093 11068 11171 11173
+ 1 11096
= 11097 11175
refl 11094
law 11177
subst 11176 10812 10802 10817 11178
subst 11098 11099 11069 11174 11179
* 10919 1
+ 59 5121
= 11181 11182
spec 79 798 9878
spec 11183 10482 11184
subst 11067 11094 11069 11180 11185
subst 11067 11069 10924 11092 11186
refl 11064
law 11188
subst 11066 11058 10924 11187 11189
+ 1 11061
= 11062 11191
= 11060 1
* 51 10419
+ 218 11194
* 51 10442
+ 7058 11196
= 11197 1
+ 5 11194
+ 17 11196
= 11200 25
spec 56 10419 1770
refl 11199
law 11203
subst 11201 11194 10419 11202 11204
+ 1 11196
= 11197 11206
spec 56 5 1770
refl 11195
law 11209
subst 11207 218 5 11208 11210
subst 11198 11199 10482 11205 11211
* 51 25
+ 7058 55
= 11213 11214
* 51 8
+ 218 55
= 11216 11217
all 11218
spec 74 51 1770
spec 11219 5 11220
spec 11215 10419 11221
subst 11193 11195 10482 11212 11222
refl 11059
law 11224
subst 11192 11057 10482 11223 11225
subst 11063 11064 10925 11190 11226
* 10920 1
+ 55 11181
= 11228 11229
spec 9967 10916 9968
spec 11230 10482 11231
subst 10922 11059 10925 11227 11232
subst 10922 10925 10847 11056 11233
* 10917 1020
* 10920 10414
= 11236 11228
refl 11235
law 11238
subst 11237 1020 10482 10825 11239
* 1 10414
= 10415 11241
= 422 1
+ 10916 51
+ 10919 51
= 11245 1
+ 51 798
+ 1 11247
+ 5 304
+ 51 8
= 11249 11250
spec 34 1 1770
spec 33 51 11252
spec 11251 798 11253
+ 798 51
+ 1 11255
+ 452 51
+ 5 11257
= 11258 8
+ 1 452
= 6463 11260
spec 15 798 1770
spec 11261 51 11262
refl 11256
law 11264
subst 11259 11255 11247 11263 11265
+ 10919 1
+ 5 6463
= 11267 11268
spec 22 798 9747
spec 11269 51 11270
subst 11246 11256 11248 11266 11271
subst 11246 11248 10917 11254 11272
s 10916
= 1 11245
+ 10916 0
s 11276
+ 10919 0
s 11278
= 11279 193
add0 10916
law 11281
refl 11277
law 11283
subst 11280 11276 10916 11282 11284
addS 10916 0
law 11286
subst 11246 11277 11274 11285 11287
refl 11244
law 11289
subst 11275 11244 11274 11288 11290
= 422 193
= 421 1
* 5196 1
* 5252 5
= 11295 1
+ 55 882
+ 218 4394
= 11298 1
+ 1 882
+ 5 4394
= 11301 8
refl 11300
law 11303
subst 11302 882 798 5131 11304
+ 1 4394
= 11298 11306
refl 11297
law 11308
subst 11307 55 1 10349 11309
subst 11299 11300 10916 11305 11310
* 5252 1
+ 55 4319
= 11312 11313
spec 9967 112 9968
spec 11314 1 11315
subst 11296 11297 10916 11311 11316
= 421 64
refl 616
law 11319
subst 11318 329 5196 10795 11320
subst 11293 11294 10916 11317 11321
refl 1019
law 11323
subst 11292 616 10916 11322 11324
subst 11243 11274 11244 11291 11325
subst 11243 11244 10917 11273 11326
refl 1021
law 11328
subst 11242 1019 10917 11327 11329
subst 10915 11235 10918 11240 11330
subst 10915 10918 10847 11234 11331
refl 1022
law 11333
subst 10914 1021 10847 11332 11334
subst 10417 10848 10429 10913 11335
subst 10417 10429 1026 10843 11336
gen 11337
gen 11338
gen 11339
gen 11340
mp 1031 10413 11341
intro 11342
imp 1000 9168
all 11344
imp 11345 89
all 11346
imp 11347 89
imp 204 11348
all 11349
spec 11349 1 1770
spec 92 1 1770
mp 92 11351 11352
intro 11353
imp 628 9168
all 11355
imp 11356 89
all 11357
imp 11358 89
imp 292 11359
imp 11349 11360
all 11361
= 7 0
imp 11363 89
all 11364
imp 11365 89
imp 11366 1009
all 11367
imp 11368 89
all 11369
imp 11370 89
imp 97 11371
ind 11349
* 6 112
s 11374
* 11375 1
* 238 0
s 11377
= 11376 11378
imp 11379 89
all 11380
imp 11381 89
imp 11366 11382
all 11383
spec 11369 0 1770
spec 181 1 1770
imp 97 186
imp 236 11387
imp 108 1765
imp 1582 11389
all 11390
spec 125 193 1770
spec 11391 0 11392
spec 11388 1 11393
mp 11366 11394 1770
mp 97 11395 3062
mp 180 11386 11396
intro 11397
dne 11398
intro 11399
gen 11400
mp 11384 11385 11401
intro 11402
intro 11403
mp 11372 11373 11404
spec 9104 5 9105
mp 102 11406 9107
mp 292 11407 1770
mp 204 1770 11408
= 7 420
imp 11410 89
all 11411
imp 11412 89
* 8598 17
s 11414
= 9178 11415
imp 11416 89
all 11417
imp 11418 89
imp 11413 11419
all 11420
imp 11421 89
all 11422
imp 11423 89
* 961 5
= 11425 9376
imp 11426 89
all 11427
imp 11428 89
imp 11429 89
all 11430
= 113 112
imp 11432 89
all 11433
imp 11434 89
* 1071 5
= 11436 9388
imp 11437 89
all 11438
imp 11439 89
imp 11440 89
all 11441
imp 11442 89
imp 6082 11443
imp 9318 11444
imp 8596 11445
imp 1487 11446
imp 1806 8642
imp 308 11448
all 11449
* 1148 5
s 9414
= 11451 11452
imp 11453 89
all 11454
imp 11455 89
imp 11456 89
all 11457
imp 11458 89
imp 292 11459
imp 2879 11460
imp 11450 11461
imp 1980 11462
all 11463
= 59 400
imp 11465 89
all 11466
imp 11467 89
imp 562 11468
imp 308 11469
all 11470
* 1180 5
* 7868 1
s 11473
= 11472 11474
imp 11475 89
all 11476
imp 11477 89
imp 11478 89
all 11479
imp 11480 89
imp 292 11481
imp 956 11482
imp 11471 11483
imp 2046 11484
all 11485
all 11486
spec 977 112 1770
spec 11487 17 11488
spec 11464 17 11489
spec 11447 5 11490
mp 945 11491 1770
mp 952 11492 1770
spec 92 17 1770
mp 11435 11493 11494
mp 1201 11495 1770
= 7 531
imp 11497 89
all 11498
imp 11499 89
* 9519 17
s 11501
= 9547 11502
imp 11503 89
all 11504
imp 11505 89
imp 11500 11506
all 11507
imp 11508 89
all 11509
imp 11510 89
= 7 748
imp 11512 89
all 11513
imp 11514 89
* 8854 1
* 8885 17
s 11517
= 11516 11518
imp 11519 89
all 11520
imp 11521 89
imp 11515 11522
all 11523
imp 11524 89
all 11525
imp 11526 89
* 127 11502
+ 11528 17
* 9519 11529
s 11530
= 9547 11531
imp 11532 89
all 11533
imp 11534 89
imp 11500 11535
all 11536
* 17 9376
+ 11538 1
spec 11525 11539 1770
* 1180 1
= 11541 5
imp 11542 89
all 11543
imp 11544 89
s 9624
* 9232 11546
* 112 11546
+ 11548 5
* 8598 11549
s 11550
= 1 11531
* 9519 1
s 11553
* 127 11554
+ 11555 1
* 9519 11556
s 11557
* 9521 11554
= 11558 11559
* 8885 1
s 11561
* 5 11562
+ 11563 1
* 8885 11564
s 11565
* 8885 5
s 11567
* 11568 11562
= 11566 11569
all 11570
spec 988 8598 1770
spec 11571 112 11572
spec 11560 5 11573
refl 11551
law 11575
subst 11552 11551 11547 11574 11576
= 1 127
imp 11578 89
* 9521 11502
= 9547 11580
imp 11581 89
all 11582
imp 11583 89
* 8885 252
s 11585
= 11541 11586
imp 11587 89
all 11588
imp 11589 89
* 11586 5
= 11541 11591
imp 11592 89
all 11593
imp 11594 89
imp 11590 11595
= 9471 17
imp 11597 89
all 11598
imp 11599 89
= 9471 69
imp 11601 89
all 11602
imp 11603 89
imp 11600 11604
all 11605
* 193 395
s 11607
spec 893 11608 1770
spec 11606 9232 11609
spec 11596 11546 11610
= 11516 11586
imp 11612 89
all 11613
imp 11614 89
imp 2910 11615
spec 11616 1 1770
spec 210 1 1770
spec 209 127 11618
spec 896 1 1770
spec 895 127 11620
mp 11500 11621 1770
mp 1556 11619 11622
mp 11579 11623 1770
mp 3673 11617 11624
mp 9551 11611 11625
mp 11584 1770 11626
intro 11627
* 8885 112
s 11629
* 11586 11630
= 11516 11631
imp 11632 89
all 11633
imp 11634 89
subst 2922 1 127 1770 3040
* 748 400
s 11637
* 11638 1
= 11639 5
imp 11640 89
all 11641
imp 11642 89
* 11546 9232
= 1 11580
* 9521 1
* 1 9521
= 11646 11647
spec 66 9232 1770
spec 11648 11546 11649
refl 11547
law 11651
subst 11645 11547 11644 11650 11652
* 7838 1
= 11654 11502
imp 11655 89
all 11656
imp 11657 89
= 11639 11630
imp 11659 89
all 11660
imp 11661 89
* 11630 5
= 11639 11663
imp 11664 89
all 11665
imp 11666 89
imp 11662 11667
* 1849 511
s 11669
* 11670 1
= 11671 17
imp 11672 89
all 11673
imp 11674 89
= 11671 69
imp 11676 89
all 11677
imp 11678 89
imp 11675 11679
all 11680
spec 893 7809 1770
spec 11681 11546 11682
spec 11668 9232 11683
* 7809 17
= 11685 11546
spec 11656 17 1770
mp 11686 11687 1770
intro 11688
mp 11658 11684 11689
subst 11643 11644 11547 11653 11690
subst 11635 127 1 11636 11691
mp 11584 1770 11692
intro 11693
mp 11579 11628 11694
intro 11695
dne 11696
subst 11545 11547 11551 11577 11697
intro 11698
gen 11699
mp 11537 11540 11700
intro 11701
mp 11527 1770 11702
intro 11703
gen 11704
mp 11428 1770 11705
intro 11706
dne 11707
mp 11511 1770 11708
intro 11709
gen 11710
mp 11431 11496 11711
intro 11712
dne 11713
mp 11424 1770 11714
intro 11715
gen 11716
mp 11347 11409 11717
intro 11718
dne 11719
intro 11720
intro 11721
gen 11722
mp 11362 11405 11723
mp 11350 11354 11724
intro 11725
intro 11726
gen 11727
gen 11728
mp 1018 11343 11729
intro 11730
s 148
* 17 11732
+ 11733 5
* 112 11734
s 11735
= 11736 1
* 17 17
* 5 11738
* 1 11739
+ 5871 1307
+ 11740 11741
+ 51 11742
s 934
* 11744 11732
= 1 11745
= 11745 1
+ 51 1307
+ 51 5871
* 11748 11749
+ 51 10419
+ 51 355
* 11751 11752
= 11753 1
+ 11740 1307
+ 11749 11755
* 5 10422
+ 11757 10419
+ 11752 11758
= 11759 1
+ 5871 11755
+ 51 11761
+ 355 11758
+ 51 11763
= 11764 304
+ 11757 1
+ 355 11766
+ 355 1
+ 11757 11768
= 11767 11769
+ 6893 8
+ 6893 1
+ 5 11772
= 11771 11773
all 11774
spec 34 5871 1770
spec 11775 11740 11776
spec 11770 1307 11777
refl 11762
law 11779
subst 11765 11761 11742 11778 11780
+ 11752 1
+ 51 11768
= 11782 11783
+ 9963 1
= 11785 11250
all 11786
spec 23 51 1770
spec 11787 5871 11788
spec 11784 11755 11789
subst 11760 11762 11743 11781 11790
* 51 11749
* 1307 11749
+ 11792 11793
* 51 11752
* 10419 11752
+ 11795 11796
= 11797 1
+ 11749 11793
+ 11752 11796
= 11800 11782
= 11796 1
+ 1307 11740
+ 10419 1
+ 1 10419
= 11804 11805
spec 15 1307 1770
spec 11806 11740 11807
* 1307 5871
+ 10725 11809
* 10419 51
* 10419 355
+ 11811 11812
= 11813 1
+ 1307 11809
+ 10419 11812
= 11816 11804
= 11812 1
* 1 11738
* 5 11819
* 5 10421
* 17 11821
= 11822 1
* 64 11738
spec 10734 11738 10735
* 59 11738
* 69 10421
* 1 10421
= 11827 11828
= 70 5871
spec 66 5 1770
spec 11830 1 11831
refl 11826
law 11833
subst 11829 59 64 11832 11834
= 1 11827
* 148 1
* 112 59
= 11837 11838
all 11839
spec 86 5 1770
spec 11840 1 11841
spec 84 11738 11842
subst 11836 11826 11820 11843 11834
subst 11823 11826 11824 11835 11844
subst 11823 11824 11740 11825 11845
* 17 5871
* 5 11847
* 112 355
* 17 11849
= 11850 70
= 11849 1
* 5871 17
* 355 1
* 5 882
= 11854 11855
spec 85 17 5124
spec 11856 17 11857
* 70 17
* 148 112
= 11860 798
= 882 798
spec 66 17 1770
spec 11862 1 11863
refl 11859
law 11865
subst 11861 70 5871 11864 11866
= 1 11860
spec 10664 1 10665
spec 11839 17 11869
subst 11868 11859 11847 11870 11866
subst 11852 11859 11853 11867 11871
subst 11852 11853 11819 11858 11872
refl 11848
law 11874
subst 11851 11847 11819 11873 11875
* 17 882
= 10752 11877
spec 11840 17 11841
spec 11878 5871 11879
subst 11818 11848 11820 11876 11880
subst 11818 11820 11740 11846 11881
refl 11815
law 11883
subst 11817 11809 11740 11882 11884
+ 1 11812
= 11813 11886
spec 53 1307 1770
refl 11810
law 11889
subst 11887 10725 1307 11888 11890
subst 11814 11815 11803 11885 11891
* 10419 304
+ 11811 10752
= 11893 11894
* 10442 8
* 10442 5
+ 11897 10661
= 11896 11898
all 11899
spec 74 1307 1770
spec 11900 51 11901
spec 11895 5871 11902
subst 11802 11810 11803 11892 11903
subst 11802 11803 11755 11808 11904
refl 11799
law 11906
subst 11801 11793 11755 11905 11907
+ 1 11796
= 11797 11909
= 11795 1
* 51 51
* 51 5871
+ 11912 11913
* 51 355
+ 11912 11915
= 11916 1
+ 51 11913
+ 51 11915
= 11919 304
spec 56 5871 1770
refl 11918
law 11922
subst 11920 11913 5871 11921 11923
+ 1 11915
= 11916 11925
spec 56 51 1770
refl 11914
law 11928
subst 11926 11912 51 11927 11929
subst 11917 11918 11749 11924 11930
* 51 304
+ 11912 55
= 11932 11933
spec 11219 51 11220
spec 11934 5871 11935
subst 11911 11914 11749 11931 11936
refl 11794
law 11938
subst 11910 11792 11749 11937 11939
subst 11798 11799 11756 11908 11940
* 11751 1
+ 55 10752
= 11942 11943
spec 9967 1307 9968
spec 11944 11749 11945
subst 11754 11794 11756 11941 11946
subst 11754 11756 11743 11791 11947
* 11748 979
* 11751 11732
= 11950 11942
= 11732 1
+ 5871 51
+ 1 355
= 11768 11954
spec 15 5871 1770
spec 11955 51 11956
s 5871
+ 355 51
= 1 11959
= 11959 1
+ 5871 0
s 11962
+ 355 0
s 11964
= 11965 193
add0 5871
law 11967
refl 11963
law 11969
subst 11966 11962 5871 11968 11970
addS 5871 0
law 11972
subst 11961 11963 11958 11971 11973
refl 11953
law 11975
subst 11960 11953 11958 11974 11976
= 11732 193
refl 979
law 11979
subst 11978 70 5871 11864 11980
subst 11952 11958 11953 11977 11981
subst 11952 11953 11749 11957 11982
refl 11949
law 11984
subst 11951 979 11749 11983 11985
* 1 11732
= 11745 11987
= 11744 1
+ 1307 51
spec 11806 51 11807
s 1307
+ 10419 51
= 1 11993
= 11993 1
+ 1307 0
s 11996
+ 10419 0
s 11998
= 11999 193
add0 1307
law 12001
refl 11997
law 12003
subst 12000 11996 1307 12002 12004
addS 1307 0
law 12006
subst 11995 11997 11992 12005 12007
refl 11990
law 12009
subst 11994 11990 11992 12008 12010
= 11744 193
spec 11862 5 11863
refl 984
law 12014
subst 12012 69 1307 12013 12015
subst 11989 11992 11990 12011 12016
subst 11989 11990 11748 11991 12017
refl 985
law 12019
subst 11988 984 11748 12018 12020
subst 11747 11949 11750 11986 12021
subst 11747 11750 11743 11948 12022
subst 11746 985 11743 12023 12020
+ 11742 51
+ 355 10419
+ 11757 12026
+ 12027 51
= 12028 1
+ 51 11741
+ 11740 12030
+ 11757 304
+ 51 11766
= 12032 12033
* 17 10445
+ 12035 8
+ 12035 1
+ 5 12037
= 12036 12038
all 12039
spec 34 11740 1770
spec 12040 51 12041
spec 12034 11741 12042
+ 11741 51
+ 11740 12044
+ 12026 51
+ 11757 12046
= 12047 11766
= 12046 1
+ 5871 11748
+ 355 304
= 12051 11783
spec 11775 51 11776
spec 12052 1307 12053
+ 5871 11990
+ 355 11993
= 12056 11768
refl 12055
law 12058
subst 12057 11990 11748 11991 12059
+ 12026 1
+ 355 11804
= 12061 12062
+ 6893 5
+ 12064 1
= 12065 11771
all 12066
spec 23 5871 1770
spec 12067 1307 12068
spec 12063 51 12069
subst 12049 12055 12050 12060 12070
subst 12049 12050 12030 12054 12071
refl 12045
law 12073
subst 12048 12044 12030 12072 12074
+ 12027 1
+ 11757 12061
= 12076 12077
+ 12035 5
+ 12079 1
= 12080 12036
all 12081
spec 23 11740 1770
spec 12082 11741 12083
spec 12078 51 12084
subst 12029 12045 12031 12075 12085
subst 12029 12031 11743 12043 12086
s 11742
= 1 12028
+ 11742 0
s 12090
+ 12027 0
s 12092
= 12093 193
add0 11742
law 12095
refl 12091
law 12097
subst 12094 12090 11742 12096 12098
addS 11742 0
law 12100
subst 12029 12091 12088 12099 12101
refl 12025
law 12103
subst 12089 12025 12088 12102 12104
= 11736 193
= 11735 1
* 1 1307
+ 12108 5
+ 1 12109
* 17 12110
* 5 10419
+ 12112 17
+ 5 12113
* 112 12114
= 12115 1
* 17 12109
+ 70 12117
* 112 12113
+ 148 12119
= 12120 1
+ 5871 12117
+ 355 12119
= 12123 11768
= 12119 1
* 17 12108
+ 12126 69
* 112 12112
+ 12128 934
= 12129 1
+ 11740 69
+ 11757 934
= 12132 11766
refl 12131
law 12134
subst 12133 69 1307 12013 12135
+ 1 934
= 12129 12137
= 12128 1
* 17 1307
* 1 12140
* 5 11114
= 12142 59
= 11114 1
* 1307 17
spec 11878 17 11879
* 69 17
= 11120 798
refl 12147
law 12149
subst 12148 69 1307 12013 12150
= 1 11120
* 934 1
* 112 70
= 12153 12154
spec 10664 5 10665
spec 12155 17 12156
subst 12152 12147 12140 12157 12150
subst 12144 12147 12145 12151 12158
subst 12144 12145 11739 12146 12159
refl 12141
law 12161
subst 12143 12140 11739 12160 12162
* 5871 1307
spec 11856 1307 11857
* 70 1307
* 148 10419
= 12167 10420
refl 12166
law 12169
subst 12168 70 5871 11864 12170
= 1 12167
spec 11839 1307 11869
subst 12172 12166 12126 12173 12170
subst 12139 12166 12164 12171 12174
subst 12139 12164 12141 12165 12175
subst 12139 12141 11740 12163 12176
refl 12127
law 12178
subst 12138 12126 11740 12177 12179
subst 12130 12131 11755 12136 12180
+ 12112 1
* 112 12182
+ 12128 882
= 12183 12184
spec 10634 12108 10635
spec 12185 5 12186
subst 12125 12127 11755 12181 12187
refl 12122
law 12189
subst 12124 12117 11755 12188 12190
+ 1 12119
= 12120 12192
refl 12118
law 12194
subst 12193 70 5871 11864 12195
subst 12121 12122 11761 12191 12196
spec 10634 1 10635
spec 9815 12109 12198
subst 12116 12118 11761 12197 12199
subst 12116 11761 11742 11778 12200
= 11735 882
= 11734 1
+ 12109 1
+ 12113 5
= 12205 1
+ 12108 13
+ 12112 8
+ 5 12182
= 12208 12209
* 17 10442
+ 12211 8
+ 12211 1
+ 5 12213
= 12212 12214
all 12215
spec 34 12108 1770
spec 12216 1 12217
spec 12210 5 12218
+ 12108 8
+ 12112 18
= 12221 12182
refl 12220
law 12223
subst 12222 8 13 10005 12224
+ 12113 1
+ 12112 25
= 12226 12227
+ 12211 5
+ 12229 1
= 12230 12212
all 12231
spec 23 12108 1770
spec 12232 5 12233
spec 12228 1 12234
subst 12206 12220 12207 12225 12235
subst 12206 12207 12110 12219 12236
= 11734 13
= 11733 1
* 5 11749
* 17 11752
= 12241 1
+ 5 12108
spec 9141 12108 9142
* 5 5871
+ 9799 12245
* 17 355
+ 9802 12247
= 12248 1
+ 5 12245
+ 17 12247
= 12251 25
= 12247 1
* 64 17
spec 10734 17 10735
* 59 17
* 69 112
= 12257 798
refl 12256
law 12259
subst 12258 59 64 11832 12260
= 1 12257
spec 84 17 11842
subst 12262 12256 12245 12263 12260
subst 12253 12256 12254 12261 12264
subst 12253 12254 12108 12255 12265
refl 12250
law 12267
subst 12252 12245 12108 12266 12268
+ 1 12247
= 12248 12270
refl 12246
law 12272
subst 12271 9799 5 4905 12273
subst 12249 12250 12243 12269 12274
spec 9831 5871 9832
subst 12242 12246 12243 12275 12276
subst 12242 12243 12109 12244 12277
= 11733 70
refl 980
law 12280
subst 12279 979 11749 11983 12281
subst 12239 12240 12109 12278 12282
refl 981
law 12284
subst 12238 980 12109 12283 12285
subst 12203 12204 12110 12237 12286
refl 982
law 12288
subst 12202 981 12110 12287 12289
subst 12107 12111 11742 12201 12290
refl 983
law 12292
subst 12106 982 11742 12291 12293
subst 11737 12088 12025 12105 12294
subst 11737 12025 11743 12087 12295
subst 11737 11743 985 12024 12296
gen 12297
gen 12298
gen 12299
mp 989 11731 12300
intro 12301
* 7159 5
* 7809 1
s 12304
= 12303 12305
imp 12306 89
all 12307
imp 12308 89
imp 12309 89
all 12310
imp 12311 89
= 58 252
imp 12313 89
all 12314
spec 8595 193 1770
spec 483 1 1770
mp 483 12316 12317
imp 1117 186
imp 8442 12319
spec 11391 17 11392
spec 12320 112 12321
+ 193 5
= 12323 17
spec 998 5 1770
+ 6 17
= 12326 1
+ 51 13
+ 168 5
= 1 12329
= 12329 1
+ 5194 5
= 12332 1
+ 51 18
= 12334 304
refl 11250
law 12336
subst 12335 8 13 10005 12337
+ 5194 1
+ 51 25
= 12339 12340
spec 11787 5 11788
spec 12341 1 12342
subst 12333 11250 12328 12338 12343
= 12329 13
= 168 1
+ 5 51
spec 9141 51 9142
= 1 5222
= 5222 1
+ 5 0
s 12351
= 5230 193
add0 5
law 12354
refl 12352
law 12356
subst 12353 12351 5 12355 12357
addS 5 0
law 12359
subst 12350 12352 6 12358 12360
refl 12347
law 12362
subst 12349 12347 6 12361 12363
subst 12346 12347 9963 12348 12364
refl 7
law 12366
subst 12345 6 9963 12365 12367
subst 12331 11785 12328 12344 12368
subst 12330 7 12328 12369 12367
+ 304 5
spec 11787 1 11788
spec 11786 5 12372
= 12326 42
= 6 1
+ 1 51
spec 15 1 1770
spec 14 51 12377
= 1 12347
= 12347 1
+ 1 0
s 12381
= 12352 193
add0 1
law 12384
refl 12382
law 12386
subst 12383 12381 1 12385 12387
addS 1 0
law 12389
subst 12380 12382 193 12388 12390
refl 12376
law 12392
subst 12379 12376 193 12391 12393
subst 12375 12376 304 12378 12394
refl 12323
law 12396
subst 12374 193 304 12395 12397
subst 12327 12371 12328 12373 12398
subst 12327 12328 7 12370 12399
subst 12327 7 17 1770 12400
mp 12324 12325 12401
intro 12402
mp 1000 12322 12403
mp 1841 12404 1770
mp 6082 12318 12405
* 8736 5
s 11654
= 12407 12408
imp 12409 89
all 12410
imp 12411 89
imp 12412 89
all 12413
imp 12414 89
* 7159 1
* 7158 7158
* 7158 12417
s 12418
= 12416 12419
imp 12420 89
all 12421
= 304 7158
imp 12423 89
all 12424
imp 12425 89
spec 932 957 1770
= 304 421
imp 12428 89
all 12429
imp 12430 89
imp 308 12431
imp 9322 12432
spec 816 168 1770
spec 12433 252 12434
mp 6328 12435 9353
mp 1980 12436 1770
mp 12426 12427 12437
* 531 400
s 12439
* 12440 5
s 11639
= 12441 12442
imp 12443 89
all 12444
imp 12445 89
imp 12446 89
all 12447
imp 12448 89
* 420 17
* 420 8735
* 12450 12451
+ 12452 5
* 8736 12453
= 12454 12408
imp 12455 89
all 12456
imp 12457 89
* 329 7158
* 2957 12459
+ 12460 1
spec 12447 12461 1770
* 7159 12461
* 7809 12460
s 12464
= 12463 12465
spec 12456 12460 1770
= 12454 1
* 7159 12460
+ 12469 12416
* 8736 12452
+ 12471 12407
= 12472 1
+ 12469 12419
* 8735 8735
* 8735 12475
s 12476
+ 12471 12477
= 12478 1
* 1070 12460
s 12480
+ 12469 12481
* 7722 12452
s 12483
+ 12471 12484
= 12485 1
+ 7159 1070
* 12487 12460
s 12488
+ 8736 7722
* 12490 12452
s 12491
* 1 12452
s 12493
= 12492 12494
= 1 7838
= 7838 1
+ 329 168
* 12498 395
s 12499
+ 420 329
* 12501 309
s 12502
= 12503 1
+ 7158 1070
s 12505
= 1 12490
+ 8736 1
+ 8735 1
s 12509
= 12508 12510
spec 11 7158 1770
spec 12511 1070 12512
refl 12487
law 12514
subst 12507 12487 12506 12513 12515
= 12503 193
* 12501 1
+ 600 616
= 12518 12519
+ 531 5
* 12521 1
* 531 1
+ 12523 59
= 12522 12524
all 12525
spec 80 329 1770
spec 12526 168 12527
spec 12520 395 12528
refl 12500
law 12530
subst 12517 12499 12505 12529 12531
subst 12504 12506 12487 12516 12532
s 5014
= 7838 12534
+ 329 17
s 12536
= 1 12501
addS 329 17
law 12539
refl 12498
law 12541
subst 12538 12498 12537 12540 12542
= 531 193
+ 420 112
= 1 12545
refl 12536
law 12547
subst 12546 12536 127 1770 12548
refl 420
law 12550
subst 12544 127 12536 12549 12551
subst 9974 12537 12498 12543 12552
refl 7809
law 12554
subst 12535 420 12498 12553 12555
subst 12497 12500 12487 12533 12556
subst 12496 7809 12487 12557 12555
refl 12489
law 12559
subst 12495 12487 7809 12558 12560
+ 12469 12480
s 12562
+ 12471 12483
s 12564
= 12565 193
= 1 12491
* 12490 1
* 8736 1
* 7722 1
+ 12569 12570
= 12568 12571
+ 12440 5
* 12573 1
* 12440 1
+ 12575 59
= 12574 12576
all 12577
spec 80 7159 1770
spec 12578 1070 12579
spec 12572 12460 12580
refl 12488
law 12582
subst 12567 12488 12562 12581 12583
refl 12563
law 12585
subst 12566 12562 12488 12584 12586
addS 12469 12480
law 12588
subst 12486 12563 12489 12587 12589
subst 12486 12489 12465 12561 12590
+ 12471 193
= 12478 12592
= 1 12483
= 12483 1
* 168 2957
* 395 12459
* 12596 12597
* 309 12451
* 1 12599
= 12600 12476
* 329 12450
= 1 12602
= 12602 1
* 168 5
* 329 12605
* 329 17
* 420 12607
= 12608 600
refl 12606
law 12610
subst 12609 12605 395 1770 12611
+ 12112 355
+ 1307 12613
+ 5 12614
= 1 12608
= 12608 1
+ 5 1307
* 5196 12618
* 5252 10424
= 12620 1
+ 12618 12613
+ 10424 1
+ 17 11804
= 12623 12624
spec 9705 1307 9706
spec 12625 12613 12626
* 51 12618
* 112 12618
+ 12628 12629
* 51 10424
* 127 10424
+ 12631 12632
= 12633 1
+ 12618 12629
+ 10424 12632
= 12636 12623
= 12632 1
+ 355 12112
+ 1 6893
= 11772 12640
spec 15 355 1770
spec 12641 12112 12642
* 112 1307
+ 148 12644
* 127 10419
+ 146 12646
= 12647 1
+ 355 12644
+ 6893 12646
= 12650 11772
= 12646 1
* 5 934
* 17 4826
= 12654 70
refl 12653
law 12656
subst 12655 934 10419 10821 12657
* 355 17
* 6893 1
* 17 4319
= 12660 12661
spec 11840 112 11841
spec 12662 17 12663
* 148 17
* 146 112
= 12666 798
refl 12665
law 12668
subst 12667 148 355 11149 12669
= 1 12666
* 146 1
* 127 70
= 12672 12673
spec 5143 5 5144
spec 12674 17 12675
subst 12671 12665 12644 12676 12669
subst 12652 12665 12659 12670 12677
subst 12652 12659 12653 12664 12678
subst 12652 12653 12112 12658 12679
refl 12649
law 12681
subst 12651 12644 12112 12680 12682
+ 1 12646
= 12647 12684
refl 12645
law 12686
subst 12685 148 355 11149 12687
subst 12648 12649 12639 12683 12688
* 127 25
+ 146 4319
= 12690 12691
* 252 8
+ 5139 4324
= 12693 12694
all 12695
spec 74 112 1770
spec 12696 5 12697
spec 12692 1307 12698
subst 12638 12645 12639 12689 12699
subst 12638 12639 12613 12643 12700
refl 12635
law 12702
subst 12637 12629 12613 12701 12703
+ 1 12632
= 12633 12705
= 12631 1
* 51 1307
+ 218 12708
+ 7058 11194
= 12710 1
+ 5 12708
+ 17 11194
= 12713 25
spec 56 1307 1770
refl 12712
law 12716
subst 12714 12708 1307 12715 12717
+ 1 11194
= 12710 12719
refl 12709
law 12721
subst 12720 218 5 11208 12722
subst 12711 12712 12618 12718 12723
spec 11215 1307 11221
subst 12707 12709 12618 12724 12725
refl 12630
law 12727
subst 12706 12628 12618 12726 12728
subst 12634 12635 12622 12704 12729
spec 11314 12618 11315
subst 12621 12630 12622 12730 12731
subst 12621 12622 12615 12627 12732
* 5196 12605
* 5252 12607
= 12735 11312
= 12607 1
* 5194 5
* 5196 17
= 12739 1
+ 218 69
+ 7058 934
= 12742 1
+ 5 69
+ 17 934
= 12745 25
refl 12744
law 12747
subst 12746 69 1307 12013 12748
= 12742 12137
refl 12741
law 12751
subst 12750 218 5 11208 12752
subst 12743 12744 12618 12749 12753
= 11294 11297
spec 9967 17 9968
spec 12755 5 12756
subst 12740 12741 12618 12754 12757
= 12607 5871
refl 12605
law 12760
subst 12759 168 5194 5242 12761
subst 12737 12738 12618 12758 12762
refl 12734
law 12764
subst 12736 12605 12618 12763 12765
* 1 12607
= 12608 12767
subst 12768 329 5196 10795 12611
subst 12617 12734 12619 12766 12769
subst 12617 12619 12615 12733 12770
subst 12616 12606 12615 12771 12611
+ 5 355
* 5194 12773
+ 17 6893
* 5196 12775
= 12776 1
+ 1307 12112
+ 12773 12778
+ 10419 12211
+ 12775 12780
= 12781 1
+ 355 12778
+ 5 12783
+ 6893 12780
+ 17 12785
= 12786 25
= 12785 1
+ 1307 12639
+ 6893 12211
+ 10419 12790
= 12791 11804
refl 12789
law 12793
subst 12792 12639 12613 12643 12794
+ 6893 11804
+ 10419 11772
= 12796 12797
+ 1219 8
+ 1219 1
+ 5 12800
= 12799 12801
all 12802
spec 34 355 1770
spec 12803 1307 12804
spec 12798 12112 12805
subst 12788 12789 12614 12795 12806
refl 12784
law 12808
subst 12787 12783 12614 12807 12809
+ 12775 1
+ 17 11772
= 12811 12812
spec 9705 355 9706
spec 12813 12778 12814
subst 12782 12784 12615 12810 12815
* 51 12773
* 17 12773
+ 12817 12818
* 51 12775
* 112 12775
+ 12820 12821
= 12822 1
+ 12773 12818
+ 12775 12821
= 12825 12811
= 12821 1
+ 69 12247
* 112 6893
+ 934 12829
= 12830 1
+ 1307 12247
+ 10419 12829
= 12833 11804
= 12829 1
* 1307 112
spec 11878 112 11879
* 934 127
= 12838 5128
refl 12257
law 12840
subst 12839 69 1307 12013 12841
= 1 12838
spec 12155 112 12156
subst 12843 12257 12247 12844 12841
subst 12835 12257 12836 12842 12845
subst 12835 12836 12112 12837 12846
refl 12832
law 12848
subst 12834 12247 12112 12847 12849
+ 1 12829
= 12830 12851
refl 12828
law 12853
subst 12852 69 1307 12013 12854
subst 12831 12832 12778 12850 12855
* 112 25
+ 934 882
= 12857 12858
spec 10634 5 10635
spec 12859 355 12860
subst 12827 12828 12778 12856 12861
refl 12824
law 12863
subst 12826 12818 12778 12862 12864
+ 1 12821
= 12822 12866
= 12820 1
+ 218 11915
* 51 6893
+ 7058 12870
= 12871 1
+ 5 11915
+ 17 12870
= 12874 25
spec 56 355 1770
refl 12873
law 12877
subst 12875 11915 355 12876 12878
+ 1 12870
= 12871 12880
refl 12869
law 12882
subst 12881 218 5 11208 12883
subst 12872 12873 12773 12879 12884
spec 11215 355 11221
subst 12868 12869 12773 12885 12886
refl 12819
law 12888
subst 12867 12817 12773 12887 12889
subst 12823 12824 12779 12865 12890
spec 12755 12773 12756
subst 12777 12819 12779 12891 12892
subst 12777 12779 12615 12816 12893
* 5194 2957
* 5196 12450
= 12896 11294
= 12450 1
* 5196 5
* 5252 17
= 12900 1
+ 218 148
+ 7058 146
= 12903 1
+ 5 148
+ 17 146
= 12906 25
refl 12905
law 12908
subst 12907 148 355 11149 12909
+ 1 146
= 12903 12911
refl 12902
law 12913
subst 12912 218 5 11208 12914
subst 12904 12905 12773 12910 12915
spec 11314 5 11315
subst 12901 12902 12773 12916 12917
= 12450 5871
refl 2957
law 12920
subst 12919 329 5196 10795 12921
subst 12898 12899 12773 12918 12922
refl 12895
law 12924
subst 12897 2957 12773 12923 12925
* 1 12450
= 12602 12927
refl 12596
law 12929
subst 12928 168 5194 5242 12930
subst 12604 12895 12774 12926 12931
subst 12604 12774 12615 12894 12932
subst 12604 12615 12606 12772 12933
subst 12604 12606 7158 12612 12934
subst 12603 12596 7158 12935 12930
* 8735 1
= 12937 12476
= 1 12599
= 12599 1
* 395 329
* 12941 7158
* 309 420
* 12943 8735
* 1 8735
= 12944 12945
* 309 1
= 12947 5014
spec 66 395 1770
spec 12948 329 12949
refl 12942
law 12951
subst 12946 12941 7158 12950 12952
= 1 12944
* 12943 1
* 309 600
= 12955 12956
* 400 5
* 12958 1
* 400 59
= 12959 12960
all 12961
spec 86 395 1770
spec 12962 329 12963
spec 12957 7158 12964
subst 12954 12942 12597 12965 12952
subst 12940 12942 12417 12953 12966
refl 12597
law 12968
subst 12939 12597 12417 12967 12969
refl 12418
law 12971
subst 12938 12417 12597 12970 12972
subst 12601 7158 12596 12936 12973
* 12450 1
* 7722 12975
* 12602 12947
= 12976 12977
* 7768 59
* 400 1
* 421 12980
= 12979 12981
all 12982
* 531 17
* 12984 59
* 532 70
= 12985 12986
all 12987
all 12988
spec 940 168 1770
spec 12989 395 12990
spec 12983 2957 12991
spec 12978 12459 12992
subst 12595 12598 12418 12974 12993
refl 12480
law 12995
subst 12594 12480 12418 12994 12996
refl 12474
law 12998
subst 12593 12418 12480 12997 12999
subst 12479 12482 12465 12591 13000
+ 12471 1
= 12472 13002
refl 12470
law 13004
subst 13003 12416 12419 1770 13005
subst 12473 12474 12465 13001 13006
+ 12452 1
* 8736 13008
+ 12471 12569
= 13009 13010
* 12440 8
+ 12441 12575
= 13012 13013
all 13014
spec 74 7159 1770
spec 13015 12460 13016
spec 13011 1 13017
subst 12468 12470 12465 13007 13018
mp 12466 12467 13019
intro 13020
mp 12458 12462 13021
intro 13022
mp 12449 1770 13023
intro 13024
gen 13025
mp 12422 12438 13026
intro 13027
dne 13028
mp 12415 1770 13029
intro 13030
gen 13031
mp 12315 12406 13032
intro 13033
dne 13034
mp 12312 1770 13035
intro 13036
gen 13037
mp 291 1770 13038
intro 13039
dne 13040
intro 13041
intro 13042
intro 13043
intro 13044
gen 13045
gen 13046
gen 13047
gen 13048
mp 978 12302 13049
intro 13050
* 4826 69
= 13052 1
* 112 83
* 112 69
* 127 13055
= 13056 1
* 112 10733
* 146 148
= 1 13059
spec 12674 70 12675
refl 936
law 13062
subst 13060 936 13058 13061 13063
= 13056 4319
= 13055 1
* 17 148
= 1 13067
= 13067 1
= 13067 70
refl 10733
law 13071
subst 13070 70 5871 11864 13072
subst 13069 12245 12108 12266 13073
subst 13068 10733 12108 13074 13072
* 17 64
= 12644 1
* 1 69
= 12653 59
refl 13078
law 13080
subst 13079 69 1307 12013 13081
* 5871 5
spec 11856 5 11857
* 70 5
= 12665 5871
refl 13085
law 13087
subst 13086 70 5871 11864 13088
= 1 12665
spec 11839 5 11869
subst 13090 13085 13076 13091 13088
subst 13077 13085 13083 13089 13092
subst 13077 13083 13078 13084 13093
subst 13077 13078 12108 13082 13094
= 13055 882
refl 83
law 13097
subst 13096 59 64 11832 13098
subst 13066 13076 12108 13095 13099
subst 13066 12108 10733 13075 13100
refl 13054
law 13102
subst 13065 83 10733 13101 13103
subst 13057 13058 936 13064 13104
spec 11129 59 11130
subst 13053 13054 936 13105 13106
gen 13107
gen 13108
gen 13109
gen 13110
mp 941 13051 13111
intro 13112
spec 923 1 1770
mp 308 13114 1770
* 168 1
* 17 11738
s 13117
= 13116 13118
imp 13119 89
all 13120
imp 13121 89
s 59
* 6 13123
= 13124 927
spec 13120 13123 1770
s 64
* 193 13127
* 1 1
* 1 13129
s 13130
= 13128 13131
* 6 5
s 13133
* 6190 13134
= 13135 1
+ 13129 13130
+ 13129 13137
+ 13129 13138
+ 1 13139
+ 1 13140
+ 1 13141
+ 51 13142
+ 51 13143
* 193 193
* 193 13145
s 13146
* 6 6
* 6 13148
s 13149
= 1 13150
= 13150 1
+ 13143 51
+ 925 926
+ 925 13154
+ 925 13155
+ 5 13156
+ 5 13157
+ 5 13158
+ 51 13159
+ 13160 51
= 13161 1
+ 13142 51
+ 51 13163
+ 13159 51
+ 51 13165
= 13166 304
= 13165 1
+ 51 13141
+ 1 13169
spec 11251 13141 11253
+ 13141 51
+ 1 13172
+ 13158 51
+ 5 13174
= 13175 8
= 13174 1
+ 51 13140
+ 1 13178
spec 11251 13140 11253
+ 13140 51
+ 1 13181
+ 13157 51
+ 5 13183
= 13184 8
= 13183 1
+ 51 13139
+ 1 13187
spec 11251 13139 11253
+ 13139 51
+ 1 13190
+ 13156 51
+ 5 13192
= 13193 8
= 13192 1
+ 51 13138
+ 13129 13196
+ 925 304
+ 925 1
+ 51 13199
= 13198 13200
+ 11738 8
+ 11738 1
+ 5 13203
= 13202 13204
all 13205
spec 34 13129 1770
spec 13206 51 13207
spec 13201 13138 13208
+ 13138 51
+ 13129 13210
+ 13155 51
+ 925 13212
= 13213 13199
= 13212 1
+ 51 13137
+ 13129 13216
spec 13201 13137 13208
+ 13137 51
+ 13129 13219
+ 13154 51
+ 925 13221
= 13222 13199
= 13221 1
+ 51 13130
+ 13129 13225
spec 13201 13130 13208
+ 13130 51
+ 13129 13228
+ 926 51
+ 925 13230
= 13231 13199
+ 926 1
+ 1 926
= 13233 13234
spec 15 13130 1770
spec 13235 51 13236
refl 13229
law 13238
subst 13232 13228 13225 13237 13239
+ 13154 1
+ 925 13233
= 13241 13242
+ 11738 5
+ 13244 1
= 13245 13202
all 13246
spec 23 13129 1770
spec 13247 13130 13248
spec 13243 51 13249
subst 13224 13229 13226 13240 13250
subst 13224 13226 13216 13227 13251
refl 13220
law 13253
subst 13223 13219 13216 13252 13254
+ 13155 1
+ 925 13241
= 13256 13257
spec 13247 13137 13248
spec 13258 51 13259
subst 13215 13220 13217 13255 13260
subst 13215 13217 13196 13218 13261
refl 13211
law 13263
subst 13214 13210 13196 13262 13264
+ 13156 1
+ 925 13256
= 13266 13267
spec 13247 13138 13248
spec 13268 51 13269
subst 13195 13211 13197 13265 13270
subst 13195 13197 13187 13209 13271
refl 13191
law 13273
subst 13194 13190 13187 13272 13274
+ 13157 1
+ 5 13266
= 13276 13277
spec 22 13139 9747
spec 13278 51 13279
subst 13186 13191 13188 13275 13280
subst 13186 13188 13178 13189 13281
refl 13182
law 13283
subst 13185 13181 13178 13282 13284
+ 13158 1
+ 5 13276
= 13286 13287
spec 22 13140 9747
spec 13288 51 13289
subst 13177 13182 13179 13285 13290
subst 13177 13179 13169 13180 13291
refl 13173
law 13293
subst 13176 13172 13169 13292 13294
+ 13159 1
+ 5 13286
= 13296 13297
spec 22 13141 9747
spec 13298 51 13299
subst 13168 13173 13170 13295 13300
subst 13168 13170 13143 13171 13301
refl 13164
law 13303
subst 13167 13163 13143 13302 13304
+ 13160 1
+ 51 13296
= 13306 13307
spec 11787 13142 11788
spec 13308 51 13309
subst 13162 13164 13144 13305 13310
s 13143
= 1 13161
+ 13143 0
s 13314
+ 13160 0
s 13316
= 13317 193
add0 13143
law 13319
refl 13315
law 13321
subst 13318 13314 13143 13320 13322
addS 13143 0
law 13324
subst 13162 13315 13312 13323 13325
refl 13153
law 13327
subst 13313 13153 13312 13326 13328
= 13150 193
= 13149 1
+ 1 13129
+ 1 13332
+ 51 13333
* 304 13334
+ 5 925
+ 5 13336
+ 51 13337
* 9963 13338
= 13339 1
+ 1 13138
+ 13334 13341
+ 5 13155
+ 13338 13343
= 13344 1
+ 13333 13341
+ 51 13346
+ 13337 13343
+ 51 13348
= 13349 304
= 13348 1
+ 13332 13341
+ 1 13352
+ 13336 13343
+ 5 13354
= 13355 8
= 13354 1
+ 13129 13341
+ 1 13358
+ 925 13343
+ 5 13360
= 13361 8
+ 925 8
+ 5 13199
= 13363 13364
spec 13206 1 13207
spec 13365 13138 13366
refl 13359
law 13368
subst 13362 13358 13140 13367 13369
+ 13336 1
= 13371 13364
spec 22 13129 9747
spec 13372 13341 13373
subst 13357 13359 13141 13370 13374
refl 13353
law 13376
subst 13356 13352 13141 13375 13377
+ 13337 1
+ 5 13371
= 13379 13380
spec 22 13332 9747
spec 13381 13341 13382
subst 13351 13353 13142 13378 13383
refl 13347
law 13385
subst 13350 13346 13142 13384 13386
+ 13338 1
+ 51 13379
= 13388 13389
spec 11787 13333 11788
spec 13390 13341 13391
subst 13345 13347 13143 13387 13392
* 51 13334
* 1 13334
+ 13394 13395
* 51 13338
* 5 13338
+ 13397 13398
= 13399 1
+ 13334 13395
+ 13338 13398
= 13402 13388
= 13398 1
* 1 13333
+ 52 13405
* 5 13337
+ 9799 13407
= 13408 1
+ 1 13405
+ 5 13407
= 13411 8
= 13407 1
* 1 13332
+ 13129 13414
* 5 13336
+ 925 13416
= 13417 13199
* 5 8
+ 925 59
= 13419 13420
spec 73 1 9852
spec 13421 13129 13422
refl 13415
law 13424
subst 13418 13414 13137 13423 13425
spec 13421 13332 13422
subst 13413 13415 13138 13426 13427
refl 13410
law 13429
subst 13412 13405 13138 13428 13430
+ 1 13407
= 13408 13432
refl 13406
law 13434
subst 13433 52 1 9860 13435
subst 13409 13410 13341 13431 13436
spec 9867 13333 9868
subst 13404 13406 13341 13437 13438
refl 13401
law 13440
subst 13403 13395 13341 13439 13441
+ 1 13398
= 13399 13443
= 13397 1
* 51 13333
+ 11912 13446
* 51 13337
+ 11912 13448
= 13449 1
+ 51 13446
+ 51 13448
= 13452 304
= 13448 1
* 51 13332
+ 55 13455
* 51 13336
+ 218 13457
= 13458 1
+ 1 13455
+ 5 13457
= 13461 8
= 13457 1
* 51 13129
+ 55 13464
* 51 925
+ 218 13466
= 13467 1
+ 1 13464
+ 5 13466
= 13470 8
spec 56 13129 1770
refl 13469
law 13473
subst 13471 13464 13129 13472 13474
+ 1 13466
= 13467 13476
refl 13465
law 13478
subst 13477 55 1 10349 13479
subst 13468 13469 13332 13475 13480
spec 11219 1 11220
spec 11218 13129 13482
subst 13463 13465 13332 13481 13483
refl 13460
law 13485
subst 13462 13455 13332 13484 13486
+ 1 13457
= 13458 13488
refl 13456
law 13490
subst 13489 55 1 10349 13491
subst 13459 13460 13333 13487 13492
spec 11218 13332 13482
subst 13454 13456 13333 13493 13494
refl 13451
law 13496
subst 13453 13446 13333 13495 13497
+ 1 13448
= 13449 13499
refl 13447
law 13501
subst 13500 11912 51 11927 13502
subst 13450 13451 13334 13498 13503
spec 11934 13333 11935
subst 13445 13447 13334 13504 13505
refl 13396
law 13507
subst 13444 13394 13334 13506 13508
subst 13400 13401 13342 13442 13509
spec 9967 1 9968
spec 9966 13334 13511
subst 13340 13396 13342 13510 13512
subst 13340 13342 13143 13393 13513
* 304 13145
* 9963 13148
= 13516 9964
= 13148 1
* 304 304
* 9963 9963
= 13520 1
+ 304 13332
spec 11786 13332 12372
* 1 304
+ 11932 13524
* 51 9963
* 5 9963
+ 13526 13527
= 13528 1
+ 304 13524
+ 9963 13527
= 13531 11785
= 13527 1
+ 52 13129
+ 9799 925
+ 1 925
= 13535 13536
refl 13534
law 13538
subst 13537 52 1 9860 13539
spec 9867 1 9868
subst 13533 13534 13332 13540 13541
refl 13530
law 13543
subst 13532 13524 13332 13542 13544
+ 1 13527
= 13528 13546
= 13526 1
+ 11912 218
= 13549 1
+ 51 55
+ 51 218
= 13552 304
refl 13551
law 13554
subst 13553 55 1 10349 13555
+ 1 218
= 13549 13557
refl 11933
law 13559
subst 13558 11912 51 11927 13560
subst 13550 13551 304 13556 13561
spec 11934 1 11935
subst 13548 11933 304 13562 13563
refl 13525
law 13565
subst 13547 11932 304 13564 13566
subst 13529 13530 13522 13545 13567
spec 9966 304 13511
subst 13521 13525 13522 13568 13569
subst 13521 13522 13334 13523 13570
* 304 193
* 9963 6
= 13573 9964
refl 13572
law 13575
subst 13574 193 304 12395 13576
* 1 6
= 13148 13578
refl 13145
law 13580
subst 13579 193 304 12395 13581
subst 13518 13572 13519 13577 13582
subst 13518 13519 13334 13571 13583
refl 13515
law 13585
subst 13517 13145 13334 13584 13586
* 1 13148
= 13149 13588
refl 13146
law 13590
subst 13589 193 304 12395 13591
subst 13331 13515 13335 13587 13592
subst 13331 13335 13143 13514 13593
refl 13147
law 13595
subst 13330 13146 13143 13594 13596
subst 13152 13312 13153 13329 13597
subst 13152 13153 13144 13311 13598
subst 13151 13147 13144 13599 13596
+ 51 304
+ 51 13332
* 13601 13602
+ 51 9963
+ 51 13336
* 13604 13605
= 13606 1
+ 1 13341
+ 51 13608
+ 13602 13609
+ 5 13343
+ 51 13611
+ 13605 13612
= 13613 1
+ 13332 13609
+ 51 13615
+ 13336 13612
+ 51 13617
= 13618 304
= 13617 1
+ 13129 13609
+ 1 13621
+ 925 13612
+ 5 13623
= 13624 8
= 13623 1
+ 13129 13608
+ 51 13627
+ 925 13611
+ 51 13629
= 13630 304
= 13629 1
spec 13365 13341 13366
subst 13632 13359 13141 13370 13633
refl 13628
law 13635
subst 13631 13627 13141 13634 13636
spec 13201 13608 13208
subst 13626 13628 13169 13637 13638
refl 13622
law 13640
subst 13625 13621 13169 13639 13641
spec 13372 13609 13373
subst 13620 13622 13170 13642 13643
subst 13620 13170 13143 13171 13644
refl 13616
law 13646
subst 13619 13615 13143 13645 13647
+ 13605 1
+ 51 13371
= 13649 13650
spec 11787 13332 11788
spec 13651 13609 13652
subst 13614 13616 13144 13648 13653
* 51 13602
* 304 13602
+ 13655 13656
* 51 13605
* 9963 13605
+ 13658 13659
= 13660 1
+ 13602 13656
+ 13605 13659
= 13663 13649
= 13659 1
+ 1 13137
+ 13602 13666
+ 5 13154
+ 13605 13668
= 13669 1
+ 13332 13666
+ 51 13671
+ 13336 13668
+ 51 13673
= 13674 304
= 13673 1
+ 13129 13666
+ 1 13677
+ 925 13668
+ 5 13679
= 13680 8
spec 13365 13137 13366
refl 13678
law 13683
subst 13681 13677 13341 13682 13684
spec 13372 13666 13373
subst 13676 13678 13608 13685 13686
refl 13672
law 13688
subst 13675 13671 13608 13687 13689
spec 13651 13666 13652
subst 13670 13672 13609 13690 13691
* 1 13602
+ 13655 13693
* 5 13605
+ 13658 13695
= 13696 1
+ 13602 13693
+ 13605 13695
= 13699 13649
= 13695 1
+ 52 13414
+ 9799 13416
= 13703 1
+ 1 13414
+ 5 13416
= 13706 8
refl 13705
law 13708
subst 13707 13414 13137 13423 13709
+ 1 13416
= 13703 13711
refl 13702
law 13713
subst 13712 52 1 9860 13714
subst 13704 13705 13666 13710 13715
spec 9867 13332 9868
subst 13701 13702 13666 13716 13717
refl 13698
law 13719
subst 13700 13693 13666 13718 13720
+ 1 13695
= 13696 13722
= 13658 1
+ 11912 13455
+ 11912 13457
= 13726 1
+ 51 13455
+ 51 13457
= 13729 304
refl 13728
law 13731
subst 13730 13455 13332 13484 13732
= 13726 13488
refl 13725
law 13735
subst 13734 11912 51 11927 13736
subst 13727 13728 13602 13733 13737
spec 11934 13332 11935
subst 13724 13725 13602 13738 13739
refl 13694
law 13741
subst 13723 13655 13602 13740 13742
subst 13697 13698 13667 13721 13743
spec 9966 13602 13511
subst 13665 13694 13667 13744 13745
subst 13665 13667 13609 13692 13746
refl 13662
law 13748
subst 13664 13656 13609 13747 13749
+ 1 13659
= 13660 13751
refl 13657
law 13753
subst 13752 13655 13602 13740 13754
subst 13661 13662 13610 13750 13755
* 13604 1
+ 55 9964
= 13757 13758
spec 9967 304 9968
spec 13759 13602 13760
subst 13607 13657 13610 13756 13761
subst 13607 13610 13144 13654 13762
* 193 1
s 13764
* 13601 13765
* 13604 13134
= 13767 13757
= 13134 1
+ 13332 51
+ 13336 51
= 13771 1
+ 51 13129
+ 1 13773
spec 11251 13129 11253
+ 13129 51
+ 1 13776
+ 925 51
+ 5 13778
= 13779 8
= 13199 13536
spec 15 13129 1770
spec 13781 51 13782
refl 13777
law 13784
subst 13780 13776 13773 13783 13785
spec 13372 51 13373
subst 13772 13777 13774 13786 13787
subst 13772 13774 13602 13775 13788
s 13332
= 1 13771
+ 13332 0
s 13792
+ 13336 0
s 13794
= 13795 193
add0 13332
law 13797
refl 13793
law 13799
subst 13796 13792 13332 13798 13800
addS 13332 0
law 13802
subst 13772 13793 13790 13801 13803
refl 13770
law 13805
subst 13791 13770 13790 13804 13806
= 13134 193
= 13133 1
* 304 1
* 9963 5
= 13811 1
+ 55 13129
+ 218 925
= 13814 13536
refl 13813
law 13816
subst 13815 55 1 10349 13817
spec 9966 1 13511
subst 13812 13813 13332 13818 13819
= 13133 64
refl 13764
law 13822
subst 13821 193 304 12395 13823
subst 13809 13810 13332 13820 13824
refl 13765
law 13826
subst 13808 13764 13332 13825 13827
subst 13769 13790 13770 13807 13828
subst 13769 13770 13602 13789 13829
refl 13766
law 13831
subst 13768 13765 13602 13830 13832
* 1 13134
= 13135 13834
s 193
= 6190 1
+ 304 51
+ 9963 51
= 13839 1
+ 51 12376
+ 51 12347
= 13842 304
refl 13841
law 13844
subst 13843 12376 304 12378 13845
spec 11786 51 12372
subst 13840 13841 13601 13846 13847
s 304
= 1 13839
+ 304 0
s 13851
+ 9963 0
s 13853
= 13854 193
add0 304
law 13856
refl 13852
law 13858
subst 13855 13851 304 13857 13859
addS 304 0
law 13861
subst 13840 13852 13849 13860 13862
refl 13838
law 13864
subst 13850 13838 13849 13863 13865
= 6190 193
refl 13836
law 13868
subst 13867 193 304 12395 13869
subst 13837 13849 13838 13866 13870
subst 13837 13838 13601 13848 13871
* 13836 13765
refl 13873
law 13874
subst 13835 13836 13601 13872 13875
subst 13136 13766 13603 13833 13876
subst 13136 13603 13144 13763 13877
subst 13136 13144 13147 13600 13878
subst 13132 193 5 6051 13879
mp 13125 13126 13880
intro 13881
mp 13122 1770 13882
intro 13883
gen 13884
mp 196 13115 13885
intro 13886
dne 13887
intro 13888
gen 13889
mp 933 13113 13890
intro 13891
mp 308 4290 1770
mp 2112 13893 4297
intro 13894
mp 192 6022 13895
intro 13896
gen 13897
mp 924 13892 13898
intro 13899
imp 1263 908
imp 308 13901
all 13902
imp 13903 912
imp 13904 89
imp 13905 89
imp 308 13906
imp 13907 89
imp 13908 89
all 13909
imp 13910 89
imp 920 13911
all 13912
imp 1306 908
imp 308 13914
all 13915
imp 13916 200
imp 13917 89
imp 13918 89
imp 308 13919
imp 13920 89
imp 13921 89
all 13922
imp 13923 89
ind 920
= 59 168
imp 13926 89
all 13927
imp 13928 89
imp 1306 13929
imp 308 13930
all 13931
imp 102 89
imp 13932 13933
imp 13934 89
imp 13935 89
imp 483 13936
imp 13937 89
spec 13922 193 1770
mp 483 1770 12317
mp 308 2436 1770
mp 1306 13941 1770
mp 1302 2430 13942
intro 13943
dne 13944
intro 13945
intro 13946
gen 13947
mp 13932 1770 13948
mp 102 13949 9107
intro 13950
mp 13935 13940 13951
intro 13952
mp 13938 13939 13953
intro 13954
mp 13924 13925 13955
imp 6334 908
imp 308 13957
all 13958
imp 13959 6078
imp 13960 89
imp 13961 89
imp 308 13962
imp 13963 89
imp 13964 89
all 13965
imp 13966 89
* 5 168
= 304 13968
imp 13969 89
all 13970
imp 13971 89
* 17 329
= 59 13973
imp 13974 89
all 13975
imp 13976 89
imp 1263 13977
imp 308 13978
all 13979
= 113 13968
imp 13981 89
all 13982
imp 13983 89
imp 13984 89
imp 13980 13985
imp 13986 89
imp 13987 89
imp 13972 13988
imp 13989 89
spec 13965 13578 1770
spec 816 1 1770
spec 815 6 13992
mp 308 13993 1770
mp 1259 13994 6368
mp 13972 1770 13995
= 1 168
imp 13997 89
= 70 112
imp 13999 89
all 14000
imp 14001 89
= 70 148
imp 14003 89
all 14004
imp 14005 89
imp 14002 14006
spec 893 1 1770
spec 892 5 14008
spec 14007 168 14009
imp 562 993
imp 308 14011
spec 14012 1 1770
mp 308 14013 1770
spec 895 17 11620
spec 209 168 11618
mp 1263 14016 1770
mp 13998 14017 1770
mp 628 14015 14018
mp 451 14014 14019
mp 908 14010 14020
mp 13977 1770 14021
intro 14022
= 64 13968
spec 13975 5 1770
= 5871 13973
subst 2922 1 168 1770 3040
* 1 329
= 616 14028
spec 66 168 1770
spec 14029 5 14030
subst 14026 168 1 14027 14031
mp 14024 14025 14032
intro 14033
mp 13977 1770 14034
intro 14035
mp 13998 14023 14036
intro 14037
dne 14038
intro 14039
intro 14040
gen 14041
mp 13980 1770 14042
= 8 13968
imp 14044 89
all 14045
imp 14046 89
spec 5969 1 5970
spec 3086 13578 14048
mp 121 14049 1770
spec 903 1 1770
spec 902 6 14051
mp 1259 14052 6368
mp 14047 14050 14053
mp 13984 14043 14054
intro 14055
mp 13987 13996 14056
intro 14057
mp 13990 13991 14058
intro 14059
intro 14060
mp 121 1770 1770
intro 14062
intro 14063
mp 913 1770 14064
intro 14065
dne 14066
mp 121 14061 14067
intro 14068
mp 911 1770 1770
intro 14070
intro 14071
mp 913 1770 14072
intro 14073
dne 14074
mp 911 14069 14075
intro 14076
mp 914 1770 1770
intro 14078
intro 14079
mp 916 1770 14080
intro 14081
dne 14082
mp 914 14077 14083
intro 14084
mp 916 1770 8420
intro 14086
dne 14087
mp 308 14085 14088
intro 14089
mp 917 14090 1770
mp 13967 1770 14091
intro 14092
gen 14093
mp 919 1770 14094
intro 14095
dne 14096
intro 14097
gen 14098
mp 13913 13956 14099
gen 14100
mp 922 13900 14101
intro 14102
+ 9802 1
= 14104 69
imp 14105 89
all 14106
imp 14107 89
= 25 9802
imp 14109 89
all 14110
imp 14111 89
= 113 10621
imp 14113 89
all 14114
imp 14115 89
+ 10621 1
= 14117 5
imp 14118 89
all 14119
imp 14120 89
imp 14121 121
imp 14116 14122
spec 3087 9799 3088
spec 14123 59 14124
= 5 9799
imp 3348 121
spec 110 5 1770
spec 14127 9799 14128
= 1 9802
refl 9799
law 14131
subst 14130 9799 5 4905 14132
mp 14126 14129 14133
mp 14112 14125 14134
= 14117 148
imp 14136 89
all 14137
imp 14138 89
imp 308 14139
imp 11435 14140
= 147 4394
imp 14142 89
all 14143
imp 14144 89
imp 108 14145
imp 9318 14146
all 14147
= 1501 112
imp 14149 89
all 14150
imp 14151 89
* 252 17
+ 14153 1
= 14154 148
imp 14155 89
all 14156
imp 14157 89
imp 108 14158
imp 14152 14159
all 14160
all 14161
spec 157 5 1770
spec 14162 5 14163
spec 14148 51 14164
spec 14141 1 14165
mp 8455 14166 8457
mp 308 14167 1770
mp 14108 14135 14168
intro 14169
gen 14170
gen 14171
mp 904 14103 14172
intro 14173
+ 5222 1
= 14175 12347
imp 14176 89
all 14177
imp 14178 89
= 5277 18
imp 14180 89
all 14181
imp 14182 89
imp 14183 3084
all 14184
spec 166 5 1770
spec 14185 1 14186
spec 164 51 14187
= 169 12347
imp 14189 89
all 14190
imp 14191 89
= 14175 168
imp 14193 89
all 14194
imp 14195 89
+ 5227 1
= 14197 329
imp 14198 89
all 14199
imp 14200 89
= 14197 5
imp 14202 89
all 14203
imp 14204 89
imp 1765 14205
imp 14201 14206
+ 5264 1
= 14208 17
imp 14209 89
all 14210
imp 14211 89
= 14208 5
imp 14213 89
all 14214
imp 14215 89
imp 108 14216
imp 14212 14217
all 14218
spec 125 12347 1770
spec 14219 6 14220
spec 14207 12376 14221
= 12347 6
imp 12350 14205
spec 110 12347 1770
spec 14224 6 14225
subst 13997 6 9963 12365 3365
subst 12350 9963 6 14227 12348
mp 14223 14226 14228
mp 14196 14222 14229
= 7 12347
imp 14231 89
all 14232
imp 14233 89
= 330 168
imp 14235 89
all 14236
imp 14237 89
imp 186 1765
imp 14238 14239
spec 8510 193 8511
spec 14240 12376 14241
mp 173 14242 1770
= 193 12376
imp 12375 186
spec 110 193 1770
spec 14245 12376 14246
subst 12379 12376 304 12378 12393
subst 12375 304 12376 14248 12395
mp 14244 14247 14249
mp 14234 14243 14250
mp 14192 14230 14251
mp 14179 14188 14252
intro 14253
gen 14254
gen 14255
mp 897 14174 14256
intro 14257
= 4319 934
imp 14259 89
all 14260
imp 14261 89
* 112 64
= 14263 69
spec 14260 64 1770
* 127 1307
= 14266 1
* 882 5
* 4394 17
= 14269 5871
refl 14268
law 14271
subst 14270 882 17 1770 14272
= 1 14269
spec 5138 5 5145
subst 14274 14268 14263 14275 14272
subst 14267 14268 69 14273 14276
mp 14264 14265 14277
intro 14278
mp 14262 1770 14279
intro 14280
gen 14281
mp 885 1770 14282
intro 14283
dne 14284
intro 14285
gen 14286
gen 14287
gen 14288
mp 894 14258 14289
intro 14290
= 7 355
imp 14292 89
all 14293
imp 14294 89
imp 503 505
imp 393 505
= 330 253
imp 14298 89
all 14299
imp 14300 89
imp 14301 89
imp 451 14302
imp 14303 89
imp 14304 89
imp 5583 14305
imp 14306 89
imp 14307 89
all 14308
imp 14309 89
imp 387 14310
imp 495 14311
imp 14312 89
imp 14297 14313
imp 14314 89
imp 14315 89
imp 14296 14316
imp 14317 89
imp 859 14318
imp 204 14319
imp 797 14320
imp 387 14321
imp 495 14322
= 563 691
imp 14324 89
all 14325
imp 14326 89
imp 14327 89
imp 562 14328
imp 14329 89
imp 14330 89
imp 2566 14331
imp 14332 89
imp 14333 89
all 14334
imp 14335 89
imp 499 14336
imp 1500 14337
imp 14338 89
imp 506 14339
imp 14340 89
imp 14341 89
imp 3478 14342
imp 14343 89
imp 14301 14344
imp 451 14345
imp 1394 14346
imp 499 14347
imp 1500 14348
all 14349
= 563 310
imp 14351 89
all 14352
imp 14353 89
imp 14354 89
imp 562 14355
imp 14356 89
imp 14357 89
imp 5661 14358
imp 14359 89
imp 14360 89
all 14361
imp 14362 89
imp 499 14363
imp 2494 14364
imp 14365 89
imp 506 14366
imp 14367 89
imp 14368 89
imp 6523 14369
imp 14370 89
imp 6030 14371
imp 451 14372
imp 3430 14373
imp 499 14374
imp 2494 14375
all 14376
all 14377
spec 592 17 1770
spec 14378 1 14379
spec 14350 5 14380
spec 14323 1 14381
mp 383 14382 1770
imp 797 308
imp 1394 308
all 14385
spec 835 17 1770
spec 2838 17 2839
mp 2443 14388 2841
mp 383 14389 1770
mp 499 14387 14390
spec 14386 5 14391
spec 14384 1 14392
mp 831 14393 1770
mp 308 14383 14394
mp 831 14395 1770
mp 92 14396 11352
+ 219 1
= 14398 355
imp 14399 89
all 14400
imp 14401 89
= 7 219
imp 14403 89
all 14404
imp 14405 89
= 169 7059
imp 14407 89
all 14408
imp 14409 89
+ 7059 1
= 14411 5
imp 14412 89
all 14413
imp 14414 89
imp 14415 186
imp 14410 14416
s 55
spec 11391 14418 11392
spec 14417 5871 14419
= 193 14418
spec 14245 14418 14246
= 1 219
= 219 1
= 219 193
refl 14418
law 14426
subst 14425 55 1 10349 14427
subst 14424 193 12376 12394 14428
subst 14424 12376 304 12378 14429
subst 14423 14418 304 14430 14427
subst 12375 304 14418 14431 12395
mp 14421 14422 14432
mp 14406 14420 14433
= 5948 355
imp 14435 89
all 14436
imp 14437 89
= 14398 148
imp 14439 89
all 14440
imp 14441 89
= 14411 146
imp 14443 89
all 14444
imp 14445 89
imp 5964 14415
imp 14446 14447
+ 7021 1
= 14449 17
imp 14450 89
all 14451
imp 14452 89
= 14449 5
imp 14454 89
all 14455
imp 14456 89
imp 108 14457
imp 14453 14458
all 14459
spec 125 14418 1770
spec 14460 70 14461
spec 14448 5871 14462
= 14411 4394
imp 14464 89
all 14465
imp 14466 89
imp 108 14467
imp 387 14468
imp 495 14469
= 14411 5139
imp 14471 89
all 14472
imp 14473 89
imp 108 14474
imp 387 14475
imp 1500 14476
all 14477
= 14411 148
imp 14479 89
all 14480
imp 14481 89
imp 108 14482
imp 387 14483
imp 383 14484
all 14485
all 14486
spec 852 51 1770
spec 14487 17 14488
spec 14478 1 14489
spec 14470 1 14490
mp 383 14491 1770
mp 308 14492 14394
mp 92 14493 11352
mp 14442 14463 14494
spec 5989 5871 5990
mp 11830 14496 11864
mp 14438 14495 14497
mp 14402 14434 14498
mp 14295 14397 14499
intro 14500
intro 14501
gen 14502
gen 14503
gen 14504
mp 881 14291 14505
intro 14506
+ 12450 1
= 14508 148
imp 14509 89
all 14510
imp 14511 89
= 842 12450
imp 14513 89
all 14514
imp 14515 89
= 1405 8107
imp 14517 89
all 14518
imp 14519 89
+ 8107 1
= 14521 5
imp 14522 89
all 14523
imp 14524 89
= 1405 5
imp 14526 89
all 14527
imp 14528 89
imp 14525 14529
imp 14520 14530
= 5038 17
imp 14532 89
all 14533
imp 14534 89
= 5038 5
imp 14536 89
all 14537
imp 14538 89
imp 108 14539
imp 14535 14540
all 14541
spec 125 11732 1770
spec 14542 2957 14543
spec 14531 70 14544
+ 146 51
+ 14546 1
= 14547 12450
imp 14548 89
all 14549
imp 14550 89
= 842 14546
imp 14552 89
all 14553
imp 14554 89
+ 1403 51
= 1405 14556
imp 14557 89
all 14558
imp 14559 89
+ 14556 1
= 14561 5
imp 14562 89
all 14563
imp 14564 89
imp 14565 14529
imp 14560 14566
+ 148 51
spec 14542 14568 14543
spec 14567 2957 14569
= 11732 14568
= 841 1
imp 14572 14529
spec 110 11732 1770
spec 14573 14568 14574
= 1 14546
= 14546 1
spec 12641 51 12642
= 14546 12376
refl 14568
law 14580
subst 14579 148 355 11149 14581
subst 14577 11959 11752 14578 14582
subst 14576 14568 11752 14583 14581
s 355
+ 6893 51
= 1 14586
= 14586 1
+ 6893 0
s 14589
= 14590 193
add0 355
law 14592
refl 11965
law 14594
subst 14591 11964 355 14593 14595
addS 355 0
law 14597
subst 14588 11965 14585 14596 14598
refl 11959
law 14600
subst 14587 11959 14585 14599 14601
= 841 193
refl 11732
law 14604
subst 14603 148 355 11149 14605
subst 14572 14585 11959 14602 14606
subst 14572 11959 11752 14578 14607
subst 14572 11752 14568 14584 14608
mp 14571 14575 14609
mp 14555 14570 14610
+ 146 17
+ 14612 1
= 14613 12450
imp 14614 89
all 14615
imp 14616 89
= 14547 14612
imp 14618 89
all 14619
imp 14620 89
+ 1403 112
= 14561 14622
imp 14623 89
all 14624
imp 14625 89
+ 14622 1
= 14627 5
imp 14628 89
all 14629
imp 14630 89
imp 14631 14565
imp 14626 14632
+ 5036 51
+ 14634 1
= 14635 17
imp 14636 89
all 14637
imp 14638 89
= 14635 5
imp 14640 89
all 14641
imp 14642 89
imp 108 14643
imp 14639 14644
all 14645
+ 148 5
spec 125 14568 1770
spec 14646 14647 14648
spec 14633 2957 14649
= 147 146
imp 14651 89
all 14652
imp 14653 89
+ 1403 1
= 14655 1403
imp 14656 89
all 14657
imp 14658 89
+ 1403 5
= 14561 14660
imp 14661 89
all 14662
imp 14663 89
imp 308 14664
imp 14659 14665
+ 5036 1
= 14667 5036
imp 14668 89
all 14669
imp 14670 89
+ 5036 17
+ 14672 1
+ 5036 5
= 14673 14674
imp 14675 89
all 14676
imp 14677 89
imp 108 14678
imp 14671 14679
all 14680
* 309 252
+ 14682 1
= 14683 112
imp 14684 89
all 14685
imp 14686 89
+ 14682 17
+ 14688 1
= 14689 135
imp 14690 89
all 14691
imp 14692 89
imp 108 14693
imp 14687 14694
all 14695
all 14696
spec 144 148 1770
spec 14697 148 14698
spec 14681 51 14699
spec 14666 5 14700
spec 92 148 1770
mp 14654 14701 14702
mp 387 14703 1770
mp 14621 14650 14704
= 14647 2957
= 14612 1
imp 14707 14631
spec 110 14647 1770
spec 14708 2957 14709
= 1 12450
subst 14711 2957 12773 12923 12921
+ 355 5
spec 12641 5 12642
= 14612 42
refl 14647
law 14716
subst 14715 148 355 11149 14717
subst 14707 14713 12773 14714 14718
subst 14707 12773 2957 14712 14719
mp 14706 14710 14720
mp 14617 14705 14721
mp 14551 14611 14722
mp 14516 14545 14723
= 14521 4394
imp 14725 89
all 14726
imp 14727 89
imp 121 14728
imp 3919 14729
* 748 17
+ 14731 1
= 14732 5139
imp 14733 89
all 14734
imp 14735 89
imp 108 14736
imp 3966 14737
all 14738
* 1849 17
+ 14740 1
= 14741 148
imp 14742 89
all 14743
imp 14744 89
imp 108 14745
imp 4011 14746
all 14747
all 14748
spec 157 329 1770
spec 14749 17 14750
spec 14739 5 14751
spec 14730 1 14752
mp 840 14753 1770
mp 108 14754 1770
mp 14512 14724 14755
intro 14756
intro 14757
intro 14758
gen 14759
gen 14760
gen 14761
gen 14762
mp 853 14507 14763
intro 14764
imp 783 308
all 14766
imp 833 14767
all 14768
imp 720 308
all 14770
ind 833
imp 354 721
spec 723 5 1770
spec 14773 1 14774
mp 720 14775 1770
subst 2922 1 51 14776 3040
spec 92 51 1770
subst 308 51 1 14777 14778
intro 14779
gen 14780
mp 14771 14772 14781
= 5 5128
imp 14783 89
imp 5583 14784
imp 14785 89
imp 14786 89
all 14787
imp 14788 89
imp 5524 14789
imp 4955 89
imp 4762 14791
all 14792
spec 808 17 1770
spec 14793 5 14794
spec 14790 1 14795
mp 783 14796 1770
mp 799 1770 1770
intro 14798
intro 14799
mp 801 1770 14800
intro 14801
dne 14802
subst 5110 5 798 14803 5112
spec 815 112 13992
imp 5583 308
spec 14806 1 1770
mp 797 1770 1770
intro 14808
intro 14809
mp 801 1770 14810
intro 14811
dne 14812
mp 797 14807 14813
mp 308 14805 14814
mp 945 14815 1770
subst 308 798 5 14804 14816
mp 387 1770 14817
intro 14818
gen 14819
mp 804 14797 14820
intro 14821
dne 14822
intro 14823
gen 14824
intro 14825
gen 14826
mp 14769 14782 14827
intro 14828
gen 14829
mp 836 14765 14830
intro 14831
+ 11912 1
= 14833 69
imp 14834 89
all 14835
imp 14836 89
= 304 11912
imp 14838 89
all 14839
imp 14840 89
= 14833 5
imp 14842 89
all 14843
imp 14844 89
imp 14845 308
imp 14841 14846
spec 2433 11912 2434
spec 14847 59 14848
= 51 11912
= 51 1
imp 14851 308
spec 110 51 1770
spec 14852 11912 14853
= 1 11912
refl 11912
law 14856
subst 14855 11912 51 11927 14857
mp 14850 14854 14858
mp 14841 14849 14859
= 14833 148
imp 14861 89
all 14862
imp 14863 89
imp 308 14864
imp 499 14865
= 9333 4394
imp 14867 89
all 14868
imp 14869 89
imp 108 14870
imp 945 14871
all 14872
spec 9348 5 9349
spec 14873 51 14874
spec 14866 1 14875
mp 387 14876 1770
mp 308 14877 1770
mp 14837 14860 14878
intro 14879
intro 14880
gen 14881
gen 14882
mp 817 14832 14883
intro 14884
imp 5589 89
= 112 3873
imp 14887 89
imp 5627 14888
imp 14889 89
imp 14890 89
all 14891
imp 14892 89
s 12984
= 7 14894
imp 14895 89
all 14896
imp 14897 89
* 1 14894
+ 14899 5
= 112 14900
imp 14901 89
all 14902
imp 14903 89
imp 14904 89
imp 14898 14905
imp 14906 89
imp 14907 89
all 14908
imp 6990 89
all 14910
imp 14911 89
all 14912
spec 746 5 1770
spec 14913 1 14914
spec 744 112 14915
= 127 4991
imp 14917 89
imp 5740 14918
imp 14919 89
imp 14920 89
all 14921
imp 14922 89
spec 14921 1 1770
= 127 225
imp 14925 89
all 14926
imp 14927 89
imp 14928 89
imp 223 14929
imp 14930 89
= 395 244
imp 14932 89
all 14933
imp 14934 89
imp 14935 89
imp 242 14936
imp 14937 89
= 395 519
imp 14939 89
all 14940
imp 14941 89
imp 14942 89
imp 518 14943
imp 14944 89
imp 14938 14945
imp 1445 14946
all 14947
all 14948
= 169 1450
imp 14950 89
all 14951
imp 14952 89
+ 1455 17
= 127 14954
imp 14955 89
all 14956
imp 14957 89
imp 14958 89
imp 14953 14959
imp 14960 89
imp 14961 89
imp 14949 14962
imp 14963 89
imp 14964 89
imp 14931 14965
imp 14966 89
imp 14967 89
all 14968
imp 14969 89
spec 5625 17 1770
= 217 7059
imp 14972 89
all 14973
imp 14974 89
+ 7064 51
= 112 14976
imp 14977 89
all 14978
imp 14979 89
imp 14980 89
imp 14975 14981
imp 14982 89
* 256 127
s 14984
= 403 14985
imp 14986 89
all 14987
imp 14988 89
* 1 14985
+ 14990 401
= 252 14991
imp 14992 89
all 14993
imp 14994 89
imp 14995 89
imp 14989 14996
imp 14997 89
imp 1208 14998
imp 510 14999
all 15000
all 15001
imp 15002 14908
imp 15003 89
imp 15004 89
imp 14983 15005
imp 15006 89
spec 14968 5 1770
mp 14983 1770 1770
= 330 1945
imp 15010 89
all 15011
imp 15012 89
* 1264 252
s 15014
= 514 15015
imp 15016 89
all 15017
imp 15018 89
* 1 15015
+ 15020 512
= 395 15021
imp 15022 89
all 15023
imp 15024 89
imp 15025 89
imp 15019 15026
imp 15027 89
imp 7807 15028
imp 15013 15029
* 256 395
s 15031
= 1512 15032
imp 15033 89
all 15034
imp 15035 89
* 1 15032
+ 15037 1510
= 309 15038
imp 15039 89
all 15040
imp 15041 89
imp 15042 89
imp 15036 15043
imp 15044 89
imp 1084 15045
imp 3924 15046
all 15047
spec 15048 5 1770
spec 15030 1 15049
= 2576 1849
imp 15051 89
all 15052
imp 15053 89
imp 8039 1765
imp 8299 15055
spec 8510 395 8511
spec 15056 748 15057
mp 510 15058 1770
spec 102 395 1770
mp 15054 15059 15060
mp 4959 15050 15061
mp 1208 15062 1770
intro 15063
intro 15064
gen 15065
gen 15066
mp 15002 1770 15067
mp 14907 15068 1770
intro 15069
mp 15004 15009 15070
intro 15071
mp 15007 15008 15072
intro 15073
mp 14970 14971 15074
intro 15075
mp 5627 1770 15076
* 4963 17
s 15078
= 693 15079
imp 15080 89
all 15081
imp 15082 89
* 1 15079
+ 15084 691
= 112 15085
imp 15086 89
all 15087
imp 15088 89
imp 15089 89
imp 15083 15090
imp 15091 89
= 563 15079
imp 15093 89
all 15094
imp 15095 89
+ 15084 127
= 112 15097
imp 15098 89
all 15099
imp 15100 89
imp 15101 89
imp 15096 15102
imp 15103 89
* 3888 112
s 15105
= 1557 15106
imp 15107 89
all 15108
imp 15109 89
* 1 15106
+ 15111 252
= 127 15112
imp 15113 89
all 15114
imp 15115 89
imp 15116 89
imp 15110 15117
imp 15118 89
= 7 15106
imp 15120 89
all 15121
imp 15122 89
+ 15111 5
= 127 15124
imp 15125 89
all 15126
imp 15127 89
imp 15128 89
imp 15123 15129
imp 15130 89
imp 15131 5751
imp 15119 15132
* 3931 127
s 15134
= 169 15135
imp 15136 89
all 15137
imp 15138 89
* 1 15135
+ 15140 17
= 252 15141
imp 15142 89
all 15143
imp 15144 89
imp 15145 89
imp 15139 15146
imp 15147 89
= 7 15135
imp 15149 89
all 15150
imp 15151 89
+ 15140 5
= 252 15153
imp 15154 89
all 15155
imp 15156 89
imp 15157 89
imp 15152 15158
imp 15159 89
imp 15160 104
imp 15148 15161
all 15162
imp 7807 104
imp 7795 15164
all 15165
all 15166
= 309 664
imp 15168 89
all 15169
imp 15170 89
imp 15171 89
imp 662 15172
imp 15173 89
= 309 676
imp 15175 89
all 15176
imp 15177 89
imp 15178 89
imp 675 15179
imp 15180 89
imp 15181 104
imp 15174 15182
all 15183
all 15184
all 15185
spec 689 17 1770
spec 15186 5 15187
spec 15167 420 15188
spec 15163 112 15189
spec 15133 3873 15190
mp 15104 15191 1770
= 1557 531
imp 15193 89
all 15194
imp 15195 89
= 1807 748
imp 15197 89
all 15198
imp 15199 89
* 748 112
s 15201
= 7 15202
imp 15203 89
all 15204
imp 15205 89
* 1 15202
+ 15207 5
= 127 15208
imp 15209 89
all 15210
imp 15211 89
imp 15212 89
imp 15206 15213
imp 15214 89
= 312 15106
imp 15216 89
all 15217
imp 15218 89
+ 15111 310
= 127 15220
imp 15221 89
all 15222
imp 15223 89
imp 15224 89
imp 15219 15225
imp 15226 89
imp 15215 15227
imp 15200 15228
imp 4959 14999
all 15230
spec 15231 127 1770
spec 15229 1 15232
spec 92 420 1770
mp 15196 15233 15234
mp 14907 15235 1770
mp 15092 15192 15236
mp 14887 15077 15237
intro 15238
mp 14890 14924 15239
intro 15240
mp 14923 1770 15241
intro 15242
gen 15243
mp 14909 14916 15244
intro 15245
dne 15246
intro 15247
mp 771 1770 1770
intro 15249
intro 15250
mp 773 1770 15251
intro 15252
dne 15253
mp 771 15248 15254
intro 15255
mp 755 1770 1770
intro 15257
intro 15258
mp 773 1770 15259
intro 15260
dne 15261
mp 755 15256 15262
intro 15263
mp 774 1770 1770
intro 15265
intro 15266
mp 776 1770 15267
intro 15268
dne 15269
mp 774 15264 15270
intro 15271
mp 776 1770 7697
intro 15273
dne 15274
mp 232 15272 15275
intro 15276
mp 777 15277 1770
mp 14893 1770 15278
intro 15279
gen 15280
mp 779 1770 15281
intro 15282
dne 15283
mp 14886 1770 15284
intro 15285
gen 15286
mp 782 1770 15287
intro 15288
dne 15289
intro 15290
gen 15291
gen 15292
gen 15293
mp 809 14885 15294
intro 15295
imp 651 89
all 15297
+ 1032 5
= 15299 17
imp 15300 89
all 15301
imp 15302 89
imp 15303 89
imp 675 15304
imp 15305 89
imp 15306 89
all 15307
imp 15308 89
* 193 5
spec 735 15310 1770
spec 15309 17 15311
imp 683 89
all 15313
imp 15314 89
spec 15313 1 1770
= 15299 252
imp 15317 89
all 15318
imp 15319 89
imp 15320 89
imp 675 15321
imp 15322 89
imp 15323 683
* 958 1
+ 15325 5
= 15326 395
imp 15327 89
all 15328
imp 15329 89
imp 15330 89
imp 6858 15331
imp 15332 89
imp 15333 6867
all 15334
= 644 309
imp 15336 89
all 15337
imp 15338 89
imp 15339 89
imp 242 15340
imp 15341 89
= 309 244
imp 15343 89
all 15344
imp 15345 89
imp 15346 89
imp 242 15347
imp 15348 89
imp 15342 15349
all 15350
all 15351
spec 740 112 1770
spec 15352 17 15353
spec 15335 5 15354
spec 15324 1 15355
mp 651 15356 1770
mp 251 15316 15357
intro 15358
mp 15315 1770 15359
intro 15360
gen 15361
mp 15298 15312 15362
intro 15363
dne 15364
gen 15365
gen 15366
gen 15367
mp 747 15296 15368
intro 15369
mp 242 1770 1770
intro 15371
intro 15372
mp 650 1770 15373
intro 15374
dne 15375
mp 242 1770 15376
mp 648 1770 1770
intro 15378
intro 15379
mp 650 1770 15380
intro 15381
dne 15382
spec 666 1 1770
= 252 1
+ 9218 17
= 15386 42
= 1032 663
spec 66 238 1770
spec 15388 1 15389
refl 644
law 15391
subst 15387 643 243 15390 15392
= 1 15386
subst 15394 644 127 1770 15392
subst 15385 644 244 15393 15395
mp 245 15384 15396
intro 15397
mp 668 1770 15398
intro 15399
gen 15400
mp 647 15383 15401
intro 15402
dne 15403
mp 248 15377 15404
intro 15405
intro 15406
gen 15407
gen 15408
gen 15409
gen 15410
mp 741 15370 15411
intro 15412
= 629 168
imp 15414 89
all 15415
imp 15416 89
imp 15417 89
imp 628 15418
imp 15419 89
imp 15420 89
all 15421
imp 15422 89
imp 734 15423
all 15424
= 7 168
imp 15426 89
all 15427
imp 15428 89
+ 13116 5
= 15430 0
imp 15431 89
all 15432
imp 15433 89
imp 15434 89
imp 15429 15435
imp 15436 89
imp 15437 89
all 15438
imp 15439 89
ind 734
+ 58 0
= 15442 0
imp 15443 89
all 15444
imp 15445 89
imp 15446 89
imp 483 15447
imp 15448 89
spec 15438 0 1770
* 193 0
+ 15451 0
= 15452 0
spec 15444 0 1770
* 6 0
+ 15455 0
= 15456 1
mul0 193
law 15458
add0 15451
law 15460
subst 15457 15451 0 15459 15461
mp 15453 15454 15462
intro 15463
mp 15446 13940 15464
intro 15465
mp 15449 15450 15466
intro 15467
mp 15440 15441 15468
+ 600 5
= 15470 329
imp 15471 89
all 15472
imp 15473 89
imp 15474 89
imp 11413 15475
imp 15476 89
imp 15477 89
all 15478
imp 15479 89
mp 728 1770 1770
intro 15481
intro 15482
mp 730 1770 15483
intro 15484
dne 15485
+ 12523 5
= 15487 420
imp 15488 89
all 15489
imp 15490 89
imp 15491 89
imp 11500 15492
imp 15493 89
imp 15494 89
all 15495
imp 15496 89
= 6 329
imp 15498 89
= 7098 420
imp 15500 89
all 15501
imp 15502 89
+ 600 168
= 15504 329
imp 15505 89
all 15506
imp 15507 89
imp 15508 89
imp 15503 15509
imp 15510 89
spec 15495 6 1770
imp 12346 89
= 1265 5
imp 15514 89
all 15515
imp 15516 89
imp 15513 15517
imp 1765 15518
spec 210 6 1770
spec 15519 329 15520
mp 8463 15521 1770
mp 15499 15522 1770
mp 15503 1770 15523
+ 616 6
= 15525 168
spec 15506 1 1770
+ 421 168
= 15528 1
s 629
+ 421 17
s 15531
= 15532 193
refl 15530
law 15534
subst 15533 629 17 1770 15535
addS 616 5
law 15537
subst 15529 15530 168 15536 15538
mp 15526 15527 15539
intro 15540
mp 15508 15524 15541
intro 15542
mp 15511 15512 15543
intro 15544
mp 15497 1770 15545
intro 15546
+ 600 0
= 15548 329
imp 15549 89
all 15550
imp 15551 89
imp 15552 89
imp 9322 15553
imp 15554 89
spec 15495 0 1770
spec 483 112 1770
mp 9322 1770 15557
* 329 193
+ 15559 0
= 15560 168
spec 15550 193 1770
* 420 6
+ 15563 0
= 15564 1
+ 616 329
+ 421 420
= 15567 1
+ 64 1
+ 64 168
= 15569 15570
= 1 420
subst 13997 6 329 1770 3365
refl 329
law 15574
subst 15572 329 6 15573 15575
+ 58 6
refl 15577
law 15578
subst 15571 6 329 15576 15579
subst 15568 15525 168 15539 15580
mulS 329 1
law 15582
add0 15559
law 15584
subst 15565 15559 15566 15583 15585
subst 15565 15566 168 15581 15586
mp 15561 15562 15587
intro 15588
mp 15552 15558 15589
intro 15590
mp 15555 15556 15591
intro 15592
mp 15497 1770 15593
intro 15594
mp 15499 15547 15595
intro 15596
dne 15597
mp 15497 1770 15598
intro 15599
gen 15600
mp 727 15486 15601
intro 15602
dne 15603
intro 15604
mp 628 1770 1770
intro 15606
intro 15607
mp 730 1770 15608
intro 15609
dne 15610
mp 628 15605 15611
mp 15480 1770 15612
intro 15613
gen 15614
mp 733 1770 15615
intro 15616
dne 15617
intro 15618
gen 15619
mp 15425 15469 15620
gen 15621
mp 736 15413 15622
intro 15623
= 5 51
= 17 51
= 563 7059
imp 15627 89
all 15628
imp 15629 89
+ 7064 127
= 112 15631
imp 15632 89
all 15633
imp 15634 89
imp 15635 89
imp 15630 15636
imp 15637 89
= 112 1
imp 7072 15639
imp 15638 15640
= 169 7021
imp 15642 89
all 15643
imp 15644 89
+ 7026 17
= 127 15646
imp 15647 89
all 15648
imp 15649 89
imp 15650 89
imp 15645 15651
imp 15652 89
= 7 7021
imp 15654 89
all 15655
imp 15656 89
+ 7026 5
= 127 15658
imp 15659 89
all 15660
imp 15661 89
imp 15662 89
imp 15657 15663
imp 15664 89
imp 15665 104
imp 15653 15666
all 15667
= 395 664
imp 15669 89
all 15670
imp 15671 89
imp 15672 89
imp 662 15673
imp 15674 89
= 395 676
imp 15676 89
all 15677
imp 15678 89
imp 15679 89
imp 675 15680
imp 15681 89
imp 15682 104
imp 15675 15683
all 15684
all 15685
all 15686
spec 689 5 1770
spec 15687 1 15688
spec 687 0 15689
spec 15668 17 15690
spec 15641 51 15691
mp 342 15692 1770
mp 232 15693 1770
intro 15694
mp 342 1770 1770
intro 15696
intro 15697
mp 710 1770 15698
intro 15699
dne 15700
mp 342 15695 15701
intro 15702
mp 709 1770 1770
intro 15704
intro 15705
mp 710 1770 15706
intro 15707
dne 15708
mp 709 15703 15709
intro 15710
mp 711 1770 1770
intro 15712
intro 15713
mp 713 1770 15714
intro 15715
dne 15716
mp 711 15711 15717
intro 15718
mp 713 1770 7697
intro 15720
dne 15721
mp 232 15719 15722
intro 15723
mp 714 15724 1770
mp 15626 1770 15725
intro 15726
gen 15727
mp 716 1770 15728
intro 15729
dne 15730
mp 15625 1770 15731
intro 15732
gen 15733
mp 719 1770 15734
intro 15735
dne 15736
intro 15737
gen 15738
gen 15739
mp 724 15624 15740
intro 15741
+ 1032 17
= 15743 252
imp 15744 89
all 15745
imp 15746 89
imp 15747 89
imp 662 15748
imp 15749 89
+ 9375 112
= 15751 395
imp 15752 89
all 15753
imp 15754 89
imp 15755 89
imp 9199 15756
imp 15757 89
= 7 8567
imp 15759 89
all 15760
imp 15761 89
+ 9375 5
= 15763 395
imp 15764 89
all 15765
imp 15766 89
imp 15767 89
imp 15762 15768
imp 15769 89
imp 15770 3348
imp 15758 15771
+ 9387 17
= 15773 309
imp 15774 89
all 15775
imp 15776 89
imp 15777 89
imp 8602 15778
imp 15779 89
= 7 8598
imp 15781 89
all 15782
imp 15783 89
+ 9387 5
= 15785 309
imp 15786 89
all 15787
imp 15788 89
imp 15789 89
imp 15784 15790
imp 15791 89
imp 15792 104
imp 15780 15793
all 15794
= 617 400
imp 15796 89
all 15797
imp 15798 89
imp 15799 89
imp 615 15800
imp 15801 89
= 629 400
imp 15803 89
all 15804
imp 15805 89
imp 15806 89
imp 628 15807
imp 15808 89
imp 15809 104
imp 15802 15810
all 15811
all 15812
spec 641 127 1770
spec 15813 237 15814
spec 15795 5 15815
spec 15772 1 15816
+ 8572 5
= 395 15818
imp 15819 89
all 15820
imp 15821 89
imp 15822 89
imp 15762 15823
imp 15824 89
imp 15825 15770
+ 9409 5
= 15827 309
imp 15828 89
all 15829
imp 15830 89
imp 15831 89
imp 1075 15832
imp 15833 89
imp 1084 15834
all 15835
= 400 244
imp 15837 89
all 15838
imp 15839 89
imp 15840 89
imp 242 15841
imp 15842 89
= 644 400
imp 15844 89
all 15845
imp 15846 89
imp 15847 89
imp 242 15848
imp 15849 89
imp 15843 15850
all 15851
all 15852
spec 655 127 1770
spec 15853 112 15854
spec 15836 17 15855
spec 15826 5 15856
mp 671 15857 1770
mp 15750 15817 15858
spec 15826 1 15856
mp 683 15860 1770
mp 15323 15859 15861
intro 15862
intro 15863
gen 15864
gen 15865
gen 15866
gen 15867
gen 15868
mp 690 15742 15869
intro 15870
mp 250 1770 15373
intro 15872
dne 15873
mp 242 1770 15874
spec 15745 1 1770
= 15386 1
subst 15877 244 127 9140 15393
mp 645 15876 15878
intro 15879
mp 15747 1770 15880
intro 15881
gen 15882
mp 247 9130 15883
intro 15884
dne 15885
mp 648 15875 15886
intro 15887
intro 15888
gen 15889
gen 15890
gen 15891
gen 15892
mp 656 15871 15893
intro 15894
imp 602 89
all 15896
= 598 15531
= 9751 5223
= 127 112
imp 15899 15900
= 5202 13
= 252 5
imp 15902 15903
all 15904
spec 46 112 1770
spec 15905 17 15906
spec 15901 421 15907
+ 12984 127
= 15909 1
= 395 1
+ 12523 112
+ 12984 112
= 15912 15913
= 330 531
imp 15915 89
all 15916
imp 15917 89
= 563 748
imp 15919 89
all 15920
imp 15921 89
+ 532 112
= 15923 395
+ 12523 127
= 15925 395
imp 15926 204
imp 15924 15927
imp 15922 15928
= 1557 1849
imp 15930 89
all 15931
imp 15932 89
+ 1449 127
= 15934 309
* 748 1
+ 15936 252
= 15937 309
imp 15938 204
imp 15935 15939
imp 15933 15940
all 15941
= 1807 1945
imp 15943 89
all 15944
imp 15945 89
+ 1850 252
= 15947 400
* 1849 1
+ 15949 17
= 15950 400
imp 15951 204
imp 15948 15952
imp 15946 15953
all 15954
all 15955
= 563 3920
imp 15957 89
all 15958
imp 15959 89
+ 1946 112
= 15961 511
* 1945 1
+ 15963 17
= 15964 511
imp 15965 204
imp 15962 15966
imp 15960 15967
all 15968
all 15969
all 15970
= 598 1509
= 601 1509
imp 15973 204
imp 15972 15974
imp 597 15975
all 15976
all 15977
all 15978
all 15979
spec 610 252 1770
spec 15980 127 15981
spec 15971 17 15982
spec 15956 112 15983
spec 15942 1 15984
spec 15929 5 15985
mp 15918 15986 1770
mp 602 15987 1770
mp 599 15988 1770
mp 108 3412 15989
= 1557 748
imp 15991 89
all 15992
imp 15993 89
= 15909 395
= 15912 395
imp 15996 451
imp 15995 15997
imp 15994 15998
= 1807 1849
imp 16000 89
all 16001
imp 16002 89
+ 1449 252
= 16004 309
+ 15936 127
= 16006 309
imp 16007 204
imp 16005 16008
imp 16003 16009
all 16010
= 2012 1945
imp 16012 89
all 16013
imp 16014 89
+ 1850 395
= 16016 400
imp 16017 15952
imp 16015 16018
all 16019
all 16020
spec 15971 112 15982
spec 16021 17 16022
spec 16011 5 16023
spec 15999 1 16024
mp 597 16025 1770
mp 599 16026 1770
mp 602 16027 1770
mp 204 15990 16028
subst 5110 5 1 16029 5112
subst 2922 1 5 16030 3040
refl 15531
law 16032
subst 15914 5 1 16031 16033
= 1 15923
refl 601
law 16036
subst 16035 601 252 1770 16037
subst 15911 601 15531 16034 16038
subst 15910 252 15531 16039 1770
mp 15898 15908 16040
mp 5750 1770 16041
intro 16042
gen 16043
mp 15897 1770 16044
intro 16045
dne 16046
mp 37 1770 16047
intro 16048
gen 16049
mp 620 1770 16050
intro 16051
dne 16052
intro 16053
mp 633 1770 1770
intro 16055
intro 16056
mp 635 1770 16057
intro 16058
dne 16059
mp 633 16054 16060
intro 16061
mp 635 1770 15608
intro 16063
dne 16064
mp 628 16062 16065
intro 16066
mp 636 16067 1770
intro 16068
mp 621 1770 1770
intro 16070
intro 16071
mp 623 1770 16072
intro 16073
dne 16074
mp 621 16069 16075
intro 16076
mp 615 1770 1770
intro 16078
intro 16079
mp 623 1770 16080
intro 16081
dne 16082
mp 615 16077 16083
intro 16084
mp 624 16085 1770
intro 16086
intro 16087
gen 16088
gen 16089
gen 16090
gen 16091
mp 642 15895 16092
intro 16093
s 15909
+ 16095 1
= 16096 15909
imp 16097 89
all 16098
imp 16099 89
spec 181 598 1770
+ 15923 1
= 16102 15909
imp 16103 89
all 16104
imp 16105 89
= 16096 15923
imp 16107 89
all 16108
imp 16109 89
+ 15201 252
s 16111
+ 16112 1
+ 14731 127
= 16113 16114
imp 16115 89
all 16116
imp 16117 89
+ 16114 1
= 16119 5
imp 16120 89
all 16121
imp 16122 89
= 16113 5
imp 16124 89
all 16125
imp 16126 89
imp 16123 16127
imp 16118 16128
* 1849 127
+ 16130 395
s 16131
+ 16132 1
= 16133 17
imp 16134 89
all 16135
imp 16136 89
= 16133 5
imp 16138 89
all 16139
imp 16140 89
imp 108 16141
imp 16137 16142
all 16143
s 598
spec 125 16145 1770
spec 16144 601 16146
spec 16129 598 16147
+ 12984 531
+ 16149 1
= 16150 15923
imp 16151 89
all 16152
imp 16153 89
= 16096 16149
imp 16155 89
all 16156
imp 16157 89
+ 15201 748
= 16113 16159
imp 16160 89
all 16161
imp 16162 89
+ 16159 1
= 16164 5
imp 16165 89
all 16166
imp 16167 89
imp 16168 16127
imp 16163 16169
spec 16144 15567 16146
spec 16170 601 16171
+ 12984 420
+ 16173 1
= 16174 16149
imp 16175 89
all 16176
imp 16177 89
= 16096 16173
imp 16179 89
all 16180
imp 16181 89
+ 15201 531
= 16113 16183
imp 16184 89
all 16185
imp 16186 89
+ 16183 1
= 16188 5
imp 16189 89
all 16190
imp 16191 89
imp 16192 16127
imp 16187 16193
+ 421 329
spec 16144 16195 16146
spec 16194 15567 16196
= 16145 16195
= 16095 1
imp 16199 16127
spec 110 16145 1770
spec 16200 16195 16201
= 1 16173
addS 421 112
law 16204
refl 16195
law 16206
subst 16203 16195 16145 16205 16207
mp 16198 16202 16208
mp 16182 16197 16209
+ 12984 1
= 16211 12984
imp 16212 89
all 16213
imp 16214 89
+ 15201 1
= 16216 15201
imp 16217 89
all 16218
imp 16219 89
+ 15201 5
= 16188 16221
imp 16222 89
all 16223
imp 16224 89
imp 2237 16225
imp 16220 16226
+ 16130 1
= 16228 16130
imp 16229 89
all 16230
imp 16231 89
+ 16130 17
+ 16233 1
+ 16130 5
= 16234 16235
imp 16236 89
all 16237
imp 16238 89
imp 108 16239
imp 16232 16240
all 16241
+ 7558 1
= 16243 112
imp 16244 89
all 16245
imp 16246 89
+ 7558 17
+ 16248 1
= 16249 135
imp 16250 89
all 16251
imp 16252 89
imp 108 16253
imp 16247 16254
all 16255
all 16256
spec 144 421 1770
spec 16257 421 16258
spec 16242 329 16259
spec 16227 420 16260
spec 92 421 1770
mp 16215 16261 16262
mp 597 16263 1770
mp 16178 16210 16264
mp 16158 16172 16265
+ 532 1
= 16267 15923
imp 16268 89
all 16269
imp 16270 89
= 16150 532
imp 16272 89
all 16273
imp 16274 89
= 16164 14731
imp 16276 89
all 16277
imp 16278 89
= 14732 5
imp 16280 89
all 16281
imp 16282 89
imp 16283 16168
imp 16279 16284
+ 16130 1849
+ 16286 1
= 16287 17
imp 16288 89
all 16289
imp 16290 89
= 16287 5
imp 16292 89
all 16293
imp 16294 89
imp 108 16295
imp 16291 16296
all 16297
spec 125 15567 1770
spec 16298 600 16299
spec 16285 601 16300
* 531 168
+ 16302 1
= 16303 532
imp 16304 89
all 16305
imp 16306 89
= 16150 16302
imp 16308 89
all 16309
imp 16310 89
* 748 329
= 16164 16312
imp 16313 89
all 16314
imp 16315 89
+ 16312 1
= 16317 5
imp 16318 89
all 16319
imp 16320 89
imp 16321 16168
imp 16316 16322
spec 16298 15563 16299
spec 16323 600 16324
= 15567 15563
= 16149 1
imp 16327 16168
spec 110 15567 1770
spec 16328 15563 16329
= 1 16302
mulS 420 5
law 16332
refl 15563
law 16334
subst 16331 15563 15567 16333 16335
mp 16326 16330 16336
mp 16311 16325 16337
= 16317 1449
imp 16339 89
all 16340
imp 16341 89
imp 1765 16342
imp 15200 16343
= 2012 1849
imp 16345 89
all 16346
imp 16347 89
= 14741 1850
imp 16349 89
all 16350
imp 16351 89
imp 108 16352
imp 16348 16353
all 16354
= 2053 112
imp 16356 89
all 16357
imp 16358 89
* 1945 17
+ 16360 1
= 16361 148
imp 16362 89
all 16363
imp 16364 89
imp 108 16365
imp 16359 16366
all 16367
all 16368
spec 157 420 1770
spec 16369 420 16370
spec 16355 6 16371
spec 16344 1 16372
mp 15196 16373 15234
mp 186 16374 1770
mp 16307 16338 16375
mp 16275 16301 16376
= 601 601
spec 16269 17 1770
mp 16378 16379 16037
intro 16380
mp 16271 16377 16381
mp 16154 16266 16382
mp 16110 16148 16383
= 601 598
= 15923 1
imp 16386 16123
spec 110 601 1770
spec 16387 598 16388
= 1 15909
refl 598
law 16391
subst 16390 598 252 1770 16392
subst 16386 252 598 16393 1770
mp 16385 16389 16394
mp 16106 16384 16395
mp 16100 16101 16396
intro 16397
imp 204 89
spec 486 1 1770
spec 485 5 16400
mp 16399 16401 1770
mp 186 16398 16402
intro 16403
dne 16404
intro 16405
intro 16406
intro 16407
gen 16408
gen 16409
gen 16410
gen 16411
gen 16412
gen 16413
mp 611 16094 16414
intro 16415
imp 2321 1253
imp 1500 16417
spec 6145 112 6146
spec 16418 51 16419
mp 495 16420 1770
mp 503 16421 1770
mp 1653 6140 16422
intro 16423
dne 16424
intro 16425
mp 504 1770 16426
= 113 0
imp 16428 89
all 16429
imp 16430 89
imp 1117 308
imp 945 16432
spec 2433 17 2434
spec 16433 0 16434
mp 499 16435 1770
imp 15639 1117
spec 110 17 1770
spec 16437 0 16438
mp 505 16439 1770
mp 16431 16436 16440
mp 1302 2430 16441
intro 16442
dne 16443
intro 16444
mp 506 1770 16445
spec 574 1 1770
mp 456 8528 1770
intro 16448
mp 459 6773 16449
intro 16450
mp 462 16447 16451
intro 16452
intro 16453
intro 16454
mp 578 16446 16455
intro 16456
mp 581 16427 16457
intro 16458
intro 16459
intro 16460
intro 16461
intro 16462
intro 16463
gen 16464
gen 16465
gen 16466
gen 16467
mp 593 16416 16468
intro 16469
mp 186 1770 16402
intro 16471
dne 16472
intro 16473
gen 16474
gen 16475
mp 491 16470 16476
intro 16477
imp 2922 89
spec 209 5 11618
imp 912 451
spec 206 5 1770
spec 16481 1 16482
mp 200 16483 1770
mp 204 16480 16484
spec 14127 1 14128
subst 2922 1 5 1770 3040
mp 104 16486 16487
mp 108 1770 16488
intro 16489
mp 16479 16485 16490
intro 16491
gen 16492
gen 16493
mp 487 16478 16494
intro 16495
imp 97 483
spec 175 0 1770
spec 16497 1 16498
mp 97 16499 3062
gen 16500
mp 484 16496 16501
intro 16502
mp 470 1770 1770
intro 16504
intro 16505
mp 472 1770 16506
intro 16507
dne 16508
mp 467 1770 1770
intro 16510
intro 16511
mp 469 16509 16512
intro 16513
dne 16514
mp 383 16515 1770
mp 387 16516 1770
intro 16517
intro 16518
intro 16519
gen 16520
gen 16521
gen 16522
mp 479 16503 16523
intro 16524
imp 709 276
imp 16526 89
imp 16527 89
imp 232 16528
imp 16529 89
imp 16530 89
all 16531
imp 16532 89
imp 16533 89
all 16534
imp 16535 89
= 7 7058
imp 16537 89
all 16538
imp 16539 89
imp 16540 89
imp 308 16541
imp 16542 89
imp 16543 89
imp 16536 16544
imp 16545 89
spec 366 51 1770
spec 287 5 1770
mp 16536 1770 16548
= 1 7058
refl 218
law 16551
subst 16550 218 5 11208 16552
subst 186 5 218 16553 1770
mp 16540 8418 16554
intro 16555
mp 16543 16549 16556
intro 16557
mp 16546 16547 16558
intro 16559
intro 16560
intro 16561
mp 370 3391 16562
intro 16563
mp 373 6139 16564
intro 16565
intro 16566
gen 16567
gen 16568
mp 379 16525 16569
intro 16570
= 51 225
imp 16572 89
all 16573
imp 16574 89
imp 16575 89
imp 223 16576
imp 16577 89
= 51 244
imp 16579 89
all 16580
imp 16581 89
imp 16582 89
imp 242 16583
imp 16584 89
s 452
+ 16586 1
= 16587 258
imp 16588 89
all 16589
imp 16590 89
+ 263 452
= 51 16592
imp 16593 89
all 16594
imp 16595 89
imp 16596 89
imp 16591 16597
imp 16598 89
imp 16585 16599
imp 236 16600
all 16601
all 16602
imp 16578 89
imp 16603 16604
imp 16605 89
imp 16606 89
imp 16578 16607
imp 16608 89
imp 16609 89
all 16610
imp 16611 89
spec 285 51 1770
s 11912
= 217 16614
imp 16615 89
all 16616
imp 16617 89
* 1 16614
+ 16619 51
= 51 16620
imp 16621 89
all 16622
imp 16623 89
imp 16624 89
imp 16618 16625
imp 16626 89
* 168 51
s 16628
= 7 16629
imp 16630 89
all 16631
imp 16632 89
* 1 16629
+ 16634 5
= 51 16635
imp 16636 89
all 16637
imp 16638 89
imp 16639 89
imp 16633 16640
imp 16641 89
+ 14585 1
* 256 51
s 16644
= 16643 16645
imp 16646 89
all 16647
imp 16648 89
* 1 16645
+ 16650 355
= 51 16651
imp 16652 89
all 16653
imp 16654 89
imp 16655 89
imp 16649 16656
imp 16657 89
imp 16642 16658
imp 236 16659
all 16660
all 16661
imp 16627 89
imp 16662 16663
imp 16664 89
imp 16665 89
imp 16627 16666
imp 16667 89
spec 16610 51 1770
+ 216 0
= 16670 16614
spec 16616 0 1770
= 16670 1
+ 51 51
= 1 16614
= 16614 1
= 1 16674
= 16674 1
+ 51 0
s 16679
= 16680 193
add0 51
law 16682
refl 16680
law 16684
subst 16681 16679 51 16683 16685
addS 51 0
law 16687
subst 16678 16680 216 16686 16688
refl 16674
law 16690
subst 16677 16674 216 16689 16691
= 16614 193
refl 16614
law 16694
subst 16693 11912 51 11927 16695
subst 16676 216 16674 16692 16696
subst 16675 16614 16674 16697 16695
+ 16674 0
add0 16674
law 16700
= 16670 12381
refl 16670
law 16703
subst 16702 216 16674 16692 16704
subst 16673 16699 16674 16701 16705
subst 16673 16674 16614 16698 16706
mp 16671 16672 16707
intro 16708
mp 16618 1770 16709
* 0 16614
+ 16711 51
= 51 16712
spec 16622 0 1770
= 1 16712
= 16712 1
+ 0 51
spec 3 51 1770
= 16712 12376
= 16711 1
* 0 16674
spec 49 16674 1770
= 16711 48
refl 16711
law 16724
subst 16723 16614 16674 16697 16725
subst 16720 16721 0 16722 16726
refl 16712
law 16728
subst 16719 16711 0 16727 16729
subst 16716 16717 51 16718 16730
subst 16715 16712 51 16731 16729
mp 16713 16714 16732
intro 16733
mp 16624 16710 16734
intro 16735
mp 16627 1770 16736
mp 16662 1770 8523
mp 16627 16738 16736
intro 16739
mp 16665 16737 16740
intro 16741
mp 16668 16669 16742
intro 16743
mp 16612 16613 16744
intro 16745
gen 16746
mp 288 16571 16747
intro 16748
spec 8510 1 8511
spec 11390 5 16750
spec 7381 1 7382
mp 108 16752 1770
mp 187 16753 1770
mp 186 16751 16754
mp 204 16755 1770
mp 8500 8501 16756
intro 16757
dne 16758
intro 16759
intro 16760
gen 16761
gen 16762
mp 215 16749 16763
intro 16764
spec 838 1 1770
+ 420 5
= 16767 1
= 1 133
refl 135
law 16770
subst 16769 135 17 1770 16771
subst 2299 17 135 16772 2316
= 16767 128
+ 51 5223
+ 112 193
+ 127 6
= 1 16777
= 16777 1
+ 127 9963
= 16780 1
+ 51 5276
= 16782 304
spec 10193 1 10194
refl 5255
law 16785
subst 16783 113 5223 16784 16786
+ 127 304
+ 51 128
= 16788 16789
spec 10205 51 10206
spec 16790 1 16791
subst 16781 5255 16775 16787 16792
= 16777 128
refl 16776
law 16795
subst 16794 193 304 12395 16796
subst 16779 5254 16775 16793 16797
subst 16778 16776 16775 16798 16796
+ 5196 1
+ 5252 5
= 16801 1
+ 5252 1
= 16803 16789
spec 11787 112 11788
spec 16804 1 16805
subst 16802 5255 16775 16787 16806
= 16767 13
refl 330
law 16809
subst 16808 329 5196 10795 16810
subst 16768 16800 16775 16807 16811
subst 16768 16775 16776 16799 16812
subst 16774 193 5 6051 16813
subst 16768 135 17 16773 16814
mp 1579 16766 16815
intro 16816
mp 840 1770 16817
intro 16818
gen 16819
mp 196 6023 16820
intro 16821
dne 16822
mp 1582 1770 16823
intro 16824
= 112 113
subst 16826 0 1 4297 4944
subst 15639 25 5 1770 16827
mp 37 1770 16828
intro 16829
dne 16830
mp 1582 1770 16831
intro 16832
mp 192 16825 16833
intro 16834
dne 16835
mp 1582 1770 16836
intro 16837
gen 16838
mp 107 1770 16839
intro 16840
dne 16841
intro 16842
intro 16843
gen 16844
gen 16845
mp 211 16765 16846
intro 16847
= 8 168
imp 16849 89
all 16850
imp 16851 89
imp 488 16852
all 16853
imp 206 16854
all 16855
imp 97 89
imp 16857 1306
all 16858
ind 206
mp 97 1770 3062
intro 16861
dne 16862
intro 16863
gen 16864
mp 16859 16860 16865
= 25 329
imp 16867 89
all 16868
imp 16869 89
spec 175 1 1770
spec 174 17 16871
imp 6078 562
spec 16873 1 1770
= 563 6
imp 16875 89
all 16876
imp 16877 89
imp 1117 16878
spec 175 17 1770
spec 16879 1 16880
mp 121 16881 1770
subst 1586 193 5 6051 16882
mp 1582 1770 16883
intro 16884
mp 912 16874 16885
mp 451 16872 16886
subst 6334 193 5 6051 16887
mp 16870 1770 16888
intro 16889
gen 16890
mp 196 6023 16891
intro 16892
dne 16893
mp 16852 1770 16894
intro 16895
spec 97 6 1770
subst 1263 0 1 4297 16897
mp 16852 1770 16898
intro 16899
mp 192 16896 16900
intro 16901
dne 16902
intro 16903
gen 16904
intro 16905
gen 16906
mp 16856 16866 16907
mp 207 16848 16908
intro 16909
imp 3319 89
imp 3321 89
all 16912
imp 16913 89
imp 16911 16914
imp 198 16915
all 16916
imp 297 89
imp 3382 89
all 16919
imp 16920 89
imp 16918 16921
ind 198
mp 297 1770 2121
intro 16924
dne 16925
intro 16926
mp 16922 16923 16927
= 193 193
spec 16912 1 1770
refl 193
law 16931
mp 16929 16930 16932
intro 16933
intro 16934
intro 16935
gen 16936
mp 16917 16928 16937
mp 199 16910 16938
intro 16939
mp 186 16751 1770
spec 110 1 1770
spec 109 5 16942
subst 5110 5 1 1770 5112
mp 2922 16943 16944
mp 204 16941 16945
mp 8500 8501 16946
intro 16947
intro 16948
gen 16949
gen 16950
mp 190 16940 16951
intro 16952
nz 1
law 16954
+ 5 193
= 16956 12351
+ 1 6
= 16958 12381
imp 16959 1254
+ 1 168
= 16961 13
= 168 5
imp 16962 16963
all 16964
spec 46 193 1770
spec 16965 0 16966
spec 16960 5 16967
+ 17 6
= 16969 1
= 1 4937
refl 12351
law 16972
subst 16971 12351 5 12355 16973
subst 12331 5 12351 16974 1770
+ 17 9963
= 16976 1
+ 17 304
= 16978 12340
spec 10047 51 10048
spec 16979 1 16980
subst 16977 11250 12328 12338 16981
= 16969 25
refl 16956
law 16984
subst 16983 193 304 12395 16985
subst 16970 11249 12328 16982 16986
subst 16970 12328 7 12370 16987
subst 16970 7 12351 16975 16988
mp 16957 16968 16989
mp 3319 16955 16990
mp 89 1770 16991
intro 16992
gen 16993
mp 179 1770 16994
intro 16995
dne 16996
intro 16997
gen 16998
mp 182 16953 16999
intro 17000
spec 14236 1 1770
+ 329 5
= 17003 193
= 1 135
refl 25
law 17006
subst 17005 25 5 1770 17007
subst 5110 5 25 17008 5112
= 17003 1
+ 51 42
s 25
s 135
= 1 17013
= 17013 1
+ 42 51
+ 5 112
+ 17017 51
= 17018 1
+ 1 5194
spec 11251 17 11253
+ 1 5222
+ 5 5227
= 17023 8
refl 17022
law 17025
subst 17024 5222 5194 5226 17026
+ 17017 1
= 17028 10045
spec 22 17 9747
spec 17029 51 17030
subst 17019 17022 17020 17027 17031
subst 17019 17020 17011 17021 17032
s 42
= 1 17018
+ 42 0
s 17036
+ 17017 0
s 17038
= 17039 193
add0 42
law 17041
refl 17037
law 17043
subst 17040 17036 42 17042 17044
addS 42 0
law 17046
subst 17019 17037 17034 17045 17047
refl 17016
law 17049
subst 17035 17016 17034 17048 17050
= 17013 193
spec 5224 1 5225
refl 17012
law 17054
subst 17052 25 42 17053 17055
subst 17015 17034 17016 17051 17056
subst 17015 17016 17011 17033 17057
subst 17014 17012 17011 17058 17055
+ 5196 5
= 17060 1
+ 51 135
= 17062 304
refl 12340
law 17064
subst 17063 25 42 17053 17065
= 16800 5255
spec 11787 17 11788
spec 17067 1 17068
subst 17061 12340 17011 17066 17069
= 17003 13
refl 169
law 17072
subst 17071 168 5194 5242 17073
subst 17010 12339 17011 17070 17074
subst 17010 17011 17012 17059 17075
subst 17004 25 5 17009 17076
mp 170 17002 17077
intro 17078
mp 14238 1770 17079
intro 17080
gen 17081
mp 107 1770 17082
intro 17083
dne 17084
intro 17085
gen 17086
gen 17087
mp 176 17001 17088
intro 17089
spec 130 1 1770
+ 113 5
= 17092 18
= 5277 113
= 5276 112
imp 17094 17095
= 7959 8
= 7958 5
imp 17097 17098
all 17099
spec 40 113 1770
spec 17100 17 17101
spec 17096 5 17102
+ 5276 17
= 17104 1
+ 1 17017
+ 133 5
= 1 17107
= 17107 1
+ 5189 5
= 17110 1
+ 5 5223
spec 32 112 10063
+ 17 5276
= 17114 25
refl 10045
law 17116
subst 17115 113 5223 16784 17117
+ 5189 1
+ 17 128
= 17119 17120
spec 9705 112 9706
spec 17121 1 17122
subst 17111 10045 17112 17118 17123
subst 17111 17112 17106 17113 17124
= 17107 13
spec 10193 5 10194
refl 159
law 17128
subst 17126 135 17017 17127 17129
subst 17109 17028 17106 17125 17130
subst 17108 159 17106 17131 17129
+ 5223 5
+ 5 127
+ 17134 17
= 17135 1
+ 1 135
+ 5 133
= 17138 8
refl 17137
law 17140
subst 17139 135 17017 17127 17141
+ 17134 1
= 17143 5258
spec 22 112 9747
spec 17144 5 17145
subst 17136 17137 17106 17142 17146
= 17104 42
refl 17092
law 17149
subst 17148 113 5223 16784 17150
subst 17105 17133 17106 17147 17151
subst 17105 17106 159 17132 17152
subst 17105 159 18 1770 17153
mp 17093 17103 17154
mp 114 17091 17155
intro 17156
mp 132 1770 17157
intro 17158
gen 17159
mp 162 1770 17160
intro 17161
dne 17162
intro 17163
gen 17164
gen 17165
gen 17166
mp 167 17090 17167
intro 17168
= 14655 146
imp 17170 89
all 17171
imp 17172 89
= 14667 1403
imp 17174 89
all 17175
imp 17176 89
+ 355 4319
+ 1403 17178
= 17179 146
spec 17175 17178 1770
+ 6893 64
+ 5036 17182
= 17183 798
= 1 9593
refl 1037
law 17186
subst 17185 1037 127 1770 17187
subst 9137 127 1037 17188 9139
* 9593 5
+ 6893 17190
+ 5036 17191
* 9593 1
= 17192 17193
= 1 5276
refl 113
law 17196
subst 17195 113 17 1770 17197
subst 2299 17 113 17198 2316
= 17192 1
+ 355 1219
+ 3873 17201
+ 64 17202
* 1037 113
* 9593 5276
= 1 17205
= 17205 1
+ 5 252
* 17208 5223
+ 17 395
* 17210 17134
= 17211 1
+ 64 355
+ 3873 1219
+ 17213 17214
+ 1307 6893
+ 691 6801
+ 17216 17217
= 17218 1
+ 355 17214
+ 64 17220
+ 6893 17217
+ 1307 17222
= 17223 10458
+ 6893 3849
+ 691 11772
= 17225 17226
spec 12803 3873 12804
spec 17227 1219 17228
refl 17221
law 17230
subst 17224 17220 17202 17229 17231
+ 17216 1
+ 1307 11772
= 17233 17234
spec 10568 355 10569
spec 17235 17214 17236
subst 17219 17221 17203 17232 17237
* 5 5223
* 252 5223
+ 17239 17240
* 17 17134
* 395 17134
+ 17242 17243
= 17244 1
+ 17213 17240
+ 17216 17243
= 17247 17233
= 17243 1
+ 4324 1403
+ 10270 5036
= 17251 1
+ 3873 1403
+ 691 5036
= 17254 3849
spec 10277 112 10278
refl 17253
law 17257
subst 17255 1403 1219 17256 17258
+ 1 5036
= 17251 17260
refl 17250
law 17262
subst 17261 4324 3873 10279 17263
subst 17252 17253 17214 17259 17264
* 395 8
+ 10270 10276
= 17266 17267
* 309 8
* 309 5
+ 17270 12947
= 17269 17271
all 17272
spec 74 252 1770
spec 17273 1 17274
spec 17268 112 17275
subst 17249 17250 17214 17265 17276
refl 17246
law 17278
subst 17248 17240 17214 17277 17279
+ 1 17243
= 17244 17281
= 17242 1
+ 59 355
+ 69 6893
= 17285 12640
refl 17284
law 17287
subst 17286 59 64 11832 17288
spec 9816 1 9817
spec 72 112 17290
subst 17283 17284 17213 17289 17291
refl 17241
law 17293
subst 17282 17239 17213 17292 17294
subst 17245 17246 17215 17280 17295
* 17210 1
+ 70 10276
= 17297 17298
* 135 1
+ 882 59
= 17300 17301
all 17302
spec 80 5 1770
spec 17303 252 17304
spec 17299 5223 17305
subst 17212 17241 17215 17296 17306
subst 17212 17215 17203 17238 17307
* 17208 113
* 17210 5276
= 17310 17297
refl 17309
law 17312
subst 17311 113 5223 16784 17313
* 1 5276
= 17205 17315
spec 9908 5 9909
refl 17204
law 17318
subst 17316 1037 17208 17317 17319
subst 17207 17309 17209 17314 17320
subst 17207 17209 17203 17308 17321
subst 17206 17204 17203 17322 17319
+ 3873 355
+ 64 17324
+ 1219 17325
+ 691 6893
+ 1307 17327
+ 6801 17328
= 17329 1
+ 1219 17324
+ 64 17331
+ 6801 17327
+ 1307 17333
= 17334 10458
= 17333 1
+ 1219 355
+ 3873 17337
+ 6801 6893
+ 691 17339
= 17340 3849
+ 6801 1
+ 1 6801
= 17342 17343
spec 15 1219 1770
spec 17344 355 17345
refl 17338
law 17347
subst 17341 17337 17201 17346 17348
+ 6801 3849
+ 691 17342
= 17350 17351
+ 6828 8
+ 6828 1
+ 5 17354
= 17353 17355
all 17356
spec 34 1219 1770
spec 17357 3873 17358
spec 17352 355 17359
subst 17336 17338 17202 17349 17360
refl 17332
law 17362
subst 17335 17331 17202 17361 17363
+ 6801 10458
+ 1307 17342
= 17365 17366
spec 17357 64 17358
spec 17367 17324 17368
subst 17330 17332 17203 17364 17369
* 1037 1
+ 355 17371
+ 1219 17372
+ 6801 17191
= 17374 17342
= 17191 1
+ 64 3873
+ 355 17377
+ 1307 691
+ 6893 17379
= 17380 1
+ 355 3873
+ 64 17382
+ 6893 691
+ 1307 17384
= 17385 10458
spec 12641 3873 12642
refl 17383
law 17388
subst 17386 17382 17324 17387 17389
+ 6893 10458
= 17391 17234
spec 12803 64 12804
spec 17392 3873 17393
subst 17381 17383 17325 17390 17394
= 17191 11772
= 17190 1
* 17208 1
* 17210 5
= 17399 1
+ 59 4324
+ 69 10270
= 17402 1
+ 64 4324
+ 1307 10270
= 17405 10458
refl 17404
law 17407
subst 17406 4324 3873 10279 17408
= 17402 10283
refl 17401
law 17411
subst 17410 59 64 11832 17412
subst 17403 17404 17377 17409 17413
spec 17299 1 17305
subst 17400 17401 17377 17414 17415
= 17190 64
refl 17371
law 17418
subst 17417 1037 17208 17317 17419
subst 17397 17398 17377 17416 17420
refl 17372
law 17422
subst 17396 17371 17377 17421 17423
subst 17376 17378 17325 17395 17424
refl 17373
law 17426
subst 17375 17372 17325 17425 17427
+ 1 17191
= 17192 17429
+ 1403 17372
refl 17431
law 17432
subst 17430 1403 1219 17256 17433
subst 17200 17373 17326 17428 17434
subst 17200 17326 17203 17370 17435
subst 17200 17203 17204 17323 17436
subst 17194 113 17 17199 17437
subst 17184 1037 127 17189 17438
mp 17180 17181 17439
intro 17440
mp 17177 1770 17441
intro 17442
gen 17443
mp 116 1770 17444
intro 17445
dne 17446
mp 17173 1770 17447
intro 17448
gen 17449
mp 131 1770 17450
intro 17451
dne 17452
intro 17453
intro 17454
gen 17455
gen 17456
gen 17457
gen 17458
mp 158 17169 17459
intro 17460
+ 5186 1
= 17462 133
imp 17463 89
all 17464
imp 17465 89
+ 1406 1
= 17467 5186
imp 17468 89
all 17469
imp 17470 89
+ 5186 8
= 17472 133
spec 17469 8 1770
+ 1406 18
= 17475 5223
+ 9593 1
= 17475 17477
= 17475 1
+ 5 5249
+ 1 17480
+ 1037 113
+ 9593 5276
= 1 17483
= 17483 1
+ 17208 5223
+ 17210 17134
= 17487 1
+ 1 5249
+ 5 17489
spec 32 5249 10063
+ 252 5223
+ 5 17492
+ 395 17134
+ 17 17494
= 17495 25
= 17494 1
+ 1 5186
+ 5 1406
= 17499 8
spec 9908 112 9909
refl 17498
law 17502
subst 17500 5186 5249 17501 17503
+ 309 8
+ 5 2576
= 17505 17506
all 17507
spec 34 252 1770
spec 17508 1 17509
spec 5214 112 17510
subst 17497 17498 17489 17504 17511
refl 17493
law 17513
subst 17496 17492 17489 17512 17514
+ 17210 1
+ 17 1933
= 17516 17517
spec 9705 252 9706
spec 17518 5223 17519
subst 17488 17493 17490 17515 17520
subst 17488 17490 17481 17491 17521
+ 17208 113
+ 17210 5276
= 17524 17516
refl 17523
law 17526
subst 17525 113 5223 16784 17527
+ 1 5276
= 17483 17529
refl 17482
law 17531
subst 17530 1037 17208 17317 17532
subst 17485 17523 17486 17528 17533
subst 17485 17486 17481 17522 17534
subst 17484 17482 17481 17535 17532
+ 5249 13
+ 127 395
+ 17538 9757
= 17539 1
+ 1 17208
+ 112 17541
+ 5 17210
+ 127 17543
= 17544 1
+ 112 17208
+ 1 17546
+ 127 17210
+ 5 17548
= 17549 8
+ 127 25
= 17551 17120
spec 10205 5 10206
spec 17552 252 17553
refl 17547
law 17555
subst 17550 17546 17480 17554 17556
spec 5259 17208 10213
subst 17545 17547 17481 17557 17558
+ 252 13
+ 112 17560
+ 395 9757
+ 127 17562
= 17563 128
= 17562 1
+ 1 1037
+ 5 9593
= 17567 8
refl 17566
law 17569
subst 17568 1037 17208 17317 17570
spec 5214 5 17510
subst 17565 17566 17541 17571 17572
refl 17561
law 17574
subst 17564 17560 17541 17573 17575
+ 17538 1
+ 127 1933
= 17577 17578
+ 1037 1
= 17580 10202
all 17581
spec 23 112 1770
spec 17582 252 17583
spec 17579 13 17584
subst 17540 17561 17542 17576 17585
subst 17540 17542 17481 17559 17586
+ 5249 8
+ 17538 18
= 17589 17577
refl 17588
law 17591
subst 17590 8 13 10005 17592
+ 1 18
= 17475 17594
refl 17472
law 17596
subst 17595 5186 5249 17501 17597
subst 17479 17588 17537 17593 17598
subst 17479 17537 17481 17587 17599
subst 17479 17481 17482 17536 17600
subst 17478 113 17 17199 17601
subst 17476 1037 127 17189 17602
mp 17473 17474 17603
intro 17604
mp 17471 1770 17605
intro 17606
gen 17607
mp 116 1770 17608
intro 17609
dne 17610
mp 17466 1770 17611
intro 17612
gen 17613
mp 131 1770 17614
intro 17615
dne 17616
intro 17617
intro 17618
gen 17619
gen 17620
gen 17621
gen 17622
mp 145 17461 17623
intro 17624
= 5257 17
spec 14150 8 1770
+ 252 18
= 17628 1
= 17628 13
= 1 7958
subst 17631 5276 112 1770 8088
refl 112
law 17633
subst 11578 112 5276 17632 17634
+ 1 17134
+ 7958 5
= 1 17637
= 17637 1
+ 8252 5
= 17640 1
+ 5 9751
spec 32 127 10063
+ 17 1037
= 17644 25
spec 5203 1 5204
refl 5258
law 17647
subst 17645 128 9751 17646 17648
+ 8252 1
+ 17 1501
= 17650 17651
spec 9705 127 9706
spec 17652 1 17653
subst 17641 5258 17642 17649 17654
subst 17641 17642 17636 17643 17655
= 17637 13
spec 5203 5 5204
refl 5277
law 17659
subst 17657 5276 17134 17658 17660
subst 17639 17143 17636 17656 17661
subst 17638 5277 17636 17662 17660
+ 127 13
+ 252 9757
= 17665 1
+ 5 7958
= 17667 8
refl 17529
law 17669
subst 17668 5276 17134 17658 17670
spec 5215 1 5216
spec 10204 5 17672
subst 17666 17529 17636 17671 17673
= 17628 1501
refl 5257
law 17676
subst 17675 8 13 10005 17677
subst 17629 17664 17636 17674 17678
subst 17629 17636 5277 17663 17679
subst 17630 5276 112 17635 17680
subst 17629 113 17 17199 17681
mp 17626 17627 17682
intro 17683
mp 14152 1770 17684
intro 17685
gen 17686
mp 116 1770 17687
intro 17688
dne 17689
mp 3084 1770 17690
intro 17691
gen 17692
mp 116 1770 17693
intro 17694
dne 17695
intro 17696
intro 17697
gen 17698
gen 17699
gen 17700
mp 126 17625 17701
intro 17702
= 12351 1
spec 106 0 1770
= 4937 1
subst 17706 5 1 1770 12355
mp 17704 17705 17707
intro 17708
intro 17709
gen 17710
gen 17711
mp 111 17703 17712
intro 17713
= 12376 193
spec 100 51 1770
= 1 6
subst 17717 193 304 12395 16932
subst 12380 304 193 17718 12378
mp 17715 17716 17719
intro 17720
gen 17721
mp 103 17714 17722
intro 17723
spec 95 1 1770
spec 3 1 1770
mp 3 17725 17726
intro 17727
gen 17728
mp 98 17724 17729
intro 17730
= 12381 1
spec 90 0 1770
mp 17732 17733 12385
intro 17734
gen 17735
mp 93 17731 17736
intro 17737
* 69 193
* 5 193
* 17 17740
= 17739 17741
imp 84 17742
all 17743
* 59 0
* 1 0
* 5 17746
= 17745 17747
ind 84
* 69 0
= 17750 1
* 5 0
= 5995 70
= 1 17752
mul0 1
law 17755
refl 17746
law 17757
subst 17754 17746 0 17756 17758
refl 17752
law 17760
subst 17753 0 17746 17759 17761
= 1 5995
mul0 5
law 17764
subst 17763 17752 0 17765 17761
subst 2112 17752 17747 17762 17766
mul0 59
law 17768
subst 17751 0 17747 17767 17769
mp 17748 17749 17770
* 934 6
= 17772 1
+ 82 69
* 934 5
+ 17775 934
= 17776 1
+ 83 69
+ 13055 934
= 17779 1
+ 59 5
* 17 17781
+ 69 17
* 112 17783
= 17784 882
* 17 6
= 1 17786
mulS 5 1
law 17788
refl 17740
law 17790
subst 17787 17740 17781 17789 17791
refl 17782
law 17793
subst 17785 17781 17740 17792 17794
= 1 17784
+ 69 1
* 112 17797
+ 13055 882
= 17798 17799
spec 10634 59 10635
spec 17800 5 17801
subst 17796 17782 17778 17802 17794
subst 17780 17782 17741 17795 17803
= 17776 12137
refl 17774
law 17806
subst 17805 82 83 1770 17807
subst 17777 17778 17741 17804 17808
mulS 69 1
law 17810
subst 17773 17774 17741 17809 17811
intro 17812
gen 17813
mp 17744 17771 17814
gen 17815
gen 17816
mp 87 17738 17817
intro 17818
+ 112 17
* 17820 5
= 17821 1
* 1 18
* 5 17820
= 17824 1
+ 5871 64
+ 355 1307
= 17827 1
+ 70 64
+ 148 1307
= 17830 5948
spec 66 1 1770
spec 65 5 17832
refl 17829
law 17834
subst 17831 64 59 17833 17835
+ 1 1307
= 17827 17837
spec 65 17 17832
refl 17826
law 17840
subst 17838 5871 70 17839 17841
subst 17828 17829 77 17836 17842
* 5 113
+ 355 59
= 17844 17845
spec 73 17 9852
spec 17846 5 17847
subst 17825 17826 77 17843 17848
* 17820 1
* 1 17820
= 17850 17851
spec 66 18 1770
spec 17852 1 17853
subst 17822 17823 77 17849 17854
gen 17855
gen 17856
gen 17857
mp 81 17819 17858
intro 17859
* 17 16956
* 17 193
+ 69 17862
= 17861 17863
imp 72 17864
all 17865
* 5 12381
+ 59 17752
= 17867 17868
ind 72
* 17 12351
= 17871 1
= 69 1
+ 59 0
+ 69 0
= 17875 17797
refl 17874
law 17877
subst 17876 0 17752 17766 17878
= 1 17875
add0 59
law 17881
subst 17880 17874 59 17882 17878
subst 17873 17874 17868 17879 17883
= 17871 70
refl 17867
law 17886
subst 17885 12381 1 12385 17887
subst 17872 59 17868 17884 17888
mp 17869 17870 17889
* 112 16969
= 17891 1
* 17 9
s 18
* 112 17894
= 17895 1
+ 68 17
* 112 18
+ 17898 112
= 17899 1
+ 71 17
+ 934 148
+ 17902 112
= 17903 1
+ 70 17
+ 69 17905
+ 148 112
+ 934 17907
+ 934 1
= 17908 17909
* 112 6
= 1 17911
mulS 17 1
law 17913
refl 17862
law 17915
subst 17912 17862 17905 17914 17916
refl 17906
law 17918
subst 17910 17905 17862 17917 17919
+ 17902 1
+ 934 5948
= 17921 17922
+ 4826 5
+ 17924 1
+ 4826 8
= 17925 17926
all 17927
spec 23 69 1770
spec 17928 70 17929
spec 17923 17 17930
subst 17904 17906 17863 17920 17931
= 17899 5223
refl 17897
law 17934
subst 17933 68 71 1770 17935
subst 17900 17901 17863 17932 17936
mulS 17 8
law 17938
subst 17896 17897 17863 17937 17939
= 17891 882
addS 5 1
law 17942
refl 17861
law 17944
subst 17941 16956 9 17943 17945
subst 17892 17893 17863 17940 17946
intro 17947
gen 17948
mp 17866 17890 17949
gen 17950
gen 17951
mp 75 17860 17952
intro 17953
= 17740 15310
imp 65 17955
all 17956
= 17746 48
ind 65
= 17752 1
* 0 5
= 1 17961
spec 49 1 1770
refl 48
law 17964
subst 17962 48 0 17963 17965
subst 17960 0 48 17966 17756
mp 17958 17959 17967
= 17786 1
= 17783 1
+ 64 5
* 6 17
= 1 17972
spec 62 1 1770
spec 61 5 17974
refl 15310
law 17976
subst 17973 15310 17971 17975 17977
= 17783 42
refl 17781
law 17980
subst 17979 59 64 1770 17981
subst 17970 17971 15310 17978 17982
subst 17969 17781 15310 17983 17789
intro 17984
gen 17985
mp 17957 17968 17986
gen 17987
mp 67 17954 17988
intro 17989
* 6 193
+ 17740 193
= 17991 17992
imp 61 17993
all 17994
+ 17746 0
= 15451 17996
ind 61
= 15455 1
+ 17752 0
= 1 18000
add0 17746
law 18002
refl 17996
law 18004
subst 18001 17996 17746 18003 18005
subst 2112 17746 17996 18006 17759
subst 17999 0 17996 18007 15459
mp 17997 17998 18008
* 168 6
= 18010 1
+ 12605 168
= 18012 1
+ 60 6
+ 69 5
+ 18015 168
= 18016 1
+ 60 5
s 18018
+ 18015 17
s 18020
= 18021 1
+ 17781 1
s 18023
+ 17783 5
s 18025
= 18026 1
+ 17781 193
+ 17783 6
= 18029 16958
refl 18028
law 18031
subst 18030 17781 17740 17792 18032
= 1 18029
addS 17781 1
law 18035
subst 18034 18028 18024 18036 18032
subst 18027 18028 17992 18033 18037
= 18021 193
+ 18015 1
+ 17797 5
= 18040 18041
+ 1020 1
+ 17909 5
= 18043 18044
all 18045
spec 29 59 1770
spec 18046 1 18047
spec 18042 5 18048
refl 18019
law 18050
subst 18039 18018 18023 18049 18051
subst 18022 18024 17992 18038 18052
addS 60 5
law 18054
subst 18017 18019 17992 18053 18055
= 18012 16961
subst 18057 58 60 1770 15579
subst 18013 18014 17992 18056 18058
mulS 6 1
law 18060
subst 18011 15577 17992 18059 18061
intro 18062
gen 18063
mp 17995 18009 18064
gen 18065
mp 63 17990 18066
intro 18067
* 51 193
= 18069 193
imp 56 18070
all 18071
* 51 0
= 18073 0
ind 56
mul0 51
law 18076
mp 18074 18075 18077
* 51 6
= 18079 1
+ 55 51
+ 218 51
= 18082 1
+ 55 0
s 18084
+ 218 0
s 18086
= 18087 1
subst 14425 55 1 1770 14427
= 18087 193
add0 55
law 18091
refl 18085
law 18093
subst 18090 18084 55 18092 18094
subst 18088 14418 193 18089 18095
addS 55 0
law 18097
subst 18083 18085 193 18096 18098
mulS 51 1
law 18100
subst 18080 18081 193 18099 18101
intro 18102
gen 18103
mp 18072 18078 18104
mp 57 18068 18105
intro 18106
= 9799 1
+ 17746 1
+ 17752 5
= 18110 1
= 18110 13
refl 18109
law 18113
subst 18112 17746 0 17756 18114
subst 18111 2 1 17726 18115
mulS 1 0
law 18117
subst 18108 18109 1 18116 18118
gen 18119
mp 54 18107 18120
intro 18121
* 0 193
= 18123 0
imp 49 18124
all 18125
* 0 0
= 18127 0
ind 49
mul0 0
law 18130
mp 18128 18129 18131
* 0 6
= 18133 1
+ 48 0
+ 17961 0
= 18136 1
add0 48
law 18138
subst 18137 48 0 1770 18139
mulS 0 1
law 18141
subst 18134 18135 0 18140 18142
intro 18143
gen 18144
mp 18126 18132 18145
mp 50 18122 18146
intro 18147
= 113 25
imp 18149 5750
= 128 8
= 127 5
imp 18151 18152
all 18153
spec 40 17 1770
spec 18154 5 18155
spec 18150 1 18156
= 135 1
= 17017 1
spec 14 5 12377
subst 18159 13 8 18160 1770
subst 18158 42 8 18161 17053
mp 36 18157 18162
intro 18163
gen 18164
gen 18165
gen 18166
mp 47 18148 18167
intro 18168
+ 17 193
= 18170 16956
imp 18171 37
imp 38 18172
all 18173
= 12351 12381
imp 18175 104
ind 38
subst 17706 12381 1 12385 1770
subst 3348 12351 1 18178 16974
intro 18179
mp 18176 18177 18180
= 17012 9
inj 25 8
law 18183
+ 112 6
= 18185 1
subst 18186 16956 9 17943 1770
= 1 18185
addS 17 1
law 18189
refl 18170
law 18191
subst 18188 18170 17012 18190 18192
subst 17015 18170 9 18187 18193
mp 18182 18184 18194
mp 36 1770 18195
intro 18196
intro 18197
gen 18198
mp 18174 18181 18199
gen 18200
gen 18201
mp 41 18169 18202
intro 18203
+ 112 18
= 18205 1
+ 17820 5
= 18207 1
+ 9757 1
+ 17 112
+ 18210 1
= 18211 10485
spec 9705 17 9706
spec 18212 1 18213
= 18207 13
spec 5224 5 5225
refl 19
law 18217
subst 18215 18 9757 18216 18218
subst 18208 18209 31 18214 18219
= 1 18207
+ 17820 1
= 18222 10484
spec 5279 5 5280
spec 18223 1 18224
subst 18221 19 20 18225 18218
subst 18206 19 31 18220 18226
gen 18227
gen 18228
gen 18229
mp 35 18204 18230
intro 18231
+ 17 13
+ 135 17
= 1 18234
spec 5279 1 5280
spec 9704 5 18236
refl 26
law 18238
subst 18235 26 18233 18237 18239
= 18205 113
refl 20
law 18242
subst 18241 8 13 10005 18243
subst 18206 18233 26 18240 18244
subst 18208 20 26 18245 18225
gen 18246
gen 18247
gen 18248
mp 30 18232 18249
intro 18250
+ 18 193
+ 17 16956
= 18252 18253
imp 21 18254
all 18255
+ 8 0
+ 5 12381
= 18257 18258
ind 21
+ 18 0
= 18261 1
= 18 25
= 1 12351
refl 12381
law 18265
subst 18264 12381 1 12385 18266
refl 8
law 18268
subst 18263 1 12381 18267 18269
add0 8
law 18271
subst 18262 8 18258 18270 18272
mp 18259 18260 18273
+ 17820 6
= 18275 1
s 19
s 18207
= 18278 1
s 20
s 18205
= 18281 1
+ 17 9
+ 112 17894
= 18284 113
= 1 16969
subst 18286 16956 9 17943 16985
refl 18283
law 18288
subst 18285 9 16956 18287 18289
= 1 18284
addS 17 8
law 18292
subst 18291 18283 18280 18293 18289
subst 18282 18283 18253 18290 18294
= 18278 193
refl 18277
law 18297
subst 18296 19 20 1770 18298
subst 18279 18280 18253 18295 18299
addS 18 1
law 18301
subst 18276 18277 18253 18300 18302
intro 18303
gen 18304
mp 18256 18274 18305
gen 18306
gen 18307
mp 24 18251 18308
intro 18309
= 16956 12323
imp 14 18311
all 18312
= 12381 2
ind 14
+ 0 5
= 1 18316
refl 2
law 18318
subst 18317 2 1 17726 18319
subst 17704 1 2 18320 12385
mp 18314 18315 18321
= 17894 1
s 13
= 1 12326
spec 11 1 1770
spec 10 5 18326
subst 18325 12323 18324 18327 12397
= 17894 193
refl 9
law 18330
subst 18329 8 13 1770 18331
subst 18323 18324 12323 18328 18332
subst 16970 9 12323 18333 17943
intro 18334
gen 18335
mp 18313 18322 18336
gen 18337
mp 16 18310 18338
intro 18339
+ 6 193
s 16956
= 18341 18342
imp 10 18343
all 18344
+ 193 0
= 18346 12382
ind 10
+ 6 0
= 18349 1
subst 3321 1 12381 18267 16932
add0 193
law 18352
subst 18350 193 12382 18351 18353
mp 18347 18348 18354
+ 168 6
= 18356 1
s 7
s 12329
= 18359 1
s 9
s 17894
= 18362 193
refl 18361
law 18364
subst 18363 9 16956 18287 18365
= 18359 193
refl 18358
law 18368
subst 18367 7 9 1770 18369
subst 18360 18361 18342 18366 18370
addS 6 1
law 18372
subst 18357 18358 18342 18371 18373
intro 18374
gen 18375
mp 18345 18355 18376
gen 18377
mp 12 18340 18378
intro 18379
+ 0 193
= 18381 193
imp 3 18382
all 18383
+ 0 0
= 18385 0
ind 3
add0 0
law 18388
mp 18386 18387 18389
+ 0 6
= 18391 1
s 2
s 18316
= 18394 193
refl 18393
law 18396
subst 18395 2 1 1770 18397
addS 0 1
law 18399
subst 18392 18393 193 18398 18400
intro 18401
gen 18402
mp 18384 18390 18403
mp 4 18380 18404"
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
    (link Peanis.Theory.pa target part9.rest 9 result10 bodyOk)))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, ((((∀ n2 : Nat, (((((n1 = 0) → (n2 = 0)) → ((((n1 = 0) → False) → (∀ n3 : Nat, ((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → (((((n1 = 0) → (n3 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n3) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * (Nat.succ (Nat.succ 0)))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, (((n4 + n5) = n1) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n1) + n5) = (n4 * (Nat.succ (Nat.succ 0)))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → (n2 = (Nat.succ n3))))) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ n0) + n3) = n2) → False)) → False))) → (∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n0) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * (Nat.succ (Nat.succ 0)))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (((n2 + n3) = n1) → False)) → False)))) → (((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n0) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * (Nat.succ (Nat.succ 0)))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (((n2 + n3) = n1) → False)) → False))) → (∀ n2 : Nat, (((((n1 = 0) → (n2 = 0)) → ((((n1 = 0) → False) → (∀ n3 : Nat, ((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → (((((n1 = 0) → (n3 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n3) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * (Nat.succ (Nat.succ 0)))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, (((n4 + n5) = n1) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n1) + n5) = (n4 * (Nat.succ (Nat.succ 0)))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → (n2 = (Nat.succ n3))))) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ n0) + n3) = n2) → False)) → False)))) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((n1 = 0) → (n2 = 0)) ∧ (((n1 = 0) → False) → (∀ n3 : Nat, ((((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ 0))) → (n3 = 0)) ∧ (((n1 = 0) → (n3 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ (Nat.succ 0)))) → ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n1)) → (∃ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n3)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * (Nat.succ (Nat.succ 0)))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)))))))) ∧ ((∃ n5 : Nat, ((n4 + n5) = n1)) ∧ (∃ n5 : Nat, (((Nat.succ n1) + n5) = (n4 * (Nat.succ (Nat.succ 0)))))))))))) → (n2 = (Nat.succ n3)))))) → (∃ n3 : Nat, (((Nat.succ n0) + n3) = n2)))) → (∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n0)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * (Nat.succ (Nat.succ 0)))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n2)))))))) → (∃ n3 : Nat, ((n2 + n3) = n1))))) ∧ ((∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n0)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * (Nat.succ (Nat.succ 0)))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n2)))))))) → (∃ n3 : Nat, ((n2 + n3) = n1)))) → (∀ n2 : Nat, ((((n1 = 0) → (n2 = 0)) ∧ (((n1 = 0) → False) → (∀ n3 : Nat, ((((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ 0))) → (n3 = 0)) ∧ (((n1 = 0) → (n3 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ (Nat.succ 0)))) → ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n1)) → (∃ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n3)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * (Nat.succ (Nat.succ 0)))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)))))))) ∧ ((∃ n5 : Nat, ((n4 + n5) = n1)) ∧ (∃ n5 : Nat, (((Nat.succ n1) + n5) = (n4 * (Nat.succ (Nat.succ 0)))))))))))) → (n2 = (Nat.succ n3)))))) → (∃ n3 : Nat, (((Nat.succ n0) + n3) = n2)))))))) :=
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
