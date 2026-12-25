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
v n8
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
v n5
s 72
+ 73 3
v n6
s 75
* 76 5
s 77
= 74 78
imp 79 9
all 80
imp 81 9
* 3 78
+ 83 72
= 13 84
imp 85 9
all 86
imp 87 9
imp 88 9
imp 82 89
imp 90 9
imp 91 9
imp 71 92
imp 93 9
imp 94 9
imp 22 95
imp 96 9
imp 97 9
all 98
imp 99 9
imp 100 9
all 101
imp 102 9
= 13 0
= 5 0
imp 104 105
+ 1 3
= 107 32
imp 108 9
all 109
imp 110 9
= 31 39
imp 112 9
all 113
imp 114 9
* 32 13
+ 116 3
= 117 75
imp 118 9
imp 115 119
imp 120 9
imp 121 9
all 122
imp 123 9
imp 111 124
imp 125 9
imp 106 126
imp 127 9
= 2 0
= 3 5
imp 129 130
= 107 2
imp 132 9
all 133
imp 134 9
= 31 2
imp 136 9
all 137
imp 138 9
* 2 3
+ 140 5
= 141 13
imp 142 9
all 143
imp 144 9
imp 145 9
imp 139 146
imp 147 9
imp 135 148
imp 149 9
imp 131 150
imp 151 9
= 3 0
imp 152 153
imp 128 154
imp 103 155
all 156
all 157
all 158
= 117 72
imp 160 9
imp 115 161
imp 162 9
imp 163 9
all 164
imp 165 9
imp 111 166
imp 167 9
imp 106 168
imp 169 9
= 3 1
imp 152 171
imp 170 172
imp 103 173
all 174
all 175
all 176
= 24 5
imp 178 9
all 179
imp 180 9
v n11
= 24 182
imp 183 9
all 184
imp 185 9
imp 186 68
all 187
all 188
s 25
+ 190 3
v n9
s 192
* 193 5
s 194
= 191 195
imp 196 9
all 197
imp 198 9
* 3 195
+ 200 25
= 13 201
imp 202 9
all 203
imp 204 9
imp 205 9
imp 199 206
imp 207 9
imp 208 9
imp 189 209
imp 210 9
imp 211 9
imp 22 212
imp 213 9
imp 214 9
all 215
imp 216 9
imp 217 9
all 218
imp 219 9
= 72 0
= 39 0
imp 221 222
= 107 75
imp 224 9
all 225
imp 226 9
v n7
= 31 228
imp 229 9
all 230
imp 231 9
* 75 72
+ 233 3
v n10
= 234 235
imp 236 9
imp 232 237
imp 238 9
imp 239 9
all 240
imp 241 9
imp 227 242
imp 243 9
imp 223 244
imp 245 9
= 32 39
imp 129 247
s 39
+ 249 3
= 250 2
imp 251 9
all 252
imp 253 9
+ 140 39
= 255 72
imp 256 9
all 257
imp 258 9
imp 259 9
imp 254 260
imp 261 9
imp 135 262
imp 263 9
imp 248 264
imp 265 9
= 74 195
imp 267 9
all 268
imp 269 9
+ 200 72
= 13 271
imp 272 9
all 273
imp 274 9
imp 275 9
imp 270 276
imp 277 9
imp 278 9
imp 189 279
imp 280 9
imp 281 9
imp 22 282
imp 283 9
imp 284 9
all 285
imp 286 9
imp 287 9
all 288
imp 289 9
= 117 192
imp 291 9
imp 115 292
imp 293 9
imp 294 9
all 295
imp 296 9
imp 111 297
imp 298 9
imp 106 299
imp 300 9
= 32 3
imp 152 302
imp 301 303
imp 290 304
imp 266 305
imp 246 306
imp 220 307
all 308
all 309
all 310
all 311
all 312
all 313
imp 181 314
all 315
s 32
+ 317 3
= 318 13
imp 319 9
all 320
imp 321 9
imp 316 322
imp 177 323
imp 159 324
all 325
all 326
all 327"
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
+ 51 1
= 289 6
imp 290 89
all 291
imp 292 89
all 293
= 289 17
imp 295 89
all 296
imp 297 89
= 289 5
imp 299 89
all 300
imp 301 89
= 289 69
imp 303 89
all 304
imp 305 89
imp 302 306
imp 298 307
all 308
all 309
* 112 1
= 311 17
imp 312 89
all 313
imp 314 89
= 311 69
imp 316 89
all 317
imp 318 89
imp 315 319
all 320
all 321
all 322
imp 173 108
all 324
all 325
= 25 69
imp 327 89
all 328
imp 329 89
imp 302 330
all 331
all 332
= 8 112
imp 334 89
all 335
imp 336 89
= 59 17
imp 338 89
all 339
imp 340 89
imp 337 341
imp 302 342
all 343
imp 121 89
imp 344 345
imp 346 89
imp 347 89
imp 302 348
imp 349 89
imp 350 89
all 351
imp 352 89
all 353
all 354
s 112
= 7 356
imp 357 89
all 358
imp 359 89
* 356 1
+ 361 5
= 362 17
imp 363 89
all 364
imp 365 89
imp 366 89
imp 360 367
imp 368 89
imp 369 89
all 370
imp 371 89
all 372
all 373
* 238 1
+ 375 5
= 376 127
imp 377 89
all 378
imp 379 89
imp 380 89
imp 242 381
imp 382 89
imp 383 251
all 384
all 385
all 386
all 387
imp 251 89
all 389
imp 390 89
all 391
all 392
all 393
imp 302 197
all 395
* 5 5
* 5 397
s 398
= 58 399
imp 400 89
all 401
imp 402 89
imp 302 403
all 404
* 112 17
* 406 59
* 148 70
= 407 408
all 409
all 410
all 411
all 412
= 289 127
imp 414 89
all 415
imp 416 89
= 8 127
imp 418 89
all 419
imp 420 89
= 59 252
imp 422 89
all 423
imp 424 89
imp 421 425
imp 302 426
all 427
= 25 112
imp 429 89
all 430
imp 431 89
= 7 17
imp 433 89
all 434
imp 435 89
* 168 252
s 437
* 438 5
* 356 252
s 440
* 441 1
s 442
= 439 443
imp 444 89
all 445
imp 446 89
imp 447 89
all 448
imp 449 89
imp 436 450
imp 432 451
imp 428 452
imp 417 453
all 454
all 455
all 456
all 457
s 70
* 5 459
+ 460 1
* 17 461
s 462
s 69
* 464 459
= 463 465
all 466
all 467
all 468
= 59 112
imp 470 89
all 471
imp 472 89
imp 204 473
imp 302 474
all 475
= 7 112
imp 477 89
all 478
imp 479 89
* 6 127
s 481
* 482 1
* 356 127
s 484
* 485 17
s 486
= 483 487
imp 488 89
all 489
imp 490 89
imp 480 491
all 492
imp 493 89
all 494
imp 495 89
imp 476 496
imp 298 497
all 498
all 499
s 361
+ 406 5
* 501 502
+ 17 503
* 1 502
+ 505 17
* 506 356
+ 507 5
= 504 508
all 509
all 510
all 511
all 512
= 169 485
imp 514 89
all 515
imp 516 89
* 1 485
+ 518 17
= 252 519
imp 520 89
all 521
imp 522 89
imp 523 89
imp 517 524
imp 525 89
* 485 1
= 527 5
imp 528 89
all 529
imp 530 89
+ 252 5
= 532 519
imp 533 89
all 534
imp 535 89
imp 536 89
imp 517 537
imp 538 89
imp 531 539
imp 526 540
all 541
all 542
all 543
all 544
all 545
= 289 112
imp 547 89
all 548
imp 549 89
= 59 127
imp 551 89
all 552
imp 553 89
imp 337 554
imp 302 555
all 556
= 5 519
imp 558 89
all 559
imp 560 89
imp 561 89
imp 517 562
imp 563 89
= 169 252
imp 565 89
all 566
imp 567 89
v n6
* 168 569
s 570
= 7 571
imp 572 89
all 573
imp 574 89
v n7
* 1 571
+ 577 5
= 576 578
imp 579 89
all 580
imp 581 89
imp 582 89
imp 575 583
imp 584 89
= 112 578
imp 586 89
all 587
imp 588 89
imp 589 89
imp 575 590
imp 591 89
imp 585 592
imp 568 593
all 594
all 595
imp 596 89
imp 564 597
imp 598 89
imp 599 89
all 600
imp 601 89
imp 337 602
imp 557 603
imp 550 604
all 605
all 606
all 607
all 608
imp 251 421
all 610
all 611
all 612
all 613
imp 200 436
all 615
all 616
s 127
+ 618 1
s 252
= 619 620
imp 621 89
all 622
imp 623 89
* 618 5
+ 625 112
= 626 252
* 618 1
+ 628 17
= 629 252
imp 630 204
imp 627 631
imp 624 632
all 633
all 634
all 635
all 636
all 637
all 638
= 169 356
imp 640 89
all 641
imp 642 89
+ 361 17
= 644 127
imp 645 89
all 646
imp 647 89
imp 648 89
imp 643 649
imp 650 89
= 362 127
imp 652 89
all 653
imp 654 89
imp 655 89
imp 360 656
imp 657 89
imp 658 104
imp 651 659
all 660
all 661
all 662
all 663
imp 251 383
all 665
all 666
all 667
all 668
= 7 485
imp 670 89
all 671
imp 672 89
+ 518 5
= 252 674
imp 675 89
all 676
imp 677 89
imp 678 89
imp 673 679
imp 680 89
imp 681 104
imp 526 682
all 683
all 684
all 685
all 686
all 687
= 128 5
imp 689 89
all 690
imp 691 89
* 168 127
s 693
= 7 694
imp 695 89
all 696
imp 697 89
* 1 694
+ 699 5
= 112 700
imp 701 89
all 702
imp 703 89
imp 704 89
imp 698 705
imp 706 89
imp 585 707
imp 568 708
all 709
all 710
imp 711 89
all 712
imp 713 89
imp 692 714
imp 344 715
imp 302 716
all 717
all 718
all 719
all 720
+ 356 1
s 625
= 722 723
imp 724 89
all 725
imp 726 89
* 1 723
+ 728 112
= 17 729
imp 730 89
all 731
imp 732 89
imp 733 89
imp 727 734
imp 735 89
= 169 569
imp 737 89
all 738
imp 739 89
* 168 576
s 741
= 7 742
imp 743 89
all 744
imp 745 89
v n8
* 1 742
+ 748 5
= 747 749
imp 750 89
all 751
imp 752 89
imp 753 89
imp 746 754
imp 755 89
imp 756 251
imp 740 757
all 758
all 759
imp 760 89
imp 736 761
imp 762 89
imp 763 89
all 764
imp 765 89
imp 766 89
all 767
imp 768 89
all 769
all 770
all 771
all 772
* 168 747
s 774
= 7 775
imp 776 89
all 777
imp 778 89
v n9
* 1 775
+ 781 5
= 780 782
imp 783 89
all 784
imp 785 89
imp 786 89
imp 779 787
imp 788 89
imp 789 585
imp 568 790
all 791
all 792
= 169 112
imp 794 89
all 795
imp 796 89
= 252 700
imp 798 89
all 799
imp 800 89
imp 801 89
imp 698 802
imp 803 89
imp 804 585
imp 797 805
imp 793 806
all 807
all 808
all 809
all 810
all 811
all 812
all 813
* 5 576
s 815
+ 816 1
= 817 258
imp 818 89
all 819
imp 820 89
+ 263 815
= 127 822
imp 823 89
all 824
imp 825 89
imp 826 89
imp 821 827
imp 828 89
imp 251 829
imp 740 830
all 831
all 832
imp 736 89
imp 833 834
imp 835 89
imp 836 89
imp 232 837
imp 838 89
imp 839 89
all 840
imp 841 89
imp 842 89
all 843
imp 844 89
s 569
= 169 846
imp 847 89
all 848
imp 849 89
imp 850 830
all 851
all 852
* 112 252
s 854
+ 855 1
s 618
* 857 5
s 858
= 856 859
imp 860 89
all 861
imp 862 89
* 1 859
+ 864 854
= 17 865
imp 866 89
all 867
imp 868 89
imp 869 89
imp 863 870
imp 871 89
imp 872 89
imp 853 873
imp 874 89
imp 875 89
imp 232 876
imp 877 89
imp 878 89
all 879
imp 880 89
imp 881 89
all 882
imp 883 89
imp 845 884
all 885
all 886
all 887
imp 845 89
all 889
imp 890 89
all 891
all 892
+ 69 1
= 894 112
imp 895 89
imp 480 896
imp 897 89
imp 898 89
all 899
imp 900 89
imp 901 89
all 902
imp 903 89
imp 302 904
all 905
all 906
= 17 0
= 5 0
imp 908 909
= 7 127
imp 911 89
all 912
imp 913 89
+ 406 1
= 915 127
imp 916 89
imp 914 917
imp 918 89
imp 919 89
all 920
imp 921 89
imp 550 922
imp 923 89
imp 910 924
imp 925 89
imp 898 926
all 927
all 928
all 929
all 930
imp 909 191
imp 298 901
imp 933 89
imp 932 934
imp 935 89
imp 936 89
all 937
imp 938 89
all 939
all 940
= 1 112
imp 908 942
+ 311 5
= 944 127
imp 945 89
all 946
imp 947 89
imp 948 89
imp 480 949
imp 950 89
imp 550 951
imp 952 89
imp 943 953
imp 954 89
imp 898 955
all 956
all 957
all 958
all 959
= 1 17
imp 909 961
+ 70 5
= 963 112
imp 964 89
all 965
imp 966 89
imp 967 89
imp 436 968
imp 969 89
imp 298 970
imp 971 89
imp 962 972
imp 973 89
imp 974 89
all 975
imp 976 89
all 977
all 978
= 619 112
imp 980 89
all 981
imp 982 89
s 133
+ 984 1
= 985 135
imp 986 89
all 987
imp 988 89
imp 108 989
imp 983 990
all 991
all 992
all 993
all 994
* 17 6
= 722 996
imp 997 89
all 998
imp 999 89
imp 936 1000
imp 298 1001
all 1002
all 1003
all 1004
* 5 569
s 1006
+ 1007 1
= 1008 258
imp 1009 89
all 1010
imp 1011 89
+ 263 1006
= 127 1013
imp 1014 89
all 1015
imp 1016 89
imp 1017 89
imp 1012 1018
imp 1019 89
imp 251 1020
imp 236 1021
all 1022
all 1023
= 722 219
imp 1025 89
all 1026
imp 1027 89
+ 224 112
= 17 1029
imp 1030 89
all 1031
imp 1032 89
imp 1033 89
imp 1028 1034
imp 1035 89
imp 1036 89
imp 1024 1037
imp 1038 89
imp 1039 89
imp 232 1040
imp 1041 89
imp 1042 89
all 1043
imp 1044 89
imp 1045 89
all 1046
imp 1047 89
= 1 51
imp 1048 1049
all 1050
all 1051
= 722 859
imp 1053 89
all 1054
imp 1055 89
+ 864 112
= 17 1057
imp 1058 89
all 1059
imp 1060 89
imp 1061 89
imp 1056 1062
imp 1063 89
imp 1064 89
imp 853 1065
imp 1066 89
imp 1067 89
imp 232 1068
imp 1069 89
imp 1070 89
all 1071
imp 1072 89
imp 1073 89
all 1074
imp 1075 89
= 169 576
imp 1077 89
all 1078
imp 1079 89
* 5 747
s 1081
+ 1082 1
= 1083 258
imp 1084 89
all 1085
imp 1086 89
+ 263 1081
= 127 1088
imp 1089 89
all 1090
imp 1091 89
imp 1092 89
imp 1087 1093
imp 1094 89
imp 251 1095
imp 1080 1096
all 1097
all 1098
* 620 5
s 1100
= 722 1101
imp 1102 89
all 1103
imp 1104 89
* 1 1101
+ 1106 112
= 17 1107
imp 1108 89
all 1109
imp 1110 89
imp 1111 89
imp 1105 1112
imp 1113 89
imp 1114 89
imp 1099 1115
imp 1116 89
imp 1117 89
imp 232 1118
imp 1119 89
imp 1120 89
all 1121
imp 1122 89
imp 1123 89
all 1124
imp 1125 89
* 1 112
= 5 1127
imp 1128 89
imp 1126 1129
imp 1130 89
imp 1131 89
all 1132
imp 1133 89
imp 1076 1134
all 1135
all 1136
all 1137
imp 845 302
all 1139
all 1140
imp 302 1141
all 1142
= 722 252
imp 1144 89
all 1145
imp 1146 89
* 127 112
+ 1148 17
= 1149 252
imp 1150 89
imp 1147 1151
imp 1152 89
= 7 252
imp 1154 89
all 1155
imp 1156 89
* 127 5
+ 1158 1
= 1159 252
imp 1160 89
imp 1157 1161
imp 1162 89
= 112 5
= 17 1
imp 1165 89
imp 1164 1166
imp 1167 89
imp 1163 1168
imp 1153 1169
all 1170
all 1171
all 1172
all 1173
all 1174
all 1175
imp 955 898
imp 926 1177
imp 550 1178
all 1179
all 1180
all 1181
all 1182
imp 955 895
imp 926 1184
all 1185
all 1186
all 1187
all 1188
imp 908 191
+ 148 1
= 1191 127
imp 1192 89
imp 914 1193
imp 1194 89
imp 1195 89
all 1196
imp 1197 89
imp 550 1198
imp 1199 89
imp 1190 1200
imp 1201 89
imp 1202 104
imp 926 1203
all 1204
all 1205
all 1206
all 1207
= 112 0
imp 1209 909
= 147 252
imp 1211 89
imp 1157 1212
imp 1213 89
imp 1214 89
all 1215
imp 1216 89
imp 417 1217
imp 1218 89
imp 1210 1219
imp 1220 89
= 1191 17
imp 1222 89
imp 914 1223
imp 1224 89
imp 1225 89
all 1226
imp 1227 89
imp 550 1228
imp 1229 89
imp 1190 1230
imp 1231 89
= 406 0
imp 1233 191
= 289 1148
imp 1235 89
all 1236
imp 1237 89
* 252 127
= 7 1239
imp 1240 89
all 1241
imp 1242 89
* 1148 5
+ 1244 1
= 1245 252
imp 1246 89
imp 1243 1247
imp 1248 89
imp 1249 89
all 1250
imp 1251 89
imp 1238 1252
imp 1253 89
imp 1234 1254
imp 1255 89
imp 1232 1256
imp 1221 1257
imp 550 1258
imp 417 1259
all 1260
all 1261
all 1262
all 1263
all 1264
s 146
+ 1266 1
= 1267 148
imp 1268 89
all 1269
imp 1270 89
imp 108 1271
imp 298 1272
imp 983 1273
all 1274
all 1275
all 1276
all 1277
all 896
imp 1279 89
imp 936 1280
all 1281
all 1282
all 1283
= 5 112
imp 908 1285
+ 311 17
= 1287 127
imp 1288 89
all 1289
imp 1290 89
imp 1291 89
imp 797 1292
imp 1293 89
imp 550 1294
imp 1295 89
imp 1286 1296
imp 1297 89
imp 955 104
imp 1298 1299
all 1300
all 1301
all 1302
all 1303
= 619 1101
imp 1305 89
all 1306
imp 1307 89
+ 1106 127
= 17 1309
imp 1310 89
all 1311
imp 1312 89
imp 1313 89
imp 1308 1314
imp 1315 89
imp 1316 89
imp 1099 1317
imp 1318 89
imp 1319 89
imp 232 1320
imp 1321 89
imp 1322 89
all 1323
imp 1324 89
imp 1325 89
all 1326
imp 1327 89
imp 1126 104
imp 1328 1329
all 1330
all 1331
all 1332
all 1333
* 5 780
s 1335
+ 1336 1
= 1337 258
imp 1338 89
all 1339
imp 1340 89
+ 263 1335
= 127 1342
imp 1343 89
all 1344
imp 1345 89
imp 1346 89
imp 1341 1347
imp 1348 89
imp 251 1349
imp 740 1350
all 1351
all 1352
imp 1353 834
imp 1354 89
imp 1355 89
imp 232 1356
imp 1357 89
imp 1358 89
all 1359
imp 1360 89
imp 1361 89
all 1362
imp 1363 89
+ 747 569
= 169 1365
imp 1366 89
all 1367
imp 1368 89
imp 1369 1350
all 1370
all 1371
* 252 112
s 1373
+ 1374 1
+ 569 127
s 1376
* 1377 5
s 1378
= 1375 1379
imp 1380 89
all 1381
imp 1382 89
* 1 1379
+ 1384 1373
= 17 1385
imp 1386 89
all 1387
imp 1388 89
imp 1389 89
imp 1383 1390
imp 1391 89
imp 1392 89
imp 1372 1393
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
imp 1364 1404
all 1405
all 1406
imp 845 1407
all 1408
all 1409
all 1410
v n12
= 169 1412
imp 1413 89
all 1414
imp 1415 89
* 5 216
s 1417
+ 1418 1
= 1419 258
imp 1420 89
all 1421
imp 1422 89
+ 263 1417
= 127 1424
imp 1425 89
all 1426
imp 1427 89
imp 1428 89
imp 1423 1429
imp 1430 89
imp 251 1431
imp 1416 1432
all 1433
all 1434
s 747
+ 1436 1
v n10
s 1438
* 1439 5
s 1440
= 1437 1441
imp 1442 89
all 1443
imp 1444 89
* 1 1441
+ 1446 747
= 17 1447
imp 1448 89
all 1449
imp 1450 89
imp 1451 89
imp 1445 1452
imp 1453 89
imp 1454 89
imp 1435 1455
imp 1456 89
imp 1457 89
imp 232 1458
imp 1459 89
imp 1460 89
all 1461
imp 1462 89
imp 1463 89
all 1464
imp 1465 89
= 252 0
= 127 0
imp 1467 1468
= 289 569
imp 1470 89
all 1471
imp 1472 89
= 7 576
imp 1474 89
all 1475
imp 1476 89
* 569 252
+ 1478 1
= 1479 780
imp 1480 89
imp 1477 1481
imp 1482 89
imp 1483 89
all 1484
imp 1485 89
imp 1473 1486
imp 1487 89
imp 1469 1488
imp 1489 89
v n11
= 169 1491
imp 1492 89
all 1493
imp 1494 89
imp 1495 1432
all 1496
all 1497
+ 846 1
s 780
* 1500 5
s 1501
= 1499 1502
imp 1503 89
all 1504
imp 1505 89
* 1 1502
+ 1507 569
= 17 1508
imp 1509 89
all 1510
imp 1511 89
imp 1512 89
imp 1506 1513
imp 1514 89
imp 1515 89
imp 1498 1516
imp 1517 89
imp 1518 89
imp 232 1519
imp 1520 89
imp 1521 89
all 1522
imp 1523 89
imp 1524 89
all 1525
imp 1526 89
imp 1209 908
+ 1148 1
= 1529 252
imp 1530 89
imp 1157 1531
imp 1532 89
imp 1533 89
all 1534
imp 1535 89
imp 417 1536
imp 1537 89
imp 1528 1538
imp 1539 89
+ 1412 1491
= 169 1541
imp 1542 89
all 1543
imp 1544 89
imp 1545 1432
all 1546
all 1547
+ 1438 780
s 1549
* 1550 5
s 1551
= 619 1552
imp 1553 89
all 1554
imp 1555 89
* 1 1552
+ 1557 127
= 17 1558
imp 1559 89
all 1560
imp 1561 89
imp 1562 89
imp 1556 1563
imp 1564 89
imp 1565 89
imp 1548 1566
imp 1567 89
imp 1568 89
imp 232 1569
imp 1570 89
imp 1571 89
all 1572
imp 1573 89
imp 1574 89
all 1575
imp 1576 89
= 894 780
imp 1578 89
imp 480 1579
imp 1580 89
imp 1581 89
all 1582
imp 1583 89
imp 298 1584
imp 1585 89
imp 932 1586
imp 1587 89
imp 1588 1165
imp 1577 1589
imp 1540 1590
imp 1527 1591
imp 1490 1592
imp 1466 1593
all 1594
all 1595
all 1596
all 1597
all 1598
all 1599
all 1600
all 1601
all 1602
= 169 747
imp 1604 89
all 1605
imp 1606 89
imp 1607 1432
all 1608
all 1609
+ 620 1
* 846 5
s 1612
= 1611 1613
imp 1614 89
all 1615
imp 1616 89
* 1 1613
+ 1618 252
= 17 1619
imp 1620 89
all 1621
imp 1622 89
imp 1623 89
imp 1617 1624
imp 1625 89
imp 1626 89
imp 1610 1627
imp 1628 89
imp 1629 89
imp 232 1630
imp 1631 89
imp 1632 89
all 1633
imp 1634 89
imp 1635 89
all 1636
imp 1637 89
= 915 569
imp 1639 89
imp 914 1640
imp 1641 89
imp 1642 89
all 1643
imp 1644 89
imp 550 1645
imp 1646 89
imp 910 1647
imp 1648 89
= 1191 252
imp 1650 89
imp 914 1651
imp 1652 89
imp 1653 89
all 1654
imp 1655 89
imp 550 1656
imp 1657 89
imp 1190 1658
imp 1659 89
v n15
+ 1661 1491
= 169 1662
imp 1663 89
all 1664
imp 1665 89
imp 1666 1432
all 1667
all 1668
v n13
+ 1670 780
s 1671
* 1672 5
s 1673
= 1437 1674
imp 1675 89
all 1676
imp 1677 89
* 1 1674
+ 1679 747
= 17 1680
imp 1681 89
all 1682
imp 1683 89
imp 1684 89
imp 1678 1685
imp 1686 89
imp 1687 89
imp 1669 1688
imp 1689 89
imp 1690 89
imp 232 1691
imp 1692 89
imp 1693 89
all 1694
imp 1695 89
imp 1696 89
all 1697
imp 1698 89
= 1479 1670
imp 1700 89
imp 1477 1701
imp 1702 89
imp 1703 89
all 1704
imp 1705 89
imp 1473 1706
imp 1707 89
imp 1469 1708
imp 1709 89
= 216 0
= 112 127
imp 1711 1712
= 289 216
imp 1714 89
all 1715
imp 1716 89
= 619 216
imp 1718 89
all 1719
imp 1720 89
* 216 1
+ 1722 127
= 1723 252
imp 1724 89
all 1725
imp 1726 89
imp 1727 89
imp 1721 1728
imp 1729 89
imp 1717 1730
imp 1731 89
imp 1713 1732
imp 1733 89
= 1611 1674
imp 1735 89
all 1736
imp 1737 89
+ 1679 252
= 17 1739
imp 1740 89
all 1741
imp 1742 89
imp 1743 89
imp 1738 1744
imp 1745 89
imp 1746 89
imp 1669 1747
imp 1748 89
imp 1749 89
imp 232 1750
imp 1751 89
imp 1752 89
all 1753
imp 1754 89
imp 1755 89
all 1756
imp 1757 89
= 915 1412
imp 1759 89
imp 914 1760
imp 1761 89
imp 1762 89
all 1763
imp 1764 89
imp 550 1765
imp 1766 89
imp 910 1767
imp 1768 89
= 1 5
imp 1711 1770
= 7 216
imp 1772 89
all 1773
imp 1774 89
+ 1722 5
= 1776 17
imp 1777 89
all 1778
imp 1779 89
imp 1780 89
imp 1775 1781
imp 1782 89
imp 1717 1783
imp 1784 89
imp 1771 1785
imp 1786 89
= 112 1
imp 1787 1788
imp 1769 1789
imp 1758 1790
imp 1734 1791
imp 1710 1792
imp 1699 1793
all 1794
all 1795
all 1796
all 1797
all 1798
all 1799
all 1800
= 1437 1502
imp 1802 89
all 1803
imp 1804 89
+ 1507 747
= 17 1806
imp 1807 89
all 1808
imp 1809 89
imp 1810 89
imp 1805 1811
imp 1812 89
imp 1813 89
imp 1498 1814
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
= 1611 1502
imp 1826 89
all 1827
imp 1828 89
+ 1507 252
= 17 1830
imp 1831 89
all 1832
imp 1833 89
imp 1834 89
imp 1829 1835
imp 1836 89
imp 1837 89
imp 1498 1838
imp 1839 89
imp 1840 89
imp 232 1841
imp 1842 89
imp 1843 89
all 1844
imp 1845 89
imp 1846 89
all 1847
imp 1848 89
= 915 747
imp 1850 89
imp 914 1851
imp 1852 89
imp 1853 89
all 1854
imp 1855 89
imp 550 1856
imp 1857 89
imp 910 1858
imp 1859 89
imp 1860 1789
imp 1849 1861
imp 1734 1862
imp 1490 1863
imp 1825 1864
all 1865
all 1866
all 1867
all 1868
all 1869
all 1870
all 1871
imp 1801 1872
imp 1660 1873
imp 1649 1874
imp 1638 1875
all 1876
all 1877
all 1878
all 1879
all 1880
all 1881
= 169 51
imp 1883 89
all 1884
imp 1885 89
imp 1886 272
all 1887
all 1888
* 216 5
s 1890
= 722 1891
imp 1892 89
all 1893
imp 1894 89
* 1 1891
+ 1896 112
= 17 1897
imp 1898 89
all 1899
imp 1900 89
imp 1901 89
imp 1895 1902
imp 1903 89
imp 1904 89
imp 1889 1905
imp 1906 89
imp 1907 89
imp 232 1908
imp 1909 89
imp 1910 89
all 1911
imp 1912 89
imp 1913 89
all 1914
imp 1915 89
all 1916
= 25 51
imp 1918 89
all 1919
imp 1920 89
= 0 0
imp 1921 1922
imp 191 1922
= 217 17
imp 1925 89
all 1926
imp 1927 89
imp 236 830
all 1929
all 1930
imp 1931 1037
imp 1932 89
imp 1933 89
imp 232 1934
imp 1935 89
imp 1936 89
all 1937
imp 1938 89
imp 1939 89
all 1940
imp 1941 89
* 5 112
= 169 1943
imp 1944 89
all 1945
imp 1946 89
imp 1947 89
imp 204 1948
imp 1949 89
imp 1950 89
imp 1942 1951
imp 1952 89
imp 1953 89
all 1954
imp 1955 89
imp 302 1956
imp 1928 1957
imp 1958 89
imp 1924 1959
imp 1960 89
imp 1961 89
imp 1923 1962
imp 1963 89
imp 436 1964
all 1965
all 1966
= 217 112
imp 1968 89
all 1969
imp 1970 89
= 113 51
imp 1972 89
all 1973
imp 1974 89
imp 1975 191
imp 740 1096
all 1977
all 1978
imp 1979 834
imp 1980 89
imp 1981 89
imp 232 1982
imp 1983 89
imp 1984 89
all 1985
imp 1986 89
imp 1987 89
all 1988
imp 1989 89
* 5 127
= 722 1991
imp 1992 89
all 1993
imp 1994 89
imp 1995 89
imp 337 1996
imp 1997 89
imp 1998 89
imp 1990 1999
imp 2000 89
imp 2001 89
all 2002
imp 2003 89
imp 298 2004
imp 1971 2005
imp 2006 89
imp 932 2007
imp 2008 89
imp 2009 89
imp 1976 2010
imp 2011 89
imp 2012 2004
imp 298 2013
imp 1971 2014
all 2015
all 2016
all 2017
imp 186 89
imp 2019 204
all 2020
all 2021
= 217 127
imp 2023 89
all 2024
imp 2025 89
= 128 51
imp 2027 89
all 2028
imp 2029 89
imp 2030 909
imp 1080 1350
all 2032
all 2033
imp 2034 1115
imp 2035 89
imp 2036 89
imp 232 2037
imp 2038 89
imp 2039 89
all 2040
imp 2041 89
imp 2042 89
all 2043
imp 2044 89
= 619 253
imp 2046 89
all 2047
imp 2048 89
imp 2049 89
imp 421 2050
imp 2051 89
imp 2052 89
imp 2045 2053
imp 2054 89
imp 2055 89
all 2056
imp 2057 89
imp 550 2058
imp 2026 2059
imp 2060 89
imp 910 2061
imp 2062 89
imp 2063 89
imp 2031 2064
imp 2065 89
imp 1995 2066
imp 337 2067
imp 1990 2068
imp 550 2069
imp 2026 2070
all 2071
all 2072
all 2073
all 2074
imp 1975 909
imp 191 909
= 169 1991
imp 2078 89
all 2079
imp 2080 89
imp 2081 89
imp 204 2082
imp 2083 89
imp 2084 89
imp 1126 2085
imp 2086 89
imp 2087 89
all 2088
imp 2089 89
imp 302 2090
imp 1971 2091
imp 2092 89
imp 2077 2093
imp 2094 89
imp 2095 89
imp 2076 2096
imp 2097 89
imp 845 2098
imp 1971 2099
all 2100
all 2101
all 2102
= 217 5
imp 2104 89
all 2105
imp 2106 89
= 6 0
imp 2108 191
= 289 168
imp 2110 89
all 2111
imp 2112 89
= 8 356
imp 2114 89
all 2115
imp 2116 89
s 356
+ 2118 1
= 2119 1991
imp 2120 89
all 2121
imp 2122 89
imp 2123 89
imp 2117 2124
imp 2125 89
imp 2126 89
imp 1990 2127
imp 2128 89
imp 2129 89
all 2130
imp 2131 89
imp 2113 2132
imp 1971 2133
imp 2134 89
imp 2109 2135
imp 2136 89
imp 2137 89
imp 1976 2138
imp 2139 89
imp 2140 89
all 2141
imp 2142 89
all 2143
imp 2107 2144
all 2145
= 8 51
imp 2147 89
all 2148
imp 2149 89
imp 2150 1922
imp 1922 1922
= 289 0
imp 2153 89
all 2154
imp 2155 89
= 8 0
imp 2157 89
all 2158
imp 2159 89
* 5 17
= 289 2161
imp 2162 89
all 2163
imp 2164 89
imp 2165 89
imp 2160 2166
imp 2167 89
imp 2168 89
imp 1048 2169
imp 2170 89
imp 2171 89
all 2172
imp 2173 89
imp 2156 2174
imp 2107 2175
imp 2176 89
imp 2152 2177
imp 2178 89
imp 2179 89
imp 2151 2180
imp 2181 89
all 2182
imp 1921 1964
all 2184
all 2185
imp 2012 89
all 2187
imp 2188 89
all 2189
all 2190
imp 1711 1049
= 1776 51
imp 2193 89
all 2194
imp 2195 89
imp 2196 89
imp 1775 2197
imp 2198 89
imp 1717 2199
imp 2200 89
imp 2192 2201
imp 2202 89
imp 2203 1049
all 2204
= 70 5
imp 2206 89
all 2207
imp 2208 89
imp 192 108
imp 2209 2210
all 2211
all 2212
imp 1607 1350
all 2214
all 2215
= 619 1613
imp 2217 89
all 2218
imp 2219 89
+ 1618 127
= 17 2221
imp 2222 89
all 2223
imp 2224 89
imp 2225 89
imp 2220 2226
imp 2227 89
imp 2228 89
imp 2216 2229
imp 2230 89
imp 2231 89
imp 232 2232
imp 2233 89
imp 2234 89
all 2235
imp 2236 89
imp 2237 89
all 2238
imp 2239 89
imp 2045 2209
imp 2240 2241
imp 132 2242
all 2243
all 2244
all 2245
all 2246
all 2247
= 289 252
imp 2249 89
all 2250
imp 2251 89
imp 2045 108
imp 2240 2253
imp 132 2254
imp 2252 2255
all 2256
all 2257
all 2258
all 2259
all 2260
= 217 252
imp 2262 89
all 2263
imp 2264 89
+ 252 1
= 2266 51
imp 2267 89
all 2268
imp 2269 89
imp 2270 908
* 5 1438
s 2272
+ 2273 1
= 2274 258
imp 2275 89
all 2276
imp 2277 89
+ 263 2272
= 127 2279
imp 2280 89
all 2281
imp 2282 89
imp 2283 89
imp 2278 2284
imp 2285 89
imp 251 2286
imp 1607 2287
all 2288
all 2289
= 722 1613
imp 2291 89
all 2292
imp 2293 89
+ 1618 112
= 17 2295
imp 2296 89
all 2297
imp 2298 89
imp 2299 89
imp 2294 2300
imp 2301 89
imp 2302 89
imp 2290 2303
imp 2304 89
imp 2305 89
imp 232 2306
imp 2307 89
imp 2308 89
all 2309
imp 2310 89
imp 2311 89
all 2312
imp 2313 89
= 8 252
imp 2315 89
all 2316
imp 2317 89
= 1611 1006
imp 2319 89
all 2320
imp 2321 89
imp 2322 89
imp 2318 2323
imp 2324 89
imp 2325 89
imp 2314 2326
imp 2327 89
imp 2328 89
all 2329
imp 2330 89
imp 417 2331
imp 2265 2332
imp 2333 89
imp 1528 2334
imp 2335 89
imp 2336 89
imp 2271 2337
imp 2338 89
= 722 17
imp 2340 89
all 2341
imp 2342 89
= 619 5
imp 2344 89
all 2345
imp 2346 89
imp 1364 2347
imp 2343 2348
imp 2339 2349
imp 417 2350
imp 2265 2351
all 2352
all 2353
all 2354
all 2355
all 2356
imp 421 432
imp 1364 2358
imp 2339 2359
imp 2265 2360
all 2361
all 2362
all 2363
all 2364
all 2365
imp 2265 2350
all 2367
all 2368
all 2369
all 2370
all 2371
all 1193
imp 2373 89
imp 204 2374
imp 2374 204
imp 2376 89
imp 2375 2377
imp 2378 89
imp 926 2379
imp 550 2380
all 2381
all 2382
all 2383
all 2384
imp 1364 421
imp 432 2386
imp 2339 2387
imp 417 2388
imp 2265 2389
all 2390
all 2391
all 2392
all 2393
all 2394
imp 2160 191
all 2396
imp 2012 191
imp 1975 2398
all 2399
all 2400
all 2401
all 2389
all 2403
all 2404
all 2405
all 2406
imp 909 89
= 217 51
imp 2409 89
all 2410
imp 2411 89
imp 2412 191
= 217 216
imp 2414 89
all 2415
imp 2416 89
imp 740 1432
all 2418
all 2419
imp 2420 834
imp 2421 89
imp 2422 89
imp 232 2423
imp 2424 89
imp 2425 89
all 2426
imp 2427 89
imp 2428 89
all 2429
imp 2430 89
= 722 1417
imp 2432 89
all 2433
imp 2434 89
imp 2435 89
imp 337 2436
imp 2437 89
imp 2438 89
imp 2431 2439
imp 2440 89
imp 2441 89
all 2442
imp 2443 89
imp 298 2444
imp 2417 2445
imp 2446 89
imp 932 2447
imp 2448 89
imp 2449 89
imp 2413 2450
imp 2451 89
= 915 252
imp 2453 89
imp 914 2454
imp 2455 89
imp 2456 89
all 2457
imp 2458 89
imp 550 2459
imp 2460 89
imp 910 2461
imp 2462 89
imp 1787 1049
imp 2463 2464
imp 1638 2465
all 2466
all 2467
all 2468
imp 2452 2469
imp 2408 2470
all 2471
all 2472
imp 1787 191
imp 2463 2474
imp 1638 2475
all 2476
all 2477
all 2478
all 2479
imp 2480 191
all 2481
= 963 0
imp 2483 89
all 2484
imp 2485 89
imp 2486 89
imp 436 2487
imp 2488 89
imp 298 2489
imp 2490 89
imp 932 2491
imp 2492 89
imp 2493 191
all 2494
all 2495
= 894 0
imp 2497 89
imp 480 2498
imp 2499 89
imp 2500 89
all 2501
imp 2502 89
imp 298 2503
imp 2504 89
imp 932 2505
imp 2506 89
imp 2507 191
all 2508
all 2509
= 1479 0
imp 2511 89
imp 1477 2512
imp 2513 89
imp 2514 89
all 2515
imp 2516 89
imp 1473 2517
imp 2518 89
imp 1469 2519
imp 2520 89
imp 2521 1863
imp 1825 2522
all 2523
all 2524
all 2525
all 2526
all 2527
all 2528
all 2529
= 0 1
imp 2530 2531
all 2532
imp 1872 104
all 2534
all 2535
imp 2431 89
all 2537
imp 2538 89
hyp
spec 892 216 2540
spec 2539 1 2541
= 894 252
imp 2543 89
imp 480 2544
imp 2545 89
imp 2546 89
all 2547
imp 2548 89
imp 298 2549
imp 2550 89
imp 932 2551
imp 2552 89
imp 2553 89
all 2554
= 894 569
imp 2556 89
imp 480 2557
imp 2558 89
imp 2559 89
all 2560
imp 2561 89
imp 298 2562
imp 2563 89
imp 932 2564
imp 2565 89
imp 2566 89
all 2567
imp 2568 89
spec 940 112 2540
spec 2569 1 2570
= 1611 127
imp 2572 89
all 2573
imp 2574 89
imp 1787 89
all 2576
spec 978 1 2540
spec 977 216 2578
= 1499 252
imp 2580 89
all 2581
imp 2582 89
imp 1209 191
= 1159 569
imp 2585 89
imp 1157 2586
imp 2587 89
imp 2588 89
all 2589
imp 2590 89
imp 417 2591
imp 2592 89
imp 2584 2593
imp 2594 89
imp 2595 89
all 2596
= 894 576
imp 2598 89
imp 480 2599
imp 2600 89
imp 2601 89
all 2602
imp 2603 89
imp 298 2604
imp 2605 89
imp 932 2606
imp 2607 89
imp 2608 89
all 2609
imp 2610 89
spec 940 127 2540
spec 2611 17 2612
s 576
+ 2614 1
= 2615 569
imp 2616 89
all 2617
imp 2618 89
= 1437 576
imp 2620 89
all 2621
imp 2622 89
* 252 216
= 2624 0
imp 2625 191
* 569 216
= 289 2627
imp 2628 89
all 2629
imp 2630 89
* 576 216
= 7 2632
imp 2633 89
all 2634
imp 2635 89
* 2627 5
+ 2637 1
= 2638 780
imp 2639 89
imp 2636 2640
imp 2641 89
imp 2642 89
all 2643
imp 2644 89
imp 2631 2645
imp 2646 89
imp 2626 2647
imp 2648 89
imp 2649 89
all 2650
= 894 1438
imp 2652 89
imp 480 2653
imp 2654 89
imp 2655 89
all 2656
imp 2657 89
imp 298 2658
imp 2659 89
imp 932 2660
imp 2661 89
imp 2662 89
all 2663
imp 2664 89
* 127 216
spec 940 576 2540
spec 2665 2666 2667
+ 1500 1
= 2669 747
imp 2670 89
all 2671
imp 2672 89
= 2627 0
imp 2674 191
= 289 2632
imp 2676 89
all 2677
imp 2678 89
* 747 216
= 7 2680
imp 2681 89
all 2682
imp 2683 89
* 2632 5
+ 2685 1
= 2686 780
imp 2687 89
imp 2684 2688
imp 2689 89
imp 2690 89
all 2691
imp 2692 89
imp 2679 2693
imp 2694 89
imp 2675 2695
imp 2696 89
imp 2697 89
all 2698
spec 2665 2624 2667
+ 1439 1
= 2701 780
imp 2702 89
all 2703
imp 2704 89
* 576 846
+ 2706 1
= 2707 780
imp 2708 89
all 2709
imp 2710 89
= 2701 2706
imp 2712 89
all 2713
imp 2714 89
s 1491
+ 2716 1
* 747 2614
= 2717 2718
imp 2719 89
all 2720
imp 2721 89
+ 2718 1
= 2723 5
imp 2724 89
all 2725
imp 2726 89
= 2717 5
imp 2728 89
all 2729
imp 2730 89
imp 2727 2731
imp 2722 2732
s 1412
+ 2734 1
= 2735 17
imp 2736 89
all 2737
imp 2738 89
= 2735 5
imp 2740 89
all 2741
imp 2742 89
imp 108 2743
imp 2739 2744
all 2745
* 569 620
spec 125 1500 2540
spec 2746 2747 2748
spec 2733 747 2749
= 569 0
imp 2751 1467
= 289 576
imp 2753 89
all 2754
imp 2755 89
= 7 747
imp 2757 89
all 2758
imp 2759 89
* 576 569
+ 2761 1
= 2762 1438
imp 2763 89
imp 2760 2764
imp 2765 89
imp 2766 89
all 2767
imp 2768 89
imp 2756 2769
imp 2770 89
imp 2752 2771
imp 2772 89
= 289 747
imp 2774 89
all 2775
imp 2776 89
= 576 0
imp 2778 191
= 7 780
imp 2780 89
all 2781
imp 2782 89
* 747 5
+ 2784 1
= 2785 1491
imp 2786 89
imp 2783 2787
imp 2788 89
imp 2789 89
all 2790
imp 2791 89
imp 2777 2792
imp 2793 89
imp 2779 2794
imp 2795 89
* 747 6
= 2717 2797
imp 2798 89
all 2799
imp 2800 89
imp 2796 2801
imp 2777 2802
= 894 1412
imp 2804 89
imp 480 2805
imp 2806 89
imp 2807 89
all 2808
imp 2809 89
imp 298 2810
imp 2811 89
imp 932 2812
imp 2813 89
= 2735 996
imp 2815 89
all 2816
imp 2817 89
imp 2814 2818
imp 298 2819
all 2820
spec 1004 780 2540
spec 2821 569 2822
spec 2803 252 2823
= 2669 1441
imp 2825 89
all 2826
imp 2827 89
+ 1446 780
= 17 2829
imp 2830 89
all 2831
imp 2832 89
imp 2833 89
imp 2828 2834
imp 2835 89
imp 2836 89
imp 1435 2837
imp 2838 89
imp 2839 89
imp 232 2840
imp 2841 89
imp 2842 89
all 2843
imp 2844 89
imp 2845 89
all 2846
imp 2847 89
= 169 1670
imp 2849 89
all 2850
imp 2851 89
imp 2852 1432
all 2853
all 2854
* 2716 5
s 2856
= 722 2857
imp 2858 89
all 2859
imp 2860 89
* 1 2857
+ 2862 112
= 17 2863
imp 2864 89
all 2865
imp 2866 89
imp 2867 89
imp 2861 2868
imp 2869 89
imp 2870 89
imp 2855 2871
imp 2872 89
imp 2873 89
imp 232 2874
imp 2875 89
imp 2876 89
all 2877
imp 2878 89
imp 2879 89
all 2880
imp 2881 89
imp 2882 302
imp 2431 302
all 2884
spec 1142 216 2540
spec 293 51 2540
mp 1717 2886 2887
spec 2885 576 2888
spec 2883 569 2889
mp 2848 2890 2540
mp 2756 2824 2891
mp 2773 2892 2540
mp 2715 2750 2893
* 576 127
+ 2895 1
= 2896 780
imp 2897 89
all 2898
imp 2899 89
= 2707 2895
imp 2901 89
all 2902
imp 2903 89
* 747 252
= 2723 2905
imp 2906 89
all 2907
imp 2908 89
+ 2905 1
= 2910 5
imp 2911 89
all 2912
imp 2913 89
imp 2914 2727
imp 2909 2915
* 780 1436
+ 2917 1
= 2918 17
imp 2919 89
all 2920
imp 2921 89
= 2918 5
imp 2923 89
all 2924
imp 2925 89
imp 108 2926
imp 2922 2927
all 2928
* 569 112
spec 125 2747 2540
spec 2929 2930 2931
spec 2916 747 2932
= 1499 127
imp 2934 89
all 2935
imp 2936 89
+ 576 1
= 2938 576
imp 2939 89
all 2940
imp 2941 89
+ 747 1
= 2943 747
imp 2944 89
all 2945
imp 2946 89
= 2615 5
imp 2948 89
all 2949
imp 2950 89
= 2723 2784
imp 2952 89
all 2953
imp 2954 89
imp 2951 2955
imp 2947 2956
+ 780 1
= 2958 780
imp 2959 89
all 2960
imp 2961 89
* 780 17
+ 2963 1
* 780 5
= 2964 2965
imp 2966 89
all 2967
imp 2968 89
imp 108 2969
imp 2962 2970
all 2971
+ 1438 1
= 2973 112
imp 2974 89
all 2975
imp 2976 89
* 1438 17
+ 2978 1
= 2979 148
imp 2980 89
all 2981
imp 2982 89
imp 108 2983
imp 2977 2984
all 2985
all 2986
spec 157 569 2540
spec 2987 569 2988
spec 2972 620 2989
spec 2957 112 2990
spec 92 569 2540
mp 2942 2991 2992
+ 1722 51
= 1 127
= 127 1
+ 1722 17
+ 1890 1
+ 1890 51
= 2998 2999
= 17 112
imp 1711 3001
= 722 216
imp 3003 89
all 3004
imp 3005 89
+ 1722 112
= 3007 127
imp 3008 89
all 3009
imp 3010 89
imp 3011 89
imp 3006 3012
imp 3013 89
imp 1717 3014
imp 3015 89
imp 3002 3016
imp 3017 89
imp 2751 1209
imp 2760 2898
imp 3020 89
imp 3021 89
all 3022
imp 3023 89
imp 2756 3024
imp 3025 89
imp 3019 3026
imp 3027 89
= 2701 2857
imp 3029 89
all 3030
imp 3031 89
+ 2862 1438
= 17 3033
imp 3034 89
all 3035
imp 3036 89
imp 3037 89
imp 3032 3038
imp 3039 89
imp 3040 89
imp 2855 3041
imp 3042 89
imp 3043 89
imp 232 3044
imp 3045 89
imp 3046 89
all 3047
imp 3048 89
imp 3049 89
all 3050
imp 3051 89
imp 2778 1468
= 2910 1438
imp 3054 89
imp 2783 3055
imp 3056 89
imp 3057 89
all 3058
imp 3059 89
imp 2777 3060
imp 3061 89
imp 3053 3062
imp 3063 89
imp 1711 2995
= 1776 252
imp 3066 89
all 3067
imp 3068 89
imp 3069 89
imp 1775 3070
imp 3071 89
imp 1717 3072
imp 3073 89
imp 3065 3074
imp 3075 89
imp 3076 1049
imp 3064 3077
imp 3052 3078
v n14
= 169 3080
imp 3081 89
all 3082
imp 3083 89
imp 3084 1432
all 3085
all 3086
* 2734 5
s 3088
= 2717 3089
imp 3090 89
all 3091
imp 3092 89
* 1 3089
+ 3094 1491
= 17 3095
imp 3096 89
all 3097
imp 3098 89
imp 3099 89
imp 3093 3100
imp 3101 89
imp 3102 89
imp 3087 3103
imp 3104 89
imp 3105 89
imp 232 3106
imp 3107 89
imp 3108 89
all 3109
imp 3110 89
imp 3111 89
all 3112
imp 3113 89
= 747 0
imp 3115 909
= 289 780
imp 3117 89
all 3118
imp 3119 89
= 7 1438
imp 3121 89
all 3122
imp 3123 89
= 2964 1491
imp 3125 89
imp 3124 3126
imp 3127 89
imp 3128 89
all 3129
imp 3130 89
imp 3120 3131
imp 3132 89
imp 3116 3133
imp 3134 89
imp 3135 2464
imp 3114 3136
all 3137
= 169 1661
imp 3139 89
all 3140
imp 3141 89
imp 3142 1432
all 3143
all 3144
s 1670
* 3146 5
s 3147
= 1611 3148
imp 3149 89
all 3150
imp 3151 89
* 1 3148
+ 3153 252
= 17 3154
imp 3155 89
all 3156
imp 3157 89
imp 3158 89
imp 3152 3159
imp 3160 89
imp 3161 89
imp 3145 3162
imp 3163 89
imp 3164 89
imp 232 3165
imp 3166 89
imp 3167 89
all 3168
imp 3169 89
imp 3170 89
all 3171
imp 3172 89
imp 1769 2464
imp 3173 3174
all 3175
all 3176
spec 3177 569 2540
spec 3138 112 3178
spec 3079 17 3179
mp 2848 3180 2540
mp 3028 3181 2540
mp 3018 3182 2540
refl 17
law 3184
subst 942 17 51 3183 3185
refl 2994
law 3187
subst 3000 51 17 3186 3188
+ 1890 112
= 1 3190
imp 1711 191
= 2998 127
imp 3193 89
imp 1775 3194
imp 3195 89
imp 3196 89
all 3197
imp 3198 89
imp 1717 3199
imp 3200 89
imp 3192 3201
imp 3202 89
imp 1711 909
* 216 17
+ 3205 1
= 3206 252
imp 3207 89
imp 1775 3208
imp 3209 89
imp 3210 89
all 3211
imp 3212 89
imp 1717 3213
imp 3214 89
imp 3204 3215
imp 3216 89
imp 3076 3193
imp 3217 3218
= 3206 569
imp 3220 89
imp 1775 3221
imp 3222 89
imp 3223 89
all 3224
imp 3225 89
imp 1717 3226
imp 3227 89
imp 3204 3228
imp 3229 89
= 1 252
imp 1711 3231
= 1776 569
imp 3233 89
all 3234
imp 3235 89
imp 3236 89
imp 1775 3237
imp 3238 89
imp 1717 3239
imp 3240 89
imp 3232 3241
imp 3242 89
= 2998 252
imp 3243 3244
imp 3230 3245
all 3246
= 915 576
imp 3248 89
imp 914 3249
imp 3250 89
imp 3251 89
all 3252
imp 3253 89
imp 550 3254
imp 3255 89
imp 910 3256
imp 3257 89
= 1 569
imp 908 3259
= 944 576
imp 3261 89
all 3262
imp 3263 89
imp 3264 89
imp 480 3265
imp 3266 89
imp 550 3267
imp 3268 89
imp 3260 3269
imp 3270 89
imp 3271 2556
imp 3258 3272
all 3273
all 3274
spec 1188 112 2540
spec 3275 216 3276
spec 3247 1 3277
spec 3219 17 3278
imp 3244 89
imp 1775 3280
imp 3281 89
imp 3282 89
all 3283
imp 3284 89
imp 1717 3285
imp 3286 89
imp 3192 3287
imp 3288 89
imp 3289 89
all 3290
spec 2569 216 2570
= 2998 569
imp 3293 89
imp 1775 3294
imp 3295 89
imp 3296 89
all 3297
imp 3298 89
imp 1717 3299
imp 3300 89
imp 3192 3301
imp 3302 89
= 2632 0
imp 3304 909
= 289 2680
imp 3306 89
all 3307
imp 3308 89
* 780 216
= 7 3310
imp 3311 89
all 3312
imp 3313 89
* 2680 17
+ 3315 1
= 3316 1438
imp 3317 89
imp 3314 3318
imp 3319 89
imp 3320 89
all 3321
imp 3322 89
imp 3309 3323
imp 3324 89
imp 3305 3325
imp 3326 89
imp 3304 191
* 2680 5
+ 3329 1
= 3330 1438
imp 3331 89
imp 3314 3332
imp 3333 89
imp 3334 89
all 3335
imp 3336 89
imp 3309 3337
imp 3338 89
imp 3328 3339
imp 3340 89
= 2680 0
imp 3342 909
= 289 3310
imp 3344 89
all 3345
imp 3346 89
* 1438 216
= 7 3348
imp 3349 89
all 3350
imp 3351 89
* 3310 17
+ 3353 1
= 3354 1491
imp 3355 89
imp 3352 3356
imp 3357 89
imp 3358 89
all 3359
imp 3360 89
imp 3347 3361
imp 3362 89
imp 3343 3363
imp 3364 89
imp 3342 191
* 3310 5
+ 3367 1
= 3368 1491
imp 3369 89
imp 3352 3370
imp 3371 89
imp 3372 89
all 3373
imp 3374 89
imp 3347 3375
imp 3376 89
imp 3366 3377
imp 3378 89
imp 3379 104
imp 3365 3380
= 3310 0
imp 3382 909
= 289 3348
imp 3384 89
all 3385
imp 3386 89
* 1491 216
= 7 3388
imp 3389 89
all 3390
imp 3391 89
* 3348 17
+ 3393 1
= 3394 1412
imp 3395 89
imp 3392 3396
imp 3397 89
imp 3398 89
all 3399
imp 3400 89
imp 3387 3401
imp 3402 89
imp 3383 3403
imp 3404 89
imp 3382 191
* 3348 5
+ 3407 1
= 3408 1412
imp 3409 89
imp 3392 3410
imp 3411 89
imp 3412 89
all 3413
imp 3414 89
imp 3387 3415
imp 3416 89
imp 3406 3417
imp 3418 89
imp 3419 104
imp 3405 3420
all 3421
= 915 1670
imp 3423 89
imp 914 3424
imp 3425 89
imp 3426 89
all 3427
imp 3428 89
imp 550 3429
imp 3430 89
imp 910 3431
imp 3432 89
= 1191 1670
imp 3434 89
imp 914 3435
imp 3436 89
imp 3437 89
all 3438
imp 3439 89
imp 550 3440
imp 3441 89
imp 1190 3442
imp 3443 89
imp 3444 104
imp 3433 3445
all 3446
all 3447
spec 1207 780 2540
spec 3448 2632 3449
spec 3422 1 3450
spec 3381 5 3451
imp 3115 1467
* 780 569
+ 3454 1
= 3455 1491
imp 3456 89
imp 3124 3457
imp 3458 89
imp 3459 89
all 3460
imp 3461 89
imp 3120 3462
imp 3463 89
imp 3453 3464
imp 3465 89
imp 3303 3379
imp 3466 3467
imp 1717 3468
imp 3120 3469
= 289 1438
imp 3471 89
all 3472
imp 3473 89
= 780 0
imp 3475 909
= 7 1491
imp 3477 89
all 3478
imp 3479 89
= 2979 1412
imp 3481 89
imp 3480 3482
imp 3483 89
imp 3484 89
all 3485
imp 3486 89
imp 3474 3487
imp 3488 89
imp 3476 3489
imp 3490 89
= 2998 17
imp 3492 89
imp 1775 3493
imp 3494 89
imp 3495 89
all 3496
imp 3497 89
imp 1717 3498
imp 3499 89
imp 3192 3500
imp 3501 89
imp 3502 3419
imp 3491 3503
imp 1717 3504
imp 3474 3505
all 3506
= 289 1491
imp 3508 89
all 3509
imp 3510 89
= 1438 0
imp 3512 909
= 7 1412
imp 3514 89
all 3515
imp 3516 89
* 1491 17
+ 3518 1
= 3519 1670
imp 3520 89
imp 3517 3521
imp 3522 89
imp 3523 89
all 3524
imp 3525 89
imp 3511 3526
imp 3527 89
imp 3513 3528
imp 3529 89
= 2978 0
imp 3531 191
* 1491 112
= 289 3533
imp 3534 89
all 3535
imp 3536 89
* 1412 127
= 7 3538
imp 3539 89
all 3540
imp 3541 89
* 3533 5
+ 3543 1
= 3544 1670
imp 3545 89
imp 3542 3546
imp 3547 89
imp 3548 89
all 3549
imp 3550 89
imp 3537 3551
imp 3552 89
imp 3532 3553
imp 3554 89
imp 1232 3555
imp 3530 3556
imp 550 3557
imp 3511 3558
all 3559
all 3560
= 147 3080
imp 3562 89
imp 1157 3563
imp 3564 89
imp 3565 89
all 3566
imp 3567 89
imp 417 3568
imp 3569 89
imp 1210 3570
imp 3571 89
= 1245 3080
imp 3573 89
imp 1243 3574
imp 3575 89
imp 3576 89
all 3577
imp 3578 89
imp 1238 3579
imp 3580 89
imp 1234 3581
imp 3582 89
imp 1232 3583
imp 3572 3584
imp 550 3585
imp 417 3586
all 3587
all 3588
all 3589
spec 1264 780 2540
spec 3590 576 3591
spec 3561 216 3592
spec 3507 127 3593
spec 3470 1 3594
= 722 3089
imp 3596 89
all 3597
imp 3598 89
+ 3094 112
= 17 3600
imp 3601 89
all 3602
imp 3603 89
imp 3604 89
imp 3599 3605
imp 3606 89
imp 3607 89
imp 3087 3608
imp 3609 89
imp 3610 89
imp 232 3611
imp 3612 89
imp 3613 89
all 3614
imp 3615 89
imp 3616 89
all 3617
imp 3618 89
imp 3619 302
spec 2885 747 2888
spec 3620 576 3621
mp 3052 3622 2540
mp 2777 3595 3623
mp 1717 3624 2887
mp 3064 3625 2540
mp 3289 3626 2540
mp 3341 3452 3627
mp 3327 3628 2540
subst 3303 1 5 3629 2540
mp 3217 2540 3630
intro 3631
gen 3632
mp 3291 3292 3633
intro 3634
dne 3635
mp 3203 3279 3636
mp 3018 3637 2540
refl 2997
law 3639
subst 3191 2997 112 3638 3640
subst 2996 2997 2994 3189 3641
refl 112
law 3643
subst 2995 112 2994 3642 3644
+ 3205 51
= 7 3646
imp 3647 89
all 3648
imp 3649 89
= 569 1
= 3205 1722
= 1479 1438
imp 3653 89
imp 1477 3654
imp 3655 89
imp 3656 89
all 3657
imp 3658 89
imp 1473 3659
imp 3660 89
imp 1469 3661
imp 3662 89
imp 3663 1863
imp 1825 3664
all 3665
all 3666
all 3667
all 3668
all 3669
all 3670
all 3671
imp 3672 1165
spec 2535 5 2540
spec 3673 1 3674
v n19
s 3676
+ 3677 1491
= 169 3678
imp 3679 89
all 3680
imp 3681 89
imp 3682 1432
all 3683
all 3684
v n17
s 3686
+ 3687 780
s 3688
* 3689 5
s 3690
= 1437 3691
imp 3692 89
all 3693
imp 3694 89
* 1 3691
+ 3696 747
= 17 3697
imp 3698 89
all 3699
imp 3700 89
imp 3701 89
imp 3695 3702
imp 3703 89
imp 3704 89
imp 3685 3705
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
= 1479 3686
imp 3717 89
imp 1477 3718
imp 3719 89
imp 3720 89
all 3721
imp 3722 89
imp 1473 3723
imp 3724 89
imp 1469 3725
imp 3726 89
= 1611 3691
imp 3728 89
all 3729
imp 3730 89
+ 3696 252
= 17 3732
imp 3733 89
all 3734
imp 3735 89
imp 3736 89
imp 3731 3737
imp 3738 89
imp 3739 89
imp 3685 3740
imp 3741 89
imp 3742 89
imp 232 3743
imp 3744 89
imp 3745 89
all 3746
imp 3747 89
imp 3748 89
all 3749
imp 3750 89
v n16
= 915 3752
imp 3753 89
imp 914 3754
imp 3755 89
imp 3756 89
all 3757
imp 3758 89
imp 550 3759
imp 3760 89
imp 910 3761
imp 3762 89
imp 3763 1789
imp 3751 3764
imp 1734 3765
imp 3727 3766
imp 3716 3767
all 3768
all 3769
all 3770
all 3771
all 3772
all 3773
all 3774
imp 2674 909
* 2632 17
+ 3777 1
= 3778 1438
imp 3779 89
imp 2684 3780
imp 3781 89
imp 3782 89
all 3783
imp 3784 89
imp 2679 3785
imp 3786 89
imp 3776 3787
imp 3788 89
= 169 2734
imp 3790 89
all 3791
imp 3792 89
imp 3793 1432
all 3794
all 3795
s 3310
+ 3797 1
s 1439
* 3799 5
s 3800
= 3798 3801
imp 3802 89
all 3803
imp 3804 89
* 1 3801
+ 3806 3310
= 17 3807
imp 3808 89
all 3809
imp 3810 89
imp 3811 89
imp 3805 3812
imp 3813 89
imp 3814 89
imp 3796 3815
imp 3816 89
imp 3817 89
imp 232 3818
imp 3819 89
imp 3820 89
all 3821
imp 3822 89
imp 3823 89
all 3824
imp 3825 89
= 169 3146
imp 3827 89
all 3828
imp 3829 89
imp 3830 1432
all 3831
all 3832
s 3348
+ 3834 1
s 2716
* 3836 5
s 3837
= 3835 3838
imp 3839 89
all 3840
imp 3841 89
* 1 3838
+ 3843 3348
= 17 3844
imp 3845 89
all 3846
imp 3847 89
imp 3848 89
imp 3842 3849
imp 3850 89
imp 3851 89
imp 3833 3852
imp 3853 89
imp 3854 89
imp 232 3855
imp 3856 89
imp 3857 89
all 3858
imp 3859 89
imp 3860 89
all 3861
imp 3862 89
imp 3304 908
* 2680 112
+ 3865 1
= 3866 1491
imp 3867 89
imp 3314 3868
imp 3869 89
imp 3870 89
all 3871
imp 3872 89
imp 3309 3873
imp 3874 89
imp 3864 3875
imp 3876 89
v n20
s 3878
+ 3879 1491
= 169 3880
imp 3881 89
all 3882
imp 3883 89
imp 3884 1432
all 3885
all 3886
v n18
s 3888
+ 3889 780
s 3890
* 3891 5
s 3892
= 1437 3893
imp 3894 89
all 3895
imp 3896 89
* 1 3893
+ 3898 747
= 17 3899
imp 3900 89
all 3901
imp 3902 89
imp 3903 89
imp 3897 3904
imp 3905 89
imp 3906 89
imp 3887 3907
imp 3908 89
imp 3909 89
imp 232 3910
imp 3911 89
imp 3912 89
all 3913
imp 3914 89
imp 3915 89
all 3916
imp 3917 89
= 1479 3888
imp 3919 89
imp 1477 3920
imp 3921 89
imp 3922 89
all 3923
imp 3924 89
imp 1473 3925
imp 3926 89
imp 1469 3927
imp 3928 89
= 1611 3893
imp 3930 89
all 3931
imp 3932 89
+ 3898 252
= 17 3934
imp 3935 89
all 3936
imp 3937 89
imp 3938 89
imp 3933 3939
imp 3940 89
imp 3941 89
imp 3887 3942
imp 3943 89
imp 3944 89
imp 232 3945
imp 3946 89
imp 3947 89
all 3948
imp 3949 89
imp 3950 89
all 3951
imp 3952 89
= 915 3686
imp 3954 89
imp 914 3955
imp 3956 89
imp 3957 89
all 3958
imp 3959 89
imp 550 3960
imp 3961 89
imp 910 3962
imp 3963 89
imp 3964 1789
imp 3953 3965
imp 1734 3966
imp 3929 3967
imp 3918 3968
all 3969
all 3970
all 3971
all 3972
all 3973
all 3974
all 3975
imp 3976 3672
imp 3341 3977
imp 3877 3978
imp 3863 3979
s 3080
= 169 3981
imp 3982 89
all 3983
imp 3984 89
imp 3985 1432
all 3986
all 3987
s 3388
+ 3989 1
s 2734
* 3991 5
s 3992
= 3990 3993
imp 3994 89
all 3995
imp 3996 89
* 1 3993
+ 3998 3388
= 17 3999
imp 4000 89
all 4001
imp 4002 89
imp 4003 89
imp 3997 4004
imp 4005 89
imp 4006 89
imp 3988 4007
imp 4008 89
imp 4009 89
imp 232 4010
imp 4011 89
imp 4012 89
all 4013
imp 4014 89
imp 4015 89
all 4016
imp 4017 89
= 3354 1412
imp 4019 89
imp 3352 4020
imp 4021 89
imp 4022 89
all 4023
imp 4024 89
imp 3347 4025
imp 4026 89
imp 3343 4027
imp 4028 89
v n21
s 4030
+ 4031 1491
= 169 4032
imp 4033 89
all 4034
imp 4035 89
imp 4036 1432
all 4037
all 4038
+ 3677 780
s 4040
* 4041 5
s 4042
= 1437 4043
imp 4044 89
all 4045
imp 4046 89
* 1 4043
+ 4048 747
= 17 4049
imp 4050 89
all 4051
imp 4052 89
imp 4053 89
imp 4047 4054
imp 4055 89
imp 4056 89
imp 4039 4057
imp 4058 89
imp 4059 89
imp 232 4060
imp 4061 89
imp 4062 89
all 4063
imp 4064 89
imp 4065 89
all 4066
imp 4067 89
= 1479 3676
imp 4069 89
imp 1477 4070
imp 4071 89
imp 4072 89
all 4073
imp 4074 89
imp 1473 4075
imp 4076 89
imp 1469 4077
imp 4078 89
= 1611 4043
imp 4080 89
all 4081
imp 4082 89
+ 4048 252
= 17 4084
imp 4085 89
all 4086
imp 4087 89
imp 4088 89
imp 4083 4089
imp 4090 89
imp 4091 89
imp 4039 4092
imp 4093 89
imp 4094 89
imp 232 4095
imp 4096 89
imp 4097 89
all 4098
imp 4099 89
imp 4100 89
all 4101
imp 4102 89
= 915 3888
imp 4104 89
imp 914 4105
imp 4106 89
imp 4107 89
all 4108
imp 4109 89
imp 550 4110
imp 4111 89
imp 910 4112
imp 4113 89
imp 4114 1789
imp 4103 4115
imp 1734 4116
imp 4079 4117
imp 4068 4118
all 4119
all 4120
all 4121
all 4122
all 4123
all 4124
all 4125
imp 4126 1872
imp 3379 4127
imp 4029 4128
imp 4018 4129
all 4130
s 1661
= 169 4132
imp 4133 89
all 4134
imp 4135 89
imp 4136 1432
all 4137
all 4138
s 3146
* 4140 5
s 4141
= 1611 4142
imp 4143 89
all 4144
imp 4145 89
* 1 4142
+ 4147 252
= 17 4148
imp 4149 89
all 4150
imp 4151 89
imp 4152 89
imp 4146 4153
imp 4154 89
imp 4155 89
imp 4139 4156
imp 4157 89
imp 4158 89
imp 232 4159
imp 4160 89
imp 4161 89
all 4162
imp 4163 89
imp 4164 89
all 4165
imp 4166 89
= 1191 1412
imp 4168 89
imp 914 4169
imp 4170 89
imp 4171 89
all 4172
imp 4173 89
imp 550 4174
imp 4175 89
imp 1190 4176
imp 4177 89
v n22
s 4179
+ 4180 1491
= 169 4181
imp 4182 89
all 4183
imp 4184 89
imp 4185 1432
all 4186
all 4187
+ 3879 780
s 4189
* 4190 5
s 4191
= 1437 4192
imp 4193 89
all 4194
imp 4195 89
* 1 4192
+ 4197 747
= 17 4198
imp 4199 89
all 4200
imp 4201 89
imp 4202 89
imp 4196 4203
imp 4204 89
imp 4205 89
imp 4188 4206
imp 4207 89
imp 4208 89
imp 232 4209
imp 4210 89
imp 4211 89
all 4212
imp 4213 89
imp 4214 89
all 4215
imp 4216 89
= 1479 3878
imp 4218 89
imp 1477 4219
imp 4220 89
imp 4221 89
all 4222
imp 4223 89
imp 1473 4224
imp 4225 89
imp 1469 4226
imp 4227 89
= 1611 4192
imp 4229 89
all 4230
imp 4231 89
+ 4197 252
= 17 4233
imp 4234 89
all 4235
imp 4236 89
imp 4237 89
imp 4232 4238
imp 4239 89
imp 4240 89
imp 4188 4241
imp 4242 89
imp 4243 89
imp 232 4244
imp 4245 89
imp 4246 89
all 4247
imp 4248 89
imp 4249 89
all 4250
imp 4251 89
= 915 3676
imp 4253 89
imp 914 4254
imp 4255 89
imp 4256 89
all 4257
imp 4258 89
imp 550 4259
imp 4260 89
imp 910 4261
imp 4262 89
imp 4263 1789
imp 4252 4264
imp 1734 4265
imp 4228 4266
imp 4217 4267
all 4268
all 4269
all 4270
all 4271
all 4272
all 4273
all 4274
imp 4275 1872
imp 4178 4276
imp 3433 4277
imp 4167 4278
all 4279
all 4280
= 915 3080
imp 4282 89
imp 914 4283
imp 4284 89
imp 4285 89
all 4286
imp 4287 89
imp 550 4288
imp 4289 89
imp 910 4290
imp 4291 89
= 1479 4030
imp 4293 89
imp 1477 4294
imp 4295 89
imp 4296 89
all 4297
imp 4298 89
imp 1473 4299
imp 4300 89
imp 1469 4301
imp 4302 89
= 915 3878
imp 4304 89
imp 914 4305
imp 4306 89
imp 4307 89
all 4308
imp 4309 89
imp 550 4310
imp 4311 89
imp 910 4312
imp 4313 89
imp 4314 1789
imp 1758 4315
imp 1734 4316
imp 4303 4317
imp 1699 4318
all 4319
all 4320
all 4321
all 4322
all 4323
all 4324
all 4325
imp 4326 1872
imp 3444 4327
imp 4292 4328
imp 1638 4329
all 4330
all 4331
all 4332
= 915 1661
imp 4334 89
imp 914 4335
imp 4336 89
imp 4337 89
all 4338
imp 4339 89
imp 550 4340
imp 4341 89
imp 910 4342
imp 4343 89
= 1479 4179
imp 4345 89
imp 1477 4346
imp 4347 89
imp 4348 89
all 4349
imp 4350 89
imp 1473 4351
imp 4352 89
imp 1469 4353
imp 4354 89
imp 4355 1792
imp 1699 4356
all 4357
all 4358
all 4359
all 4360
all 4361
all 4362
all 4363
imp 4364 1872
imp 1660 4365
imp 4344 4366
imp 1638 4367
all 4368
all 4369
all 4370
all 4371
spec 1881 780 2540
spec 4372 747 4373
spec 4333 2614 4374
spec 4281 2627 4375
spec 4131 5 4376
spec 3980 1 4377
* 112 216
s 4379
+ 4380 1
= 4381 3838
imp 4382 89
all 4383
imp 4384 89
+ 3843 4379
= 17 4386
imp 4387 89
all 4388
imp 4389 89
imp 4390 89
imp 4385 4391
imp 4392 89
imp 4393 89
imp 3833 4394
imp 4395 89
imp 4396 89
imp 232 4397
imp 4398 89
imp 4399 89
all 4400
imp 4401 89
imp 4402 89
all 4403
imp 4404 89
imp 2882 4405
imp 850 1432
all 4407
all 4408
= 4381 859
imp 4410 89
all 4411
imp 4412 89
+ 864 4379
= 17 4414
imp 4415 89
all 4416
imp 4417 89
imp 4418 89
imp 4413 4419
imp 4420 89
imp 4421 89
imp 4409 4422
imp 4423 89
imp 4424 89
imp 232 4425
imp 4426 89
imp 4427 89
all 4428
imp 4429 89
imp 4430 89
all 4431
imp 4432 89
imp 2431 4433
all 4434
spec 887 216 2540
spec 4435 576 4436
spec 4406 569 4437
mp 2848 4438 2540
mp 3826 4378 4439
mp 3789 4440 2540
mp 2697 4441 2540
+ 1500 5
= 2669 4443
imp 4444 89
all 4445
imp 4446 89
= 2701 5
imp 4448 89
all 4449
imp 4450 89
imp 1849 3965
imp 1734 4452
imp 3929 4453
imp 1825 4454
all 4455
all 4456
all 4457
all 4458
all 4459
all 4460
imp 4451 4461
spec 4462 1437 2540
+ 1500 0
+ 4464 1
= 4465 4443
imp 4466 89
all 4467
imp 4468 89
= 2669 4464
imp 4470 89
all 4471
imp 4472 89
+ 1439 0
= 2701 4474
imp 4475 89
all 4476
imp 4477 89
+ 4474 1
= 4479 5
imp 4480 89
all 4481
imp 4482 89
imp 4483 4451
imp 4478 4484
= 2717 17
imp 4486 89
all 4487
imp 4488 89
imp 108 2731
imp 4489 4490
all 4491
+ 1436 0
spec 125 1436 2540
spec 4492 4493 4494
spec 4485 1437 4495
= 1436 4493
= 1500 1
imp 4498 4451
spec 110 1436 2540
spec 4499 4493 4500
+ 51 747
= 1 4464
= 4464 1
+ 4502 0
add0 4502
law 4506
+ 1 0
= 4464 4508
+ 747 51
+ 1 780
= 2958 4511
spec 15 747 2540
spec 4512 51 4513
+ 780 51
= 1 4515
= 4515 1
+ 747 0
s 4518
+ 780 0
s 4520
= 4521 193
add0 747
law 4523
refl 4519
law 4525
subst 4522 4518 747 4524 4526
addS 747 0
law 4528
subst 4517 4519 1436 4527 4529
refl 4510
law 4531
subst 4516 4510 1436 4530 4532
subst 4498 4510 4502 4514 4533
refl 4493
law 4535
subst 4509 1436 4502 4534 4536
subst 4504 4505 4502 4507 4537
subst 4503 4493 4502 4538 4536
subst 4498 4502 4493 4539 4534
mp 4497 4501 4540
mp 4473 4496 4541
+ 4443 1
= 4543 4443
imp 4544 89
all 4545
imp 4546 89
+ 1439 17
= 4479 4548
imp 4549 89
all 4550
imp 4551 89
+ 4548 1
= 4553 5
imp 4554 89
all 4555
imp 4556 89
imp 4557 4483
imp 4552 4558
+ 2716 0
+ 4560 1
= 4561 17
imp 4562 89
all 4563
imp 4564 89
= 4561 5
imp 4566 89
all 4567
imp 4568 89
imp 108 4569
imp 4565 4570
all 4571
spec 125 4493 2540
spec 4572 1437 4573
spec 4559 1437 4574
= 2669 1500
imp 4576 89
all 4577
imp 4578 89
= 2701 1439
imp 4580 89
all 4581
imp 4582 89
+ 1439 5
= 4479 4584
imp 4585 89
all 4586
imp 4587 89
imp 97 4588
imp 4583 4589
= 2717 2716
imp 4591 89
all 4592
imp 4593 89
+ 2716 17
+ 4595 1
+ 2716 5
= 4596 4597
imp 4598 89
all 4599
imp 4600 89
imp 108 4601
imp 4594 4602
all 4603
= 2735 112
imp 4605 89
all 4606
imp 4607 89
+ 2734 17
+ 4609 1
= 4610 135
imp 4611 89
all 4612
imp 4613 89
imp 108 4614
imp 4608 4615
all 4616
all 4617
spec 144 1436 2540
spec 4618 1436 4619
spec 4604 0 4620
spec 4590 1 4621
spec 92 1436 2540
mp 4579 4622 4623
spec 97 1 2540
mp 97 4624 4625
mp 4469 4575 4626
= 1437 1437
= 4443 1
imp 4629 4557
spec 110 1437 2540
spec 4630 1437 4631
refl 1437
law 4633
mp 4628 4632 4634
mp 4547 4627 4635
mp 4469 4542 4636
mp 4447 4463 4637
gen 4638
mp 3775 4442 4639
mp 1872 3675 4640
refl 1890
law 4642
subst 3652 5 1 4641 4643
+ 1890 127
= 3206 3205
= 127 252
imp 1711 4647
= 1611 216
imp 4649 89
all 4650
imp 4651 89
+ 1722 252
= 4653 569
imp 4654 89
all 4655
imp 4656 89
imp 4657 89
imp 4652 4658
imp 4659 89
imp 1717 4660
imp 4661 89
imp 4648 4662
imp 4663 89
imp 2778 2751
* 747 576
+ 4666 1
= 4667 1491
imp 4668 89
imp 2783 4669
imp 4670 89
imp 4671 89
all 4672
imp 4673 89
imp 2777 4674
imp 4675 89
imp 4665 4676
imp 4677 89
imp 1711 3259
= 1776 576
imp 4680 89
all 4681
imp 4682 89
imp 4683 89
imp 1775 4684
imp 4685 89
imp 1717 4686
imp 4687 89
imp 4679 4688
imp 4689 89
imp 4690 191
imp 4678 4691
imp 3052 4692
= 2964 1412
imp 4694 89
imp 3124 4695
imp 4696 89
imp 4697 89
all 4698
imp 4699 89
imp 3120 4700
imp 4701 89
imp 3116 4702
imp 4703 89
imp 4704 2474
imp 3114 4705
all 4706
imp 3433 2474
imp 3173 4708
all 4709
all 4710
spec 4711 569 2540
spec 4707 252 4712
spec 4693 127 4713
mp 2848 4714 2540
mp 2773 4715 2540
mp 4664 4716 2540
refl 127
law 4718
subst 3231 127 0 4717 4719
+ 3205 0
= 4721 1
+ 5 5
= 1 3205
= 3205 1
+ 51 51
* 4726 5
* 4726 17
= 4728 1
+ 218 218
* 51 17
+ 4731 4731
= 4732 1
+ 5 218
+ 17 4731
= 4735 25
spec 56 5 2540
refl 4734
law 4738
subst 4736 218 5 4737 4739
+ 1 4731
= 4732 4741
refl 4730
law 4743
subst 4742 218 5 4737 4744
subst 4733 4734 4723 4740 4745
* 4726 1
+ 55 55
= 4747 4748
+ 51 5
* 4750 1
+ 55 59
= 4751 4752
all 4753
spec 80 51 2540
spec 4754 51 4755
spec 4749 5 4756
subst 4729 4730 4723 4746 4757
* 1 17
= 3205 4759
= 1 4726
= 4726 1
+ 51 0
s 4763
= 4764 193
add0 51
law 4766
refl 4764
law 4768
subst 4765 4763 51 4767 4769
addS 51 0
law 4771
subst 4762 4764 216 4770 4772
refl 4726
law 4774
subst 4761 4726 216 4773 4775
subst 4760 216 4726 4776 4643
subst 4725 4727 4723 4758 4777
subst 4724 1890 4723 4778 4643
+ 4723 0
add0 4723
law 4781
= 4721 4508
+ 1890 0
refl 4784
law 4785
subst 4783 1890 4723 4778 4786
subst 4722 4780 4723 4782 4787
subst 4722 4723 1890 4779 4788
subst 4646 0 127 4720 4789
+ 3205 252
= 1 4791
imp 1711 908
* 216 112
+ 4794 1
= 4795 576
imp 4796 89
imp 1775 4797
imp 4798 89
imp 4799 89
all 4800
imp 4801 89
imp 1717 4802
imp 4803 89
imp 4793 4804
imp 4805 89
imp 4690 3220
imp 4806 4807
= 3206 747
imp 4809 89
imp 1775 4810
imp 4811 89
imp 4812 89
all 4813
imp 4814 89
imp 1717 4815
imp 4816 89
imp 3204 4817
imp 4818 89
= 1 576
imp 1711 4820
= 1776 747
imp 4822 89
all 4823
imp 4824 89
imp 4825 89
imp 1775 4826
imp 4827 89
imp 1717 4828
imp 4829 89
imp 4821 4830
imp 4831 89
= 2998 576
imp 4832 4833
imp 4819 4834
all 4835
= 915 780
imp 4837 89
imp 914 4838
imp 4839 89
imp 4840 89
all 4841
imp 4842 89
imp 550 4843
imp 4844 89
imp 910 4845
imp 4846 89
= 1 747
imp 908 4848
= 944 780
imp 4850 89
all 4851
imp 4852 89
imp 4853 89
imp 480 4854
imp 4855 89
imp 550 4856
imp 4857 89
imp 4849 4858
imp 4859 89
= 894 747
imp 4860 4861
imp 4847 4862
all 4863
all 4864
spec 1188 252 2540
spec 4865 216 4866
spec 4836 5 4867
spec 4808 127 4868
imp 4833 89
imp 1775 4870
imp 4871 89
imp 4872 89
all 4873
imp 4874 89
imp 1717 4875
imp 4876 89
imp 3192 4877
imp 4878 89
imp 4879 89
all 4880
imp 4861 89
imp 480 4882
imp 4883 89
imp 4884 89
all 4885
imp 4886 89
imp 298 4887
imp 4888 89
imp 932 4889
imp 4890 89
imp 4891 89
all 4892
imp 4893 89
spec 940 252 2540
spec 4894 216 4895
= 2998 747
imp 4897 89
imp 1775 4898
imp 4899 89
imp 4900 89
all 4901
imp 4902 89
imp 1717 4903
imp 4904 89
imp 3192 4905
imp 4906 89
= 3330 1491
imp 4908 89
imp 3314 4909
imp 4910 89
imp 4911 89
all 4912
imp 4913 89
imp 3309 4914
imp 4915 89
imp 3328 4916
imp 4917 89
= 3368 1412
imp 4919 89
imp 3352 4920
imp 4921 89
imp 4922 89
all 4923
imp 4924 89
imp 3347 4925
imp 4926 89
imp 3366 4927
imp 4928 89
imp 4929 104
imp 4029 4930
= 3394 1670
imp 4932 89
imp 3392 4933
imp 4934 89
imp 4935 89
all 4936
imp 4937 89
imp 3387 4938
imp 4939 89
imp 3383 4940
imp 4941 89
= 3408 1670
imp 4943 89
imp 3392 4944
imp 4945 89
imp 4946 89
all 4947
imp 4948 89
imp 3387 4949
imp 4950 89
imp 3406 4951
imp 4952 89
imp 4953 104
imp 4942 4954
all 4955
= 1191 3080
imp 4957 89
imp 914 4958
imp 4959 89
imp 4960 89
all 4961
imp 4962 89
imp 550 4963
imp 4964 89
imp 1190 4965
imp 4966 89
imp 4967 104
imp 4292 4968
all 4969
all 4970
spec 1207 1438 2540
spec 4971 2632 4972
spec 4956 1 4973
spec 4931 17 4974
imp 3115 2778
* 780 747
+ 4977 1
= 4978 1412
imp 4979 89
imp 3124 4980
imp 4981 89
imp 4982 89
all 4983
imp 4984 89
imp 3120 4985
imp 4986 89
imp 4976 4987
imp 4988 89
imp 4907 4929
imp 4989 4990
imp 1717 4991
imp 3120 4992
= 2979 1670
imp 4994 89
imp 3480 4995
imp 4996 89
imp 4997 89
all 4998
imp 4999 89
imp 3474 5000
imp 5001 89
imp 3476 5002
imp 5003 89
imp 3502 4953
imp 5004 5005
imp 1717 5006
imp 3474 5007
all 5008
= 3519 3080
imp 5010 89
imp 3517 5011
imp 5012 89
imp 5013 89
all 5014
imp 5015 89
imp 3511 5016
imp 5017 89
imp 3513 5018
imp 5019 89
= 3544 3080
imp 5021 89
imp 3542 5022
imp 5023 89
imp 5024 89
all 5025
imp 5026 89
imp 3537 5027
imp 5028 89
imp 3532 5029
imp 5030 89
imp 1232 5031
imp 5020 5032
imp 550 5033
imp 3511 5034
all 5035
all 5036
= 147 1661
imp 5038 89
imp 1157 5039
imp 5040 89
imp 5041 89
all 5042
imp 5043 89
imp 417 5044
imp 5045 89
imp 1210 5046
imp 5047 89
= 1245 1661
imp 5049 89
imp 1243 5050
imp 5051 89
imp 5052 89
all 5053
imp 5054 89
imp 1238 5055
imp 5056 89
imp 1234 5057
imp 5058 89
imp 1232 5059
imp 5048 5060
imp 550 5061
imp 417 5062
all 5063
all 5064
all 5065
spec 1264 1438 2540
spec 5066 576 5067
spec 5037 216 5068
spec 5009 569 5069
spec 4993 1 5070
mp 2777 5071 3623
mp 1717 5072 2887
mp 4678 5073 2540
mp 4879 5074 2540
mp 4918 4975 5075
mp 3877 5076 2540
subst 4907 1 17 5077 2540
mp 4806 2540 5078
intro 5079
gen 5080
mp 4881 4896 5081
intro 5082
dne 5083
mp 3230 4869 5084
mp 4664 5085 2540
refl 4645
law 5087
subst 4792 4645 252 5086 5088
subst 3651 4645 1890 4790 5089
subst 3651 1890 1722 4644 5090
refl 252
law 5092
subst 3259 252 1722 5091 5093
+ 1891 1
= 5095 2999
imp 5096 89
all 5097
imp 5098 89
= 5095 1891
imp 5100 89
all 5101
imp 5102 89
s 3205
+ 5104 1
= 5105 5104
imp 5106 89
all 5107
imp 5108 89
= 5105 5
imp 5110 89
all 5111
imp 5112 89
imp 5113 5113
imp 5109 5114
s 4794
+ 5116 1
= 5117 17
imp 5118 89
all 5119
imp 5120 89
= 5117 5
imp 5122 89
all 5123
imp 5124 89
imp 108 5125
imp 5121 5126
all 5127
s 1722
spec 125 5129 2540
spec 5128 5129 5130
spec 5115 2994 5131
= 5129 5129
= 1891 1
imp 5134 5113
spec 110 5129 2540
spec 5135 5129 5136
refl 5129
law 5138
mp 5133 5137 5139
mp 5103 5132 5140
spec 92 5129 2540
mp 5103 5132 5142
= 5129 2994
spec 5135 2994 5136
+ 1 1
+ 51 5146
= 1 2999
= 2999 1
+ 5146 51
+ 4723 51
= 5151 1
+ 1 289
+ 5 289
+ 51 8
= 5154 5155
spec 34 1 2540
spec 33 51 5157
spec 5156 1 5158
+ 1 51
+ 1 5160
+ 5 51
+ 5 5162
= 5163 8
spec 15 1 2540
spec 14 51 5165
refl 5161
law 5167
subst 5164 5160 289 5166 5168
+ 4723 1
+ 5 8
= 5170 5171
spec 23 1 2540
spec 22 1 5173
spec 5172 51 5174
subst 5152 5161 5153 5169 5175
subst 5152 5153 5147 5159 5176
= 2999 5160
= 1890 1
= 4727 1
= 4730 1
+ 1 55
= 4734 8
spec 56 1 2540
refl 5182
law 5185
subst 5183 55 1 5184 5186
+ 1 218
= 4730 5188
refl 4748
law 5190
subst 5189 55 1 5184 5191
subst 5181 5182 5146 5187 5192
spec 4749 1 4756
subst 5180 4748 5146 5193 5194
= 1890 64
refl 1722
law 5197
subst 5196 216 4726 4776 5198
subst 5179 4747 5146 5195 5199
subst 5178 1722 5146 5200 3188
subst 5149 5150 5147 5177 5201
subst 5148 2994 5147 5202 3188
s 5146
= 1 5151
+ 5146 0
s 5206
s 4780
= 5208 193
add0 5146
law 5210
refl 5207
law 5212
subst 5209 5206 5146 5211 5213
addS 5146 0
law 5215
subst 5152 5207 5204 5214 5216
refl 5150
law 5218
subst 5205 5150 5204 5217 5219
= 1891 193
subst 5221 1722 5146 5200 5139
subst 5134 5204 5150 5220 5222
subst 5134 5150 5147 5177 5223
subst 5134 5147 2994 5203 5224
mp 5144 5145 5225
mp 5099 5143 5226
mp 5099 5141 5227
subst 3650 1722 252 5094 5228
subst 2951 2994 112 3645 5229
mp 2937 2993 5230
mp 2904 2933 5231
= 2785 1438
imp 5233 89
imp 2783 5234
imp 5235 89
imp 5236 89
all 5237
imp 5238 89
imp 2777 5239
imp 5240 89
imp 2779 5241
imp 5242 89
all 5234
imp 5244 89
imp 5243 5245
= 894 1491
imp 5247 89
imp 480 5248
imp 5249 89
imp 5250 89
all 5251
imp 5252 89
imp 298 5253
imp 5254 89
imp 932 5255
imp 5256 89
all 5248
imp 5258 89
imp 5257 5259
all 5260
spec 1283 747 2540
spec 5261 569 5262
spec 5246 112 5263
mp 3028 5264 2540
mp 2900 5232 5265
mp 2711 2894 5266
mp 2705 2540 5267
intro 5268
gen 5269
mp 2699 2700 5270
intro 5271
dne 5272
mp 2673 2540 5273
intro 5274
gen 5275
mp 2651 2668 5276
intro 5277
dne 5278
mp 2623 2540 5279
intro 5280
gen 5281
mp 2577 2579 5282
intro 5283
dne 5284
mp 2619 2540 5285
intro 5286
gen 5287
mp 2597 2613 5288
intro 5289
dne 5290
mp 2583 2540 5291
intro 5292
gen 5293
mp 2577 2579 5294
intro 5295
dne 5296
mp 2575 2540 5297
intro 5298
gen 5299
mp 2555 2571 5300
intro 5301
dne 5302
mp 983 2540 5303
intro 5304
gen 5305
mp 2538 2542 5306
intro 5307
dne 5308
intro 5309
intro 5310
intro 5311
gen 5312
gen 5313
gen 5314
intro 5315
imp 436 2535
all 5317
all 5318
= 7 6
imp 5320 89
all 5321
imp 5322 89
= 7 168
imp 5324 89
all 5325
imp 5326 89
imp 5327 2535
spec 5318 193 2540
spec 5328 1 5329
spec 92 193 2540
mp 5323 5330 5331
gen 5332
intro 5333
all 5328
imp 5318 5335
all 5336
= 7 0
imp 5338 89
all 5339
imp 5340 89
imp 5341 2535
all 5342
ind 5318
spec 181 1 2540
imp 97 186
imp 236 5346
= 722 5
imp 5348 89
all 5349
imp 5350 89
imp 108 5351
imp 2343 5352
all 5353
spec 125 193 2540
spec 5354 0 5355
spec 5347 1 5356
mp 5341 5357 2540
mp 97 5358 4625
mp 180 5345 5359
intro 5360
dne 5361
intro 5362
gen 5363
mp 5343 5344 5364
= 2998 112
imp 5366 89
imp 1775 5367
imp 5368 89
imp 5369 89
all 5370
imp 5371 89
imp 1717 5372
imp 5373 89
imp 3192 5374
imp 5375 89
imp 5376 89
all 5377
= 894 127
imp 5379 89
imp 480 5380
imp 5381 89
imp 5382 89
all 5383
imp 5384 89
imp 298 5385
imp 5386 89
imp 932 5387
imp 5388 89
imp 5389 89
all 5390
imp 5391 89
spec 940 5 2540
spec 5392 216 5393
= 112 17
imp 3076 89
all 5396
imp 909 3231
= 963 569
imp 5399 89
all 5400
imp 5401 89
imp 5402 89
imp 436 5403
imp 5404 89
imp 298 5405
imp 5406 89
imp 5398 5407
imp 5408 89
imp 5409 89
all 5410
imp 5411 89
spec 978 112 2540
spec 5412 216 5413
= 127 112
= 252 127
+ 4794 5
* 216 127
+ 5418 17
= 5419 1
= 4795 252
imp 5421 89
imp 1775 5422
imp 5423 89
imp 5424 89
all 5425
imp 5426 89
imp 1717 5427
imp 5428 89
imp 4793 5429
imp 5430 89
imp 1711 1209
+ 5418 1
= 5433 569
imp 5434 89
imp 1775 5435
imp 5436 89
imp 5437 89
all 5438
imp 5439 89
imp 1717 5440
imp 5441 89
imp 5432 5442
imp 5443 89
imp 3243 5421
imp 5444 5445
= 3206 576
imp 5447 89
imp 1775 5448
imp 5449 89
imp 5450 89
all 5451
imp 5452 89
imp 1717 5453
imp 5454 89
imp 3204 5455
imp 5456 89
imp 4690 3293
imp 5457 5458
all 5459
imp 908 4820
= 944 747
imp 5462 89
all 5463
imp 5464 89
imp 5465 89
imp 480 5466
imp 5467 89
imp 550 5468
imp 5469 89
imp 5461 5470
imp 5471 89
imp 5472 2598
imp 1860 5473
all 5474
all 5475
spec 1188 127 2540
spec 5476 216 5477
spec 5460 17 5478
spec 5446 1 5479
mp 5431 5480 2540
mp 3076 5481 2540
= 2997 5417
= 1479 1491
imp 5484 89
imp 1477 5485
imp 5486 89
imp 5487 89
all 5488
imp 5489 89
imp 1473 5490
imp 5491 89
imp 1469 5492
imp 5493 89
= 915 1438
imp 5495 89
imp 914 5496
imp 5497 89
imp 5498 89
all 5499
imp 5500 89
imp 550 5501
imp 5502 89
imp 910 5503
imp 5504 89
imp 5505 1789
imp 1849 5506
imp 1734 5507
imp 5494 5508
imp 1825 5509
all 5510
all 5511
all 5512
all 5513
all 5514
all 5515
all 5516
= 1479 1412
imp 5518 89
imp 1477 5519
imp 5520 89
imp 5521 89
all 5522
imp 5523 89
imp 1473 5524
imp 5525 89
imp 1469 5526
imp 5527 89
imp 5528 1863
imp 1825 5529
all 5530
all 5531
all 5532
all 5533
all 5534
all 5535
all 5536
imp 5537 2996
= 619 569
imp 5539 89
all 5540
imp 5541 89
imp 1477 2535
spec 5543 112 2540
imp 1209 89
all 5435
imp 5546 89
= 619 5418
imp 5548 89
all 5549
imp 5550 89
* 216 252
= 1611 5552
imp 5553 89
all 5554
imp 5555 89
+ 5552 1
= 5557 5
imp 5558 89
all 5559
imp 5560 89
= 1611 5
imp 5562 89
all 5563
imp 5564 89
imp 5561 5565
imp 5556 5566
= 1499 17
imp 5568 89
all 5569
imp 5570 89
= 1499 5
imp 5572 89
all 5573
imp 5574 89
imp 108 5575
imp 5571 5576
all 5577
spec 125 356 2540
spec 5578 4794 5579
spec 5567 252 5580
* 51 127
s 5582
+ 5583 1
= 5584 5418
imp 5585 89
all 5586
imp 5587 89
= 619 5583
imp 5589 89
all 5590
imp 5591 89
* 51 252
s 5593
= 1611 5594
imp 5595 89
all 5596
imp 5597 89
+ 5594 1
= 5599 5
imp 5600 89
all 5601
imp 5602 89
imp 5603 5565
imp 5598 5604
* 51 112
s 5606
spec 5578 5607 5579
spec 5605 4794 5608
= 356 5607
= 618 1
imp 5611 5565
spec 110 356 2540
spec 5612 5607 5613
+ 51 112
= 1 5583
= 5583 1
+ 112 51
+ 1 127
= 128 5619
spec 15 112 2540
spec 5620 51 5621
+ 127 51
= 1 5623
= 5623 1
+ 112 0
s 5626
+ 127 0
s 5628
= 5629 193
add0 112
law 5631
refl 5627
law 5633
subst 5630 5626 112 5632 5634
addS 112 0
law 5636
subst 5625 5627 356 5635 5637
refl 5618
law 5639
subst 5624 5618 356 5638 5640
= 5583 193
spec 56 112 2540
refl 5607
law 5644
subst 5642 5606 112 5643 5645
subst 5617 356 5618 5641 5646
subst 5617 5618 5615 5622 5647
subst 5616 5607 5615 5648 5645
subst 5611 5618 5615 5622 5641
subst 5611 5615 5607 5649 5650
mp 5610 5614 5651
mp 5592 5609 5652
= 5433 5418
imp 5654 89
all 5655
imp 5656 89
= 5599 5552
imp 5658 89
all 5659
imp 5660 89
imp 5561 5603
imp 5661 5662
* 51 569
s 5664
+ 5665 1
= 5666 17
imp 5667 89
all 5668
imp 5669 89
= 5666 5
imp 5671 89
all 5672
imp 5673 89
imp 108 5674
imp 5670 5675
all 5676
spec 125 5607 2540
spec 5677 4794 5678
spec 5663 4794 5679
= 128 127
imp 5681 89
all 5682
imp 5683 89
= 2266 5
imp 5685 89
all 5686
imp 5687 89
= 5599 1890
imp 5689 89
all 5690
imp 5691 89
imp 5688 5692
imp 2252 5693
imp 2417 5694
s 4731
+ 5696 1
= 5697 1890
imp 5698 89
all 5699
imp 5700 89
imp 108 5701
imp 298 5702
imp 2417 5703
all 5704
= 5697 148
imp 5706 89
all 5707
imp 5708 89
imp 108 5709
imp 298 5710
imp 1971 5711
all 5712
all 5713
spec 1277 51 2540
spec 5714 216 5715
spec 5705 112 5716
spec 5695 112 5717
spec 92 216 2540
mp 2417 5718 5719
= 0 112
imp 5721 89
= 2 127
imp 5723 89
all 5724
imp 5725 89
imp 2531 89
imp 5727 302
imp 97 5728
spec 210 0 2540
spec 5729 112 5730
spec 97 112 2540
mp 5726 5731 5732
refl 0
law 5734
subst 191 0 112 2540 5735
mp 1209 2540 5736
intro 5737
mp 5722 5733 5738
mp 417 5720 5739
spec 92 112 2540
mp 5684 5740 5741
mp 5588 5680 5742
= 4794 4794
= 5418 1
imp 5745 5561
spec 110 4794 2540
spec 5746 4794 5747
refl 4794
law 5749
mp 5744 5748 5750
mp 5657 5743 5751
mp 5588 5653 5752
mp 5551 5581 5753
all 4870
imp 5755 89
imp 4879 5756
all 4882
imp 5758 89
imp 4891 5759
all 5760
spec 1283 252 2540
spec 5761 216 5762
spec 5757 112 5763
mp 5444 5764 2540
mp 5547 5754 5765
mp 5542 2540 5766
intro 5767
subst 2995 112 0 2540 3644
= 0 252
imp 5770 89
= 2 569
imp 5772 89
all 5773
imp 5774 89
spec 5729 252 5730
spec 97 252 2540
mp 5775 5776 5777
subst 191 0 252 2540 5735
mp 1467 2540 5779
intro 5780
mp 5771 5778 5781
subst 1477 0 112 5769 5782
mp 5542 2540 5783
intro 5784
mp 5545 5768 5785
intro 5786
dne 5787
mp 5542 5544 5788
spec 5538 17 5789
+ 51 1491
= 169 5791
imp 5792 89
all 5793
imp 5794 89
imp 5795 1432
all 5796
all 5797
+ 51 780
s 5799
* 5800 5
s 5801
= 1437 5802
imp 5803 89
all 5804
imp 5805 89
* 1 5802
+ 5807 747
= 17 5808
imp 5809 89
all 5810
imp 5811 89
imp 5812 89
imp 5806 5813
imp 5814 89
imp 5815 89
imp 5798 5816
imp 5817 89
imp 5818 89
imp 232 5819
imp 5820 89
imp 5821 89
all 5822
imp 5823 89
imp 5824 89
all 5825
imp 5826 89
= 1611 5802
imp 5828 89
all 5829
imp 5830 89
+ 5807 252
= 17 5832
imp 5833 89
all 5834
imp 5835 89
imp 5836 89
imp 5831 5837
imp 5838 89
imp 5839 89
imp 5798 5840
imp 5841 89
imp 5842 89
imp 232 5843
imp 5844 89
imp 5845 89
all 5846
imp 5847 89
imp 5848 89
all 5849
imp 5850 89
imp 5851 1790
imp 1734 5852
imp 1710 5853
imp 5827 5854
all 5855
all 5856
all 5857
all 5858
all 5859
all 5860
all 5861
imp 1886 1432
all 5863
all 5864
s 216
+ 5866 1
= 5867 1891
imp 5868 89
all 5869
imp 5870 89
+ 1896 216
= 17 5872
imp 5873 89
all 5874
imp 5875 89
imp 5876 89
imp 5871 5877
imp 5878 89
imp 5879 89
imp 5865 5880
imp 5881 89
imp 5882 89
imp 232 5883
imp 5884 89
imp 5885 89
all 5886
imp 5887 89
imp 5888 89
all 5889
imp 5890 89
imp 1711 1468
= 5557 576
imp 5893 89
imp 1775 5894
imp 5895 89
imp 5896 89
all 5897
imp 5898 89
imp 1717 5899
imp 5900 89
imp 5892 5901
imp 5902 89
= 1479 3080
imp 5904 89
imp 1477 5905
imp 5906 89
imp 5907 89
all 5908
imp 5909 89
imp 1473 5910
imp 5911 89
imp 1469 5912
imp 5913 89
imp 3433 1789
imp 5851 5915
imp 1734 5916
imp 5914 5917
imp 5827 5918
all 5919
all 5920
all 5921
all 5922
all 5923
all 5924
all 5925
imp 5926 5537
imp 3303 5927
imp 5903 5928
imp 5891 5929
= 1479 1661
imp 5931 89
imp 1477 5932
imp 5933 89
imp 5934 89
all 5935
imp 5936 89
imp 1473 5937
imp 5938 89
imp 1469 5939
imp 5940 89
imp 4292 1789
imp 5851 5942
imp 1734 5943
imp 5941 5944
imp 5827 5945
all 5946
all 5947
all 5948
all 5949
all 5950
all 5951
all 5952
imp 5953 1872
imp 4879 5954
imp 4819 5955
imp 5891 5956
all 5957
= 1611 1891
imp 5959 89
all 5960
imp 5961 89
+ 1896 252
= 17 5963
imp 5964 89
all 5965
imp 5966 89
imp 5967 89
imp 5962 5968
imp 5969 89
imp 5970 89
imp 5865 5971
imp 5972 89
imp 5973 89
imp 232 5974
imp 5975 89
imp 5976 89
all 5977
imp 5978 89
imp 5979 89
all 5980
imp 5981 89
= 1191 747
imp 5983 89
imp 914 5984
imp 5985 89
imp 5986 89
all 5987
imp 5988 89
imp 550 5989
imp 5990 89
imp 1190 5991
imp 5992 89
= 1479 3752
imp 5994 89
imp 1477 5995
imp 5996 89
imp 5997 89
all 5998
imp 5999 89
imp 1473 6000
imp 6001 89
imp 1469 6002
imp 6003 89
imp 4344 1789
imp 5851 6005
imp 1734 6006
imp 6004 6007
imp 5827 6008
all 6009
all 6010
all 6011
all 6012
all 6013
all 6014
all 6015
imp 6016 1872
imp 5993 6017
imp 4847 6018
imp 5982 6019
all 6020
all 6021
= 1191 780
imp 6023 89
imp 914 6024
imp 6025 89
imp 6026 89
all 6027
imp 6028 89
imp 550 6029
imp 6030 89
imp 1190 6031
imp 6032 89
imp 1758 3764
imp 1734 6034
imp 3727 6035
imp 1699 6036
all 6037
all 6038
all 6039
all 6040
all 6041
all 6042
all 6043
imp 6044 1872
imp 6033 6045
imp 5505 6046
imp 1638 6047
all 6048
all 6049
all 6050
= 915 1491
imp 6052 89
imp 914 6053
imp 6054 89
imp 6055 89
all 6056
imp 6057 89
imp 550 6058
imp 6059 89
imp 910 6060
imp 6061 89
imp 3929 1792
imp 1699 6063
all 6064
all 6065
all 6066
all 6067
all 6068
all 6069
all 6070
imp 6071 1872
imp 1660 6072
imp 6062 6073
imp 1638 6074
all 6075
all 6076
all 6077
all 6078
spec 1881 252 2540
spec 6079 127 6080
spec 6051 51 6081
spec 6022 216 6082
spec 5958 112 6083
spec 5930 17 6084
spec 1916 216 2540
mp 5891 6085 6086
mp 5444 6087 2540
mp 5431 6088 2540
imp 1849 5915
imp 1734 6090
imp 5914 6091
imp 1825 6092
all 6093
all 6094
all 6095
all 6096
all 6097
all 6098
spec 6099 289 2540
gen 6100
mp 5862 6089 6101
mp 5517 5790 6102
subst 2995 112 17 6103 3644
= 4795 5417
= 51 0
imp 6106 1468
= 289 51
imp 6108 89
all 6109
imp 6110 89
= 7 51
imp 6112 89
all 6113
imp 6114 89
+ 5593 1
= 6116 252
imp 6117 89
imp 6115 6118
imp 6119 89
imp 6120 89
all 6121
imp 6122 89
imp 6111 6123
imp 6124 89
imp 6107 6125
imp 6126 89
imp 236 1432
all 6128
all 6129
imp 6130 276
imp 6131 89
imp 6132 89
imp 232 6133
imp 6134 89
imp 6135 89
all 6136
imp 6137 89
imp 6138 89
all 6139
imp 6140 89
= 5 252
imp 1711 6142
= 169 216
imp 6144 89
all 6145
imp 6146 89
= 2997 569
imp 6148 89
all 6149
imp 6150 89
imp 6151 89
imp 6147 6152
imp 6153 89
imp 1717 6154
imp 6155 89
imp 6143 6156
imp 6157 89
imp 6106 1467
+ 5664 1
= 6160 569
imp 6161 89
imp 6115 6162
imp 6163 89
imp 6164 89
all 6165
imp 6166 89
imp 6111 6167
imp 6168 89
imp 6159 6169
imp 6170 89
imp 6106 2751
* 51 576
+ 6173 1
= 6174 576
imp 6175 89
imp 6115 6176
imp 6177 89
imp 6178 89
all 6179
imp 6180 89
imp 6111 6181
imp 6182 89
imp 6172 6183
imp 6184 89
= 17 569
imp 1711 6186
= 3007 576
imp 6188 89
all 6189
imp 6190 89
imp 6191 89
imp 3006 6192
imp 6193 89
imp 1717 6194
imp 6195 89
imp 6187 6196
imp 6197 89
imp 3243 1165
imp 6171 6199
imp 6141 6200
imp 6198 6201
imp 6185 6202
imp 6141 6203
imp 6106 2778
* 51 747
+ 6206 1
= 6207 747
imp 6208 89
imp 6115 6209
imp 6210 89
imp 6211 89
all 6212
imp 6213 89
imp 6111 6214
imp 6215 89
imp 6205 6216
imp 6217 89
= 112 576
imp 1711 6219
= 1723 747
imp 6221 89
all 6222
imp 6223 89
imp 6224 89
imp 1721 6225
imp 6226 89
imp 1717 6227
imp 6228 89
imp 6220 6229
imp 6230 89
imp 6106 909
+ 4731 1
= 6233 576
imp 6234 89
imp 6115 6235
imp 6236 89
imp 6237 89
all 6238
imp 6239 89
imp 6111 6240
imp 6241 89
imp 6232 6242
imp 6243 89
imp 6244 1789
imp 6141 6245
imp 6231 6246
imp 6218 6247
imp 6141 6248
all 6249
imp 6106 3115
* 51 780
+ 6252 1
= 6253 780
imp 6254 89
imp 6115 6255
imp 6256 89
imp 6257 89
all 6258
imp 6259 89
imp 6111 6260
imp 6261 89
imp 6251 6262
imp 6263 89
= 127 747
imp 1711 6265
= 4653 780
imp 6267 89
all 6268
imp 6269 89
imp 6270 89
imp 4652 6271
imp 6272 89
imp 1717 6273
imp 6274 89
imp 6266 6275
imp 6276 89
= 1611 219
imp 6278 89
all 6279
imp 6280 89
+ 224 252
= 17 6282
imp 6283 89
all 6284
imp 6285 89
imp 6286 89
imp 6281 6287
imp 6288 89
imp 6289 89
imp 6130 6290
imp 6291 89
imp 6292 89
imp 232 6293
imp 6294 89
imp 6295 89
all 6296
imp 6297 89
imp 6298 89
all 6299
imp 6300 89
imp 1787 2996
imp 1860 6302
imp 6301 6303
imp 6277 6304
imp 6264 6305
imp 6141 6306
all 6307
all 6308
imp 6106 3475
* 51 1438
+ 6311 1
= 6312 1438
imp 6313 89
imp 6115 6314
imp 6315 89
imp 6316 89
all 6317
imp 6318 89
imp 6111 6319
imp 6320 89
imp 6310 6321
imp 6322 89
= 112 780
imp 1711 6324
= 1723 1438
imp 6326 89
all 6327
imp 6328 89
imp 6329 89
imp 1721 6330
imp 6331 89
imp 1717 6332
imp 6333 89
imp 6325 6334
imp 6335 89
imp 4847 1789
imp 6301 6337
imp 6336 6338
imp 6323 6339
imp 6141 6340
all 6341
all 6342
all 6343
= 6116 1491
imp 6345 89
imp 6115 6346
imp 6347 89
imp 6348 89
all 6349
imp 6350 89
imp 6111 6351
imp 6352 89
imp 6107 6353
imp 6354 89
imp 6301 5506
imp 1734 6356
imp 6355 6357
imp 6141 6358
all 6359
all 6360
all 6361
all 6362
= 1437 219
imp 6364 89
all 6365
imp 6366 89
+ 224 747
= 17 6368
imp 6369 89
all 6370
imp 6371 89
imp 6372 89
imp 6367 6373
imp 6374 89
imp 6375 89
imp 6130 6376
imp 6377 89
imp 6378 89
imp 232 6379
imp 6380 89
imp 6381 89
all 6382
imp 6383 89
imp 6384 89
all 6385
imp 6386 89
imp 6062 1789
imp 6301 6388
imp 1734 6389
imp 5528 6390
imp 6387 6391
all 6392
all 6393
all 6394
all 6395
all 6396
imp 1849 1790
imp 1734 6398
imp 1710 6399
imp 1825 6400
all 6401
all 6402
all 6403
all 6404
all 6405
all 6406
spec 6407 0 2540
spec 6397 51 6408
spec 6363 252 6409
spec 6344 5 6410
spec 6309 51 6411
spec 6250 127 6412
spec 6204 1 6413
spec 287 216 2540
mp 6141 6414 6415
+ 5593 0
= 6417 252
imp 6418 89
imp 6111 6419
imp 6420 89
imp 6164 6185
+ 218 1
= 6423 576
imp 6424 89
imp 6115 6425
imp 6426 89
= 6233 747
imp 6428 89
imp 6115 6429
imp 6430 89
imp 6431 89
all 6432
imp 6433 89
imp 6111 6434
imp 6435 89
imp 6232 6436
imp 6437 89
imp 6427 6438
all 6439
imp 4884 4847
all 6441
all 6442
spec 930 252 2540
spec 6443 51 6444
spec 6440 252 6445
spec 6422 0 6446
spec 293 0 2540
mp 6111 2540 6448
+ 5664 0
= 6450 1
+ 252 0
add0 252
law 6453
= 6450 4508
spec 56 252 2540
refl 6417
law 6457
subst 6455 5593 252 6456 6458
subst 6451 6452 252 6454 6459
mp 6418 6449 6460
intro 6461
mp 6421 6447 6462
mp 6171 6416 6463
mp 6158 6464 2540
mp 6141 6465 6415
+ 5582 0
= 6467 127
imp 6468 89
imp 6111 6469
imp 6470 89
imp 6120 6171
= 6423 569
imp 6473 89
imp 6115 6474
imp 6475 89
imp 6476 6244
all 6477
imp 2601 1860
all 6479
all 6480
spec 930 127 2540
spec 6481 51 6482
spec 6478 127 6483
spec 6472 0 6484
= 6417 1
add0 127
law 6487
= 6417 4508
spec 56 127 2540
refl 6467
law 6491
subst 6489 5582 127 6490 6492
subst 6486 5628 127 6488 6493
mp 6468 6449 6494
intro 6495
mp 6471 6485 6496
mp 6127 6466 6497
mp 3076 6498 2540
refl 5
law 6500
subst 961 5 1 6499 6501
refl 3206
law 6503
subst 6105 1 5 6502 6504
subst 5483 17 112 6104 6505
subst 5420 3206 127 5482 6506
= 1 5419
imp 4690 5434
imp 5903 6509
spec 4836 112 4867
spec 6510 5 6511
mp 5444 6512 2540
mp 6158 6513 2540
refl 5417
law 6515
subst 6508 5417 252 6514 6516
subst 3651 5417 127 6507 6517
mp 5416 2540 6518
intro 6519
gen 6520
mp 5397 5414 6521
intro 6522
dne 6523
mp 5415 2540 6524
intro 6525
gen 6526
mp 5397 5414 6527
intro 6528
dne 6529
mp 5395 2540 6530
intro 6531
gen 6532
mp 5378 5394 6533
intro 6534
dne 6535
mp 37 2540 6536
intro 6537
gen 6538
mp 5378 5394 6539
intro 6540
dne 6541
mp 104 2540 6542
intro 6543
spec 2532 1 2540
= 1479 747
imp 6546 89
imp 1477 6547
imp 6548 89
imp 6549 89
all 6550
imp 6551 89
imp 1473 6552
imp 6553 89
imp 1469 6554
imp 6555 89
imp 1849 6337
imp 1734 6557
imp 6556 6558
imp 1825 6559
all 6560
all 6561
all 6562
all 6563
all 6564
all 6565
all 6566
subst 6567 5 0 2540 2540
mp 2530 6545 6568
subst 1165 0 1 6569 2540
mp 104 2540 6570
intro 6571
mp 2408 6544 6572
intro 6573
dne 6574
intro 6575
gen 6576
intro 6577
imp 914 2535
spec 6579 1 2540
imp 121 186
imp 797 6581
spec 5354 5 5355
spec 6582 17 6583
mp 436 6584 2540
= 722 6
imp 6586 89
all 6587
imp 6588 89
imp 6589 121
spec 325 5 2540
spec 6590 17 6591
mp 643 6592 2540
mp 432 6585 6593
mp 480 6580 6594
intro 6595
gen 6596
mp 5318 6578 6597
intro 6598
gen 6599
intro 6600
gen 6601
mp 5337 5365 6602
mp 5319 5334 6603
mp 2536 5316 6604
intro 6605
spec 2481 1 2540
= 169 780
imp 6608 89
all 6609
imp 6610 89
imp 6611 1432
all 6612
all 6613
* 2614 5
s 6615
= 722 6616
imp 6617 89
all 6618
imp 6619 89
* 1 6616
+ 6621 112
= 17 6622
imp 6623 89
all 6624
imp 6625 89
imp 6626 89
imp 6620 6627
imp 6628 89
imp 6629 89
imp 6614 6630
imp 6631 89
imp 6632 89
imp 232 6633
imp 6634 89
imp 6635 89
all 6636
imp 6637 89
imp 6638 89
all 6639
imp 6640 89
imp 6641 89
all 6642
spec 2539 112 2541
imp 2507 89
all 6645
imp 6646 89
spec 940 0 2540
spec 6647 1 6648
= 1776 0
imp 6650 89
all 6651
imp 6652 89
imp 6653 89
imp 1775 6654
imp 6655 89
imp 1717 6656
imp 6657 89
imp 3192 6658
imp 6659 89
imp 6660 191
spec 2495 216 2540
spec 6661 1 6662
imp 1711 104
= 2997 5
imp 6665 89
all 6666
imp 6667 89
imp 6668 89
imp 6147 6669
imp 6670 89
imp 1717 6671
imp 6672 89
imp 6664 6673
imp 6674 89
= 915 0
imp 6676 89
imp 914 6677
imp 6678 89
imp 6679 89
all 6680
imp 6681 89
imp 550 6682
imp 6683 89
imp 910 6684
imp 6685 89
= 1159 0
imp 6687 89
imp 1157 6688
imp 6689 89
imp 6690 89
all 6691
imp 6692 89
imp 417 6693
imp 6694 89
imp 2584 6695
imp 6696 89
imp 6697 191
spec 2509 17 2540
spec 6698 5 6699
mp 6686 6700 2540
subst 6675 5 0 6701 2540
mp 6660 6663 6702
= 1499 1441
imp 6704 89
all 6705
imp 6706 89
+ 1446 569
= 17 6708
imp 6709 89
all 6710
imp 6711 89
imp 6712 89
imp 6707 6713
imp 6714 89
imp 6715 89
imp 1435 6716
imp 6717 89
imp 6718 89
imp 232 6719
imp 6720 89
imp 6721 89
all 6722
imp 6723 89
imp 6724 89
all 6725
imp 6726 89
= 1529 0
imp 6728 89
imp 1157 6729
imp 6730 89
imp 6731 89
all 6732
imp 6733 89
imp 417 6734
imp 6735 89
imp 1528 6736
imp 6737 89
= 5 17
imp 1711 6739
= 2997 112
imp 6741 89
all 6742
imp 6743 89
imp 6744 89
imp 6147 6745
imp 6746 89
imp 1717 6747
imp 6748 89
imp 6740 6749
imp 6750 89
= 2762 780
imp 6752 89
imp 2760 6753
imp 6754 89
imp 6755 89
all 6756
imp 6757 89
imp 2756 6758
imp 6759 89
imp 2752 6760
imp 6761 89
imp 3243 104
imp 6762 6763
imp 2848 6764
imp 6751 6765
imp 6738 6766
imp 6727 6767
= 2615 2857
imp 6769 89
all 6770
imp 6771 89
+ 2862 576
= 17 6773
imp 6774 89
all 6775
imp 6776 89
imp 6777 89
imp 6772 6778
imp 6779 89
imp 6780 89
imp 2855 6781
imp 6782 89
imp 6783 89
imp 232 6784
imp 6785 89
imp 6786 89
all 6787
imp 6788 89
imp 6789 89
all 6790
imp 6791 89
imp 1468 1209
= 7 569
imp 6794 89
all 6795
imp 6796 89
+ 1239 1
= 6798 0
imp 6799 89
imp 6797 6800
imp 6801 89
imp 6802 89
all 6803
imp 6804 89
imp 2252 6805
imp 6806 89
imp 6793 6807
imp 6808 89
imp 2778 909
* 747 17
+ 6811 1
= 6812 1438
imp 6813 89
imp 2783 6814
imp 6815 89
imp 6816 89
all 6817
imp 6818 89
imp 2777 6819
imp 6820 89
imp 6810 6821
imp 6822 89
imp 1787 1165
imp 6823 6824
imp 3052 6825
imp 3018 6826
imp 6809 6827
imp 6792 6828
all 6829
= 1437 3089
imp 6831 89
all 6832
imp 6833 89
+ 3094 747
= 17 6835
imp 6836 89
all 6837
imp 6838 89
imp 6839 89
imp 6834 6840
imp 6841 89
imp 6842 89
imp 3087 6843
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
= 1611 3089
imp 6855 89
all 6856
imp 6857 89
+ 3094 252
= 17 6859
imp 6860 89
all 6861
imp 6862 89
imp 6863 89
imp 6858 6864
imp 6865 89
imp 6866 89
imp 3087 6867
imp 6868 89
imp 6869 89
imp 232 6870
imp 6871 89
imp 6872 89
all 6873
imp 6874 89
imp 6875 89
all 6876
imp 6877 89
imp 6878 6388
imp 1734 6879
imp 2521 6880
imp 6854 6881
all 6882
all 6883
= 2669 3148
imp 6885 89
all 6886
imp 6887 89
+ 3153 780
= 17 6889
imp 6890 89
all 6891
imp 6892 89
imp 6893 89
imp 6888 6894
imp 6895 89
imp 6896 89
imp 3145 6897
imp 6898 89
imp 6899 89
imp 232 6900
imp 6901 89
imp 6902 89
all 6903
imp 6904 89
imp 6905 89
all 6906
imp 6907 89
= 2762 0
imp 6909 89
imp 2760 6910
imp 6911 89
imp 6912 89
all 6913
imp 6914 89
imp 2756 6915
imp 6916 89
imp 2752 6917
imp 6918 89
= 112 252
imp 1711 6920
= 1723 569
imp 6922 89
all 6923
imp 6924 89
imp 6925 89
imp 1721 6926
imp 6927 89
imp 1717 6928
imp 6929 89
imp 6921 6930
imp 6931 89
imp 3173 1790
imp 6932 6933
imp 6919 6934
imp 6908 6935
all 6936
all 6937
all 6938
= 169 3752
imp 6940 89
all 6941
imp 6942 89
imp 6943 1432
all 6944
all 6945
* 3981 5
s 6947
= 2701 6948
imp 6949 89
all 6950
imp 6951 89
* 1 6948
+ 6953 1438
= 17 6954
imp 6955 89
all 6956
imp 6957 89
imp 6958 89
imp 6952 6959
imp 6960 89
imp 6961 89
imp 6946 6962
imp 6963 89
imp 6964 89
imp 232 6965
imp 6966 89
imp 6967 89
all 6968
imp 6969 89
imp 6970 89
all 6971
imp 6972 89
= 2910 0
imp 6974 89
imp 2783 6975
imp 6976 89
imp 6977 89
all 6978
imp 6979 89
imp 2777 6980
imp 6981 89
imp 3053 6982
imp 6983 89
= 1611 6948
imp 6985 89
all 6986
imp 6987 89
+ 6953 252
= 17 6989
imp 6990 89
all 6991
imp 6992 89
imp 6993 89
imp 6988 6994
imp 6995 89
imp 6996 89
imp 6946 6997
imp 6998 89
imp 6999 89
imp 232 7000
imp 7001 89
imp 7002 89
all 7003
imp 7004 89
imp 7005 89
all 7006
imp 7007 89
imp 7008 5915
imp 1734 7009
imp 6984 7010
imp 6973 7011
all 7012
all 7013
all 7014
all 7015
= 169 3686
imp 7017 89
all 7018
imp 7019 89
imp 7020 1432
all 7021
all 7022
* 4132 5
s 7024
= 1437 7025
imp 7026 89
all 7027
imp 7028 89
* 1 7025
+ 7030 747
= 17 7031
imp 7032 89
all 7033
imp 7034 89
imp 7035 89
imp 7029 7036
imp 7037 89
imp 7038 89
imp 7023 7039
imp 7040 89
imp 7041 89
imp 232 7042
imp 7043 89
imp 7044 89
all 7045
imp 7046 89
imp 7047 89
all 7048
imp 7049 89
= 1611 7025
imp 7051 89
all 7052
imp 7053 89
+ 7030 252
= 17 7055
imp 7056 89
all 7057
imp 7058 89
imp 7059 89
imp 7054 7060
imp 7061 89
imp 7062 89
imp 7023 7063
imp 7064 89
imp 7065 89
imp 232 7066
imp 7067 89
imp 7068 89
all 7069
imp 7070 89
imp 7071 89
all 7072
imp 7073 89
imp 7074 5942
imp 1734 7075
imp 2521 7076
imp 7050 7077
all 7078
all 7079
all 7080
all 7081
all 7082
imp 1849 6005
imp 1734 7084
imp 2521 7085
imp 1825 7086
all 7087
all 7088
all 7089
all 7090
all 7091
all 7092
spec 7093 569 2540
spec 7083 17 7094
spec 7016 5 7095
spec 6939 1 7096
spec 6884 252 7097
spec 6830 127 7098
spec 6768 112 7099
mp 1849 7100 2540
mp 6686 7101 2540
mp 1787 7102 2540
mp 1825 7103 2540
mp 6556 7104 2540
mp 1734 7105 2540
refl 1
law 7107
subst 1770 1 112 7106 7108
subst 2996 1 0 6703 7109
mp 1209 2540 7110
intro 7111
gen 7112
mp 2577 2579 7113
intro 7114
dne 7115
mp 908 2540 7116
intro 7117
gen 7118
mp 6646 6649 7119
intro 7120
dne 7121
mp 909 2540 7122
intro 7123
gen 7124
mp 6643 6644 7125
intro 7126
dne 7127
intro 7128
intro 7129
intro 7130
gen 7131
gen 7132
gen 7133
gen 7134
mp 2480 6607 7135
subst 1770 1 0 7136 7108
intro 7137
gen 7138
mp 2533 6606 7139
intro 7140
imp 909 1922
* 17 0
+ 7143 1
= 7144 0
imp 7145 89
imp 480 7146
imp 7147 89
imp 7148 89
all 7149
imp 7150 89
imp 298 7151
imp 7152 89
imp 7142 7153
imp 7154 89
= 1191 0
imp 7156 89
imp 914 7157
imp 7158 89
imp 7159 89
all 7160
imp 7161 89
imp 550 7162
imp 7163 89
imp 1190 7164
imp 7165 89
imp 7166 104
imp 6686 7167
= 147 0
imp 7169 89
imp 1157 7170
imp 7171 89
imp 7172 89
all 7173
imp 7174 89
imp 417 7175
imp 7176 89
imp 1210 7177
imp 7178 89
imp 6697 104
imp 7179 7180
all 7181
all 7168
all 7183
spec 1207 0 2540
spec 7184 5 7185
spec 7182 1 7186
spec 7168 0 7187
mp 2507 7188 2540
intro 5735
mp 7142 2540 7190
* 5 0
+ 7192 0
= 7193 0
imp 7194 89
imp 298 7195
imp 7196 89
spec 7149 0 2540
mp 298 2540 2540
+ 7143 0
= 7200 1
+ 0 0
add0 0
law 7203
= 7200 4508
mul0 5
law 7206
refl 7193
law 7208
subst 7205 7192 0 7207 7209
subst 7201 7202 0 7204 7210
mp 7194 7199 7211
intro 7212
mp 7197 7198 7213
intro 7214
intro 7215
mp 7152 7191 7216
intro 7217
mp 7155 7189 7218
intro 7219
gen 7220
gen 7221
mp 2510 7141 7222
intro 7223
+ 70 0
= 7225 0
imp 7226 89
all 7227
imp 7228 89
imp 7229 89
imp 298 7230
imp 7231 89
imp 298 7232
imp 7233 89
imp 7142 7234
imp 7235 89
= 1287 0
imp 7237 89
all 7238
imp 7239 89
imp 7240 89
imp 797 7241
imp 7242 89
imp 550 7243
imp 7244 89
imp 910 7245
imp 7246 89
= 944 0
imp 7248 89
all 7249
imp 7250 89
imp 7251 89
imp 480 7252
imp 7253 89
imp 550 7254
imp 7255 89
imp 1190 7256
imp 7257 89
imp 7258 104
imp 7247 7259
= 169 127
imp 7261 89
all 7262
imp 7263 89
* 127 1
+ 7265 17
= 7266 0
imp 7267 89
all 7268
imp 7269 89
imp 7270 89
imp 7264 7271
imp 7272 89
imp 417 7273
imp 7274 89
imp 1210 7275
imp 7276 89
+ 7265 5
= 7278 0
imp 7279 89
all 7280
imp 7281 89
imp 7282 89
imp 914 7283
imp 7284 89
imp 417 7285
imp 7286 89
imp 2584 7287
imp 7288 89
imp 7289 104
imp 7277 7290
all 7291
all 7260
all 7293
spec 1303 0 2540
spec 7294 5 7295
spec 7292 1 7296
spec 7260 0 7297
mp 2493 7298 2540
spec 7227 0 2540
mp 7194 7300 7211
intro 7301
mp 7229 7199 7302
intro 7303
intro 7304
mp 7233 7191 7305
intro 7306
mp 7236 7299 7307
intro 7308
gen 7309
gen 7310
mp 2496 7224 7311
intro 7312
imp 2452 89
all 7314
imp 7315 89
spec 2190 216 2540
spec 7316 1 7317
imp 2555 89
spec 940 17 2540
spec 7319 1 7320
= 0 51
imp 302 5727
spec 189 0 2540
spec 7323 51 7324
mp 6111 7325 6448
= 1499 6616
imp 7327 89
all 7328
imp 7329 89
+ 6621 569
= 17 7331
imp 7332 89
all 7333
imp 7334 89
imp 7335 89
imp 7330 7336
imp 7337 89
imp 7338 89
imp 6614 7339
imp 7340 89
imp 7341 89
imp 232 7342
imp 7343 89
imp 7344 89
all 7345
imp 7346 89
imp 7347 89
all 7348
imp 7349 89
= 1529 569
imp 7351 89
imp 1157 7352
imp 7353 89
imp 7354 89
all 7355
imp 7356 89
imp 417 7357
imp 7358 89
imp 1528 7359
imp 7360 89
imp 1711 961
= 1776 112
imp 7363 89
all 7364
imp 7365 89
imp 7366 89
imp 1775 7367
imp 7368 89
imp 1717 7369
imp 7370 89
imp 7362 7371
imp 7372 89
imp 7373 1049
imp 7361 7374
imp 7350 7375
= 169 1438
imp 7377 89
all 7378
imp 7379 89
imp 7380 1432
all 7381
all 7382
* 1436 5
s 7384
= 2615 7385
imp 7386 89
all 7387
imp 7388 89
* 1 7385
+ 7390 576
= 17 7391
imp 7392 89
all 7393
imp 7394 89
imp 7395 89
imp 7389 7396
imp 7397 89
imp 7398 89
imp 7383 7399
imp 7400 89
imp 7401 89
imp 232 7402
imp 7403 89
imp 7404 89
all 7405
imp 7406 89
imp 7407 89
all 7408
imp 7409 89
imp 1468 909
* 252 17
+ 7412 1
= 7413 576
imp 7414 89
imp 6797 7415
imp 7416 89
imp 7417 89
all 7418
imp 7419 89
imp 2252 7420
imp 7421 89
imp 7411 7422
imp 7423 89
imp 7424 2464
imp 7410 7425
all 7426
imp 1860 2464
imp 1849 7428
all 7429
all 7430
imp 2412 1209
= 8 569
imp 7433 89
all 7434
imp 7435 89
= 1499 1417
imp 7437 89
all 7438
imp 7439 89
imp 7440 89
imp 7436 7441
imp 7442 89
imp 7443 89
imp 6641 7444
imp 7445 89
imp 7446 89
all 7447
imp 7448 89
imp 2252 7449
imp 2417 7450
imp 7451 89
imp 6793 7452
imp 7453 89
imp 7454 89
imp 7432 7455
imp 7456 89
imp 1468 89
imp 1467 89
imp 1467 191
= 8 576
imp 7461 89
all 7462
imp 7463 89
= 2615 1417
imp 7465 89
all 7466
imp 7467 89
imp 7468 89
imp 7464 7469
imp 7470 89
imp 7471 89
imp 2431 7472
imp 7473 89
imp 7474 89
all 7475
imp 7476 89
imp 1473 7477
imp 2417 7478
imp 7479 89
imp 7460 7480
imp 7481 89
imp 7482 89
imp 2413 7483
imp 7484 89
imp 4847 2464
imp 1638 7486
all 7487
all 7488
all 7489
imp 7485 7490
imp 7459 7491
spec 2472 127 2540
spec 7492 112 7493
mp 7458 7494 2540
mp 7457 7495 2540
spec 7431 17 7496
spec 7427 5 7497
spec 7376 1 7498
mp 1638 7499 2540
mp 2463 7500 2540
mp 1787 7501 2540
imp 7373 191
imp 7361 7503
imp 7350 7504
imp 7424 2474
imp 7410 7506
all 7507
imp 1860 2474
imp 1849 7509
all 7510
all 7511
imp 4847 2474
imp 1638 7513
all 7514
all 7515
all 7516
spec 7517 112 2540
spec 7512 17 7518
spec 7508 5 7519
spec 7505 1 7520
mp 1638 7521 2540
mp 2463 7522 2540
mp 1787 7523 2540
subst 1770 1 0 7524 7108
subst 2531 1 51 7502 7525
mp 7322 7326 7526
mp 89 2540 7527
intro 7528
gen 7529
mp 2577 2579 7530
intro 7531
dne 7532
mp 89 2540 7533
intro 7534
gen 7535
mp 5391 7321 7536
intro 7537
dne 7538
mp 89 2540 7539
intro 7540
gen 7541
mp 2538 2542 7542
intro 7543
dne 7544
mp 89 2540 7545
intro 7546
gen 7547
mp 7315 7318 7548
intro 7549
dne 7550
intro 7551
dne 7552
intro 7553
gen 7554
mp 2482 7313 7555
intro 7556
spec 2204 1 2540
imp 337 1165
imp 121 7559
spec 214 5 2540
spec 7560 51 7561
imp 1928 89
imp 2107 89
imp 7564 2150
spec 2021 51 2540
spec 7565 5 7566
= 1611 252
imp 7568 89
all 7569
imp 7570 89
spec 181 127 2540
+ 4379 1
= 7573 252
imp 7574 89
all 7575
imp 7576 89
= 1611 4379
imp 7578 89
all 7579
imp 7580 89
= 1499 2666
imp 7582 89
all 7583
imp 7584 89
+ 2666 1
= 7586 5
imp 7587 89
all 7588
imp 7589 89
imp 7590 5575
imp 7585 7591
= 2615 17
imp 7593 89
all 7594
imp 7595 89
imp 108 2951
imp 7596 7597
all 7598
* 17 216
spec 125 618 2540
spec 7599 7600 7601
spec 7592 127 7602
= 4794 1
+ 17 17
= 1 4379
= 4379 1
* 17 4726
* 112 4726
= 7609 1
* 17 51
+ 7611 7611
* 112 51
+ 7613 7613
= 7614 1
+ 17 7611
+ 112 7613
= 7617 113
spec 53 17 2540
refl 7616
law 7620
subst 7618 7611 17 7619 7621
+ 1 7613
= 7614 7623
refl 7612
law 7625
subst 7624 7611 17 7619 7626
subst 7615 7616 7605 7622 7627
* 112 289
+ 7613 311
= 7629 7630
* 127 8
+ 1158 7265
= 7632 7633
all 7634
spec 74 17 2540
spec 7635 51 7636
spec 7631 51 7637
subst 7610 7612 7605 7628 7638
= 4379 311
refl 7600
law 7641
subst 7640 216 4726 4776 7642
subst 7607 7608 7605 7639 7643
subst 7606 7600 7605 7644 7642
* 4726 112
= 7646 1
+ 5606 5606
= 7648 1
+ 112 5606
= 7650 113
spec 56 17 2540
refl 4735
law 7653
subst 7651 4731 17 7652 7654
+ 1 5606
= 7648 7656
refl 4732
law 7658
subst 7657 4731 17 7652 7659
subst 7649 4735 7605 7655 7660
spec 4749 17 4756
subst 7647 4732 7605 7661 7662
= 4794 1127
refl 3205
law 7665
subst 7664 216 4726 4776 7666
subst 7604 4728 7605 7663 7667
subst 7604 7605 7600 7645 7668
= 1 4794
subst 7670 3205 7605 7668 7666
subst 7607 7605 3205 7671 7644
= 169 1436
imp 7673 89
all 7674
imp 7675 89
imp 7676 1432
all 7677
all 7678
s 2624
+ 7680 1
s 846
* 7682 5
s 7683
= 7681 7684
imp 7685 89
all 7686
imp 7687 89
* 1 7684
+ 7689 2624
= 17 7690
imp 7691 89
all 7692
imp 7693 89
imp 7694 89
imp 7688 7695
imp 7696 89
imp 7697 89
imp 7679 7698
imp 7699 89
imp 7700 89
imp 232 7701
imp 7702 89
imp 7703 89
all 7704
imp 7705 89
imp 7706 89
all 7707
imp 7708 89
= 619 618
imp 7710 89
all 7711
imp 7712 89
imp 2412 1468
= 722 7385
imp 7715 89
all 7716
imp 7717 89
+ 7390 112
= 17 7719
imp 7720 89
all 7721
imp 7722 89
imp 7723 89
imp 7718 7724
imp 7725 89
imp 7726 89
imp 7383 7727
imp 7728 89
imp 7729 89
imp 232 7730
imp 7731 89
imp 7732 89
all 7733
imp 7734 89
imp 7735 89
all 7736
imp 7737 89
imp 7738 7472
imp 7739 89
imp 7740 89
all 7741
imp 7742 89
imp 1473 7743
imp 2417 7744
imp 7745 89
imp 1469 7746
imp 7747 89
imp 7748 89
imp 7714 7749
imp 7750 89
= 1611 620
imp 7752 89
all 7753
imp 7754 89
= 169 1500
imp 7756 89
all 7757
imp 7758 89
imp 7759 1432
all 7760
all 7761
s 2614
* 7763 5
s 7764
= 722 7765
imp 7766 89
all 7767
imp 7768 89
* 1 7765
+ 7770 112
= 17 7771
imp 7772 89
all 7773
imp 7774 89
imp 7775 89
imp 7769 7776
imp 7777 89
imp 7778 89
imp 7762 7779
imp 7780 89
imp 7781 89
imp 232 7782
imp 7783 89
imp 7784 89
all 7785
imp 7786 89
imp 7787 89
all 7788
imp 7789 89
imp 7790 5575
imp 7755 7791
imp 7751 7792
imp 2417 7793
imp 2412 1467
= 722 1502
imp 7796 89
all 7797
imp 7798 89
+ 1507 112
= 17 7800
imp 7801 89
all 7802
imp 7803 89
imp 7804 89
imp 7799 7805
imp 7806 89
imp 7807 89
imp 1498 7808
imp 7809 89
imp 7810 89
imp 232 7811
imp 7812 89
imp 7813 89
all 7814
imp 7815 89
imp 7816 89
all 7817
imp 7818 89
= 8 747
imp 7820 89
all 7821
imp 7822 89
= 1437 1417
imp 7824 89
all 7825
imp 7826 89
imp 7827 89
imp 7823 7828
imp 7829 89
imp 7830 89
imp 7819 7831
imp 7832 89
imp 7833 89
all 7834
imp 7835 89
imp 2756 7836
imp 2417 7837
imp 7838 89
imp 2752 7839
imp 7840 89
imp 7841 89
imp 7795 7842
imp 7843 89
imp 2431 2951
imp 5571 7845
imp 7844 7846
imp 2417 7847
all 7848
imp 2412 908
imp 2778 908
imp 1610 2303
imp 7852 89
imp 7853 89
imp 232 7854
imp 7855 89
imp 7856 89
all 7857
imp 7858 89
imp 7859 89
all 7860
imp 7861 89
= 8 780
imp 7863 89
all 7864
imp 7865 89
= 2669 1417
imp 7867 89
all 7868
imp 7869 89
imp 7870 89
imp 7866 7871
imp 7872 89
imp 7873 89
imp 7862 7874
imp 7875 89
imp 7876 89
all 7877
imp 7878 89
imp 2777 7879
imp 2417 7880
imp 7881 89
imp 7851 7882
imp 7883 89
imp 7884 89
imp 7850 7885
imp 7886 89
= 1437 5
imp 7888 89
all 7889
imp 7890 89
imp 2431 7891
imp 2343 7892
imp 7887 7893
imp 2417 7894
all 7895
all 7896
= 1611 1417
imp 7898 89
all 7899
imp 7900 89
imp 7901 89
imp 2318 7902
imp 7903 89
imp 7904 89
imp 7862 7905
imp 7906 89
imp 7907 89
all 7908
imp 7909 89
imp 417 7910
imp 2417 7911
imp 7912 89
imp 1528 7913
imp 7914 89
imp 7915 89
imp 7850 7916
imp 7917 89
imp 2431 2347
imp 2343 7919
imp 7918 7920
imp 2417 7921
all 7922
all 7923
all 7924
spec 2371 216 2540
spec 7925 127 7926
spec 7897 112 7927
spec 7849 356 7928
spec 7794 7600 7929
mp 2417 7930 5719
mp 7457 7931 2540
spec 92 356 2540
mp 7713 7932 7933
= 4381 7765
imp 7935 89
all 7936
imp 7937 89
+ 7770 4379
= 17 7939
imp 7940 89
all 7941
imp 7942 89
imp 7943 89
imp 7938 7944
imp 7945 89
imp 7946 89
imp 7762 7947
imp 7948 89
imp 7949 89
imp 232 7950
imp 7951 89
imp 7952 89
all 7953
imp 7954 89
imp 7955 89
all 7956
imp 7957 89
imp 6641 7958
spec 4435 112 4436
spec 7959 17 7960
mp 1638 7961 2540
mp 7709 7934 7962
subst 5575 7600 3205 7672 7963
subst 5575 3205 7600 7669 7964
mp 7581 7603 7965
imp 1928 7577
imp 7577 1928
imp 7968 89
imp 7967 7969
all 2586
imp 7971 89
imp 337 7972
imp 7972 337
imp 7974 89
imp 7973 7975
imp 7976 89
imp 7361 7977
imp 417 7978
* 252 5
+ 7980 1
= 7981 576
imp 7982 89
all 7983
imp 7984 89
imp 204 7985
imp 7985 204
imp 7987 89
imp 7986 7988
imp 7989 89
imp 7424 7990
imp 2252 7991
all 7992
all 5984
imp 7994 89
imp 204 7995
imp 7995 204
imp 7997 89
imp 7996 7998
imp 7999 89
imp 1860 8000
imp 550 8001
all 8002
all 8003
spec 2384 127 2540
spec 8004 17 8005
spec 7993 5 8006
spec 7979 216 8007
imp 6641 302
spec 2885 112 2888
spec 8009 17 8010
mp 1638 8011 2540
mp 550 8008 8012
mp 2463 8013 2540
mp 7967 2540 2540
intro 8015
intro 8016
mp 7970 8014 8017
intro 8018
dne 8019
mp 1928 8020 2540
mp 7577 7966 8021
mp 7571 7572 8022
intro 8023
mp 7563 7567 8024
mp 1921 7562 8025
+ 7613 1
= 8027 252
imp 8028 89
all 8029
imp 8030 89
imp 298 8031
imp 8031 298
imp 8033 89
imp 8032 8034
spec 7979 51 8007
mp 550 8036 8012
mp 2463 8037 2540
mp 8033 2540 2540
intro 8039
intro 8040
mp 8035 8038 8041
intro 8042
dne 8043
= 113 252
imp 8045 89
all 8046
imp 8047 89
= 8027 112
imp 8049 89
all 8050
imp 8051 89
* 127 51
+ 8053 1
= 8054 127
imp 8055 89
all 8056
imp 8057 89
= 8054 5
imp 8059 89
all 8060
imp 8061 89
imp 692 8062
imp 8058 8063
* 252 51
+ 8065 1
= 8066 17
imp 8067 89
all 8068
imp 8069 89
= 8066 5
imp 8071 89
all 8072
imp 8073 89
imp 108 8074
imp 8070 8075
all 8076
spec 125 7611 2540
spec 8077 17 8078
spec 8064 127 8079
= 7611 17
= 7613 1
imp 8082 8062
spec 110 7611 2540
spec 8083 17 8084
mp 8081 8085 7619
mp 8052 8080 8086
= 2266 252
imp 8088 89
all 8089
imp 8090 89
= 128 569
imp 8092 89
all 8093
imp 8094 89
+ 569 1
= 8096 5
imp 8097 89
all 8098
imp 8099 89
imp 8100 692
imp 8095 8101
= 2266 17
imp 8103 89
all 8104
imp 8105 89
imp 108 5688
imp 8106 8107
all 8108
spec 125 17 2540
spec 8109 127 8110
spec 8102 127 8111
imp 6641 7436
imp 8091 8113
imp 7751 8114
imp 1473 8115
= 25 569
imp 8117 89
all 8118
imp 8119 89
imp 2431 7464
imp 8120 8121
imp 7844 8122
imp 2756 8123
all 8124
imp 2431 7823
imp 432 8126
imp 7887 8127
imp 2777 8128
all 8129
all 8130
imp 2431 421
imp 432 8132
imp 7918 8133
imp 417 8134
all 8135
all 8136
all 8137
spec 2406 216 2540
spec 8138 127 8139
spec 8131 112 8140
spec 8125 112 8141
spec 8116 17 8142
= 0 127
imp 8144 89
= 2 252
imp 8146 89
all 8147
imp 8148 89
spec 5729 127 5730
spec 97 127 2540
mp 8149 8150 8151
subst 191 0 127 2540 5735
mp 1468 2540 8153
intro 8154
mp 8145 8152 8155
mp 2252 8143 8156
mp 7457 8157 2540
mp 5684 8158 5741
mp 1638 8159 2540
mp 8048 8112 8160
= 127 127
= 252 1
imp 8163 8100
spec 110 127 2540
spec 8164 127 8165
mp 8162 8166 4719
mp 8091 8161 8167
mp 8048 8087 8168
mp 8031 8044 8169
mp 298 8026 8170
subst 6675 5 51 8171 2540
mp 2203 7558 8172
intro 8173
intro 8174
intro 8175
gen 8176
gen 8177
gen 8178
intro 8179
intro 8180
gen 8181
gen 8182
mp 2473 7557 8183
intro 8184
imp 2270 89
= 217 569
imp 8187 89
all 8188
imp 8189 89
= 8096 51
imp 8191 89
all 8192
imp 8193 89
imp 8194 1209
* 5 1491
s 8196
+ 8197 1
= 8198 258
imp 8199 89
all 8200
imp 8201 89
+ 263 8196
= 127 8203
imp 8204 89
all 8205
imp 8206 89
imp 8207 89
imp 8202 8208
imp 8209 89
imp 251 8210
imp 6611 8211
all 8212
all 8213
imp 8214 6630
imp 8215 89
imp 8216 89
imp 232 8217
imp 8218 89
imp 8219 89
all 8220
imp 8221 89
imp 8222 89
all 8223
imp 8224 89
= 1499 815
imp 8226 89
all 8227
imp 8228 89
imp 8229 89
imp 7436 8230
imp 8231 89
imp 8232 89
imp 8225 8233
imp 8234 89
imp 8235 89
all 8236
imp 8237 89
imp 2252 8238
imp 8190 8239
imp 8240 89
imp 6793 8241
imp 8242 89
imp 8243 89
imp 8195 8244
imp 8245 89
= 113 127
imp 8247 89
all 8248
imp 8249 89
imp 1080 2287
all 8251
all 8252
imp 8253 1115
imp 8254 89
imp 8255 89
imp 232 8256
imp 8257 89
imp 8258 89
all 8259
imp 8260 89
imp 8261 89
all 8262
imp 8263 89
imp 8264 2318
imp 8250 8265
imp 8246 8266
imp 2252 8267
imp 8190 8268
= 217 576
imp 8270 89
all 8271
imp 8272 89
= 2938 51
imp 8274 89
all 8275
imp 8276 89
imp 8277 1468
* 5 1412
s 8279
+ 8280 1
= 8281 258
imp 8282 89
all 8283
imp 8284 89
+ 263 8279
= 127 8286
imp 8287 89
all 8288
imp 8289 89
imp 8290 89
imp 8285 8291
imp 8292 89
imp 251 8293
imp 7380 8294
all 8295
all 8296
imp 8297 7727
imp 8298 89
imp 8299 89
imp 232 8300
imp 8301 89
imp 8302 89
all 8303
imp 8304 89
imp 8305 89
all 8306
imp 8307 89
= 2615 1081
imp 8309 89
all 8310
imp 8311 89
imp 8312 89
imp 7464 8313
imp 8314 89
imp 8315 89
imp 8308 8316
imp 8317 89
imp 8318 89
all 8319
imp 8320 89
imp 1473 8321
imp 8273 8322
imp 8323 89
imp 1469 8324
imp 8325 89
imp 8326 89
imp 8278 8327
imp 8328 89
= 25 252
imp 8330 89
all 8331
imp 8332 89
imp 740 8211
all 8334
all 8335
imp 8336 834
imp 8337 89
imp 8338 89
imp 232 8339
imp 8340 89
imp 8341 89
all 8342
imp 8343 89
imp 8344 89
all 8345
imp 8346 89
imp 8347 7436
imp 8333 8348
imp 8329 8349
imp 1473 8350
imp 8273 8351
all 8352
= 217 747
imp 8354 89
all 8355
imp 8356 89
= 2943 51
imp 8358 89
all 8359
imp 8360 89
imp 8361 908
imp 2751 908
* 5 1670
s 8364
+ 8365 1
= 8366 258
imp 8367 89
all 8368
imp 8369 89
+ 263 8364
= 127 8371
imp 8372 89
all 8373
imp 8374 89
imp 8375 89
imp 8370 8376
imp 8377 89
imp 251 8378
imp 1607 8379
all 8380
all 8381
imp 8382 2303
imp 8383 89
imp 8384 89
imp 232 8385
imp 8386 89
imp 8387 89
all 8388
imp 8389 89
imp 8390 89
all 8391
imp 8392 89
= 1437 1335
imp 8394 89
all 8395
imp 8396 89
imp 8397 89
imp 7823 8398
imp 8399 89
imp 8400 89
imp 8393 8401
imp 8402 89
imp 8403 89
all 8404
imp 8405 89
imp 2756 8406
imp 8357 8407
imp 8408 89
imp 8363 8409
imp 8410 89
imp 8411 89
imp 8362 8412
imp 8413 89
imp 740 8294
all 8415
all 8416
imp 8417 834
imp 8418 89
imp 8419 89
imp 232 8420
imp 8421 89
imp 8422 89
all 8423
imp 8424 89
imp 8425 89
all 8426
imp 8427 89
imp 8428 7464
imp 432 8429
imp 8414 8430
imp 2756 8431
imp 8357 8432
all 8433
all 8434
= 217 780
imp 8436 89
all 8437
imp 8438 89
= 2958 51
imp 8440 89
all 8441
imp 8442 89
imp 8443 908
* 5 3080
s 8445
+ 8446 1
= 8447 258
imp 8448 89
all 8449
imp 8450 89
+ 263 8445
= 127 8452
imp 8453 89
all 8454
imp 8455 89
imp 8456 89
imp 8451 8457
imp 8458 89
imp 251 8459
imp 1607 8460
all 8461
all 8462
imp 8463 2303
imp 8464 89
imp 8465 89
imp 232 8466
imp 8467 89
imp 8468 89
all 8469
imp 8470 89
imp 8471 89
all 8472
imp 8473 89
= 1611 2272
imp 8475 89
all 8476
imp 8477 89
imp 8478 89
imp 2318 8479
imp 8480 89
imp 8481 89
imp 8474 8482
imp 8483 89
imp 8484 89
all 8485
imp 8486 89
imp 417 8487
imp 8439 8488
imp 8489 89
imp 1528 8490
imp 8491 89
imp 8492 89
imp 8444 8493
imp 8494 89
imp 740 8379
all 8496
all 8497
imp 8498 834
imp 8499 89
imp 8500 89
imp 232 8501
imp 8502 89
imp 8503 89
all 8504
imp 8505 89
imp 8506 89
all 8507
imp 8508 89
imp 8509 421
imp 432 8510
imp 8495 8511
imp 417 8512
imp 8439 8513
all 8514
all 8515
all 8516
spec 2394 127 2540
spec 8517 112 8518
spec 8435 17 8519
spec 8353 5 8520
spec 8269 1 8521
imp 8100 89
imp 8523 6797
spec 616 127 2540
spec 8524 51 8525
mp 8186 8526 2540
mp 2265 8522 8527
mp 417 8528 2540
mp 2339 8529 2540
mp 432 8530 2540
mp 1364 8531 2540
mp 421 2540 8532
intro 8533
imp 236 1350
all 8535
all 8536
imp 8537 1037
imp 8538 89
imp 8539 89
imp 232 8540
imp 8541 89
imp 8542 89
all 8543
imp 8544 89
imp 8545 89
all 8546
imp 8547 89
imp 236 2287
all 8549
all 8550
imp 8551 1037
imp 8552 89
imp 8553 89
imp 232 8554
imp 8555 89
imp 8556 89
all 8557
imp 8558 89
imp 8559 89
all 8560
imp 8561 89
imp 8562 1049
spec 1051 127 2540
spec 8563 1 8564
imp 568 2287
all 8566
all 8567
* 356 5
s 8569
= 619 8570
imp 8571 89
all 8572
imp 8573 89
* 1 8570
+ 8575 127
= 17 8576
imp 8577 89
all 8578
imp 8579 89
imp 8580 89
imp 8574 8581
imp 8582 89
imp 8583 89
imp 8568 8584
imp 8585 89
imp 8586 89
imp 232 8587
imp 8588 89
imp 8589 89
all 8590
imp 8591 89
imp 8592 89
all 8593
imp 8594 89
= 25 0
imp 8596 89
all 8597
imp 8598 89
spec 2396 5 2540
imp 8194 191
imp 1468 191
imp 8347 8233
imp 8603 89
imp 8604 89
all 8605
imp 8606 89
imp 2252 8607
imp 8190 8608
imp 8609 89
imp 8602 8610
imp 8611 89
imp 8612 89
imp 8601 8613
imp 8614 89
imp 8615 191
imp 8194 8616
imp 8277 191
= 722 1081
imp 8619 89
all 8620
imp 8621 89
imp 8622 89
imp 337 8623
imp 8624 89
imp 8625 89
imp 8428 8626
imp 8627 89
imp 8628 89
all 8629
imp 8630 89
imp 298 8631
imp 8273 8632
imp 8633 89
imp 932 8634
imp 8635 89
imp 8636 89
imp 8618 8637
imp 8638 89
imp 8639 191
imp 8277 8640
all 8641
spec 2401 127 2540
spec 8642 112 8643
spec 8617 17 8644
mp 2270 8645 2540
mp 2339 8646 2540
subst 121 17 0 8647 2540
mp 8599 8600 8648
subst 8595 5 0 8649 2540
mp 8548 8565 8650
subst 1770 1 51 8651 7108
subst 2318 51 1 8652 2540
mp 421 2540 8653
intro 8654
mp 8186 8534 8655
intro 8656
dne 8657
intro 8658
intro 8659
intro 8660
intro 8661
gen 8662
gen 8663
gen 8664
gen 8665
gen 8666
mp 2407 8185 8667
intro 8668
mp 1976 2540 2540
intro 8670
intro 8671
mp 2011 2540 8672
intro 8673
dne 8674
mp 1975 8675 2540
intro 8676
intro 8677
gen 8678
gen 8679
gen 8680
mp 2402 8669 8681
intro 8682
spec 214 1 2540
spec 213 0 8684
mp 2160 8685 2540
mp 97 8686 4625
intro 8687
gen 8688
mp 2397 8683 8689
intro 8690
imp 8615 8607
imp 2252 8692
imp 8190 8693
imp 8639 8631
imp 298 8695
imp 8273 8696
all 8697
spec 2017 127 2540
spec 8698 112 8699
spec 8694 17 8700
mp 2265 8701 2540
mp 417 8702 2540
mp 2339 8703 2540
= 128 17
imp 8705 89
all 8706
imp 8707 89
imp 108 692
imp 8708 8709
all 8710
spec 125 5 2540
spec 8711 1 8712
spec 123 127 8713
imp 8253 1317
imp 8715 89
imp 8716 89
imp 232 8717
imp 8718 89
imp 8719 89
all 8720
imp 8721 89
imp 8722 89
all 8723
imp 8724 89
= 128 252
imp 8726 89
all 8727
imp 8728 89
imp 1607 8211
all 8730
all 8731
imp 8732 1627
imp 8733 89
imp 8734 89
imp 232 8735
imp 8736 89
imp 8737 89
all 8738
imp 8739 89
imp 8740 89
all 8741
imp 8742 89
imp 8225 121
imp 8743 8744
imp 8729 8745
imp 2756 8746
= 2266 569
imp 8748 89
all 8749
imp 8750 89
imp 6611 8294
all 8752
all 8753
= 619 6616
imp 8755 89
all 8756
imp 8757 89
+ 6621 127
= 17 8759
imp 8760 89
all 8761
imp 8762 89
imp 8763 89
imp 8758 8764
imp 8765 89
imp 8766 89
imp 8754 8767
imp 8768 89
imp 8769 89
imp 232 8770
imp 8771 89
imp 8772 89
all 8773
imp 8774 89
imp 8775 89
all 8776
imp 8777 89
imp 8308 108
imp 8778 8779
imp 8751 8780
imp 2777 8781
all 8782
= 8096 112
imp 8784 89
all 8785
imp 8786 89
imp 7380 8379
all 8788
all 8789
= 619 7385
imp 8791 89
all 8792
imp 8793 89
+ 7390 127
= 17 8795
imp 8796 89
all 8797
imp 8798 89
imp 8799 89
imp 8794 8800
imp 8801 89
imp 8802 89
imp 8790 8803
imp 8804 89
imp 8805 89
imp 232 8806
imp 8807 89
imp 8808 89
all 8809
imp 8810 89
imp 8811 89
all 8812
imp 8813 89
imp 1080 8379
all 8815
all 8816
imp 8817 1115
imp 8818 89
imp 8819 89
imp 232 8820
imp 8821 89
imp 8822 89
all 8823
imp 8824 89
imp 8825 89
all 8826
imp 8827 89
imp 8828 108
imp 8814 8829
imp 8787 8830
imp 3120 8831
all 8832
all 8833
imp 8463 2229
imp 8835 89
imp 8836 89
imp 232 8837
imp 8838 89
imp 8839 89
all 8840
imp 8841 89
imp 8842 89
all 8843
imp 8844 89
imp 1080 8460
all 8846
all 8847
imp 8848 1115
imp 8849 89
imp 8850 89
imp 232 8851
imp 8852 89
imp 8853 89
all 8854
imp 8855 89
imp 8856 89
all 8857
imp 8858 89
imp 8859 108
imp 8845 8860
imp 132 8861
imp 3474 8862
all 8863
all 8864
all 8865
spec 2260 252 2540
spec 8866 17 8867
spec 8834 112 8868
spec 8783 5 8869
spec 8747 1 8870
imp 2107 302
imp 1717 8872
imp 108 302
imp 298 8874
all 8875
spec 125 51 2540
spec 8876 216 8877
spec 8873 252 8878
spec 102 51 2540
mp 1717 8879 8880
mp 8190 8881 2540
mp 1473 8871 8882
mp 8250 8883 2540
mp 8725 8884 2540
mp 2314 8885 2540
mp 108 8714 8886
mp 2318 8887 2540
intro 8888
mp 2322 2540 2540
intro 8890
intro 8891
mp 2324 2540 8892
intro 8893
dne 8894
mp 2322 8889 8895
intro 8896
mp 2318 2540 2540
intro 8898
intro 8899
mp 2324 2540 8900
intro 8901
dne 8902
mp 2318 8897 8903
intro 8904
mp 2325 2540 2540
intro 8906
intro 8907
mp 2327 2540 8908
intro 8909
dne 8910
mp 2325 8905 8911
intro 8912
mp 2314 2540 2540
intro 8914
intro 8915
mp 2327 2540 8916
intro 8917
dne 8918
mp 2314 8913 8919
intro 8920
mp 2328 8921 2540
mp 8333 2540 8922
intro 8923
gen 8924
mp 2330 8704 8925
intro 8926
dne 8927
intro 8928
intro 8929
intro 8930
intro 8931
intro 8932
gen 8933
gen 8934
gen 8935
gen 8936
gen 8937
mp 2395 8691 8938
intro 8939
all 917
imp 8941 89
= 1191 406
imp 8943 89
all 8944
imp 8945 89
= 147 1148
imp 8947 89
all 8948
imp 8949 89
= 1529 5
imp 8951 89
all 8952
imp 8953 89
= 147 5
imp 8955 89
all 8956
imp 8957 89
imp 8954 8958
imp 8950 8959
+ 1373 1
= 8961 17
imp 8962 89
all 8963
imp 8964 89
= 8961 5
imp 8966 89
all 8967
imp 8968 89
imp 108 8969
imp 8965 8970
all 8971
spec 125 70 2540
spec 8972 69 8973
spec 8960 112 8974
= 113 112
imp 8976 89
all 8977
imp 8978 89
= 147 1158
imp 8980 89
all 8981
imp 8982 89
imp 108 8983
imp 5684 8984
= 7413 7980
imp 8986 89
all 8987
imp 8988 89
imp 108 8989
imp 8091 8990
all 8991
* 569 17
+ 8993 1
= 8994 148
imp 8995 89
all 8996
imp 8997 89
imp 108 8998
imp 8787 8999
all 9000
all 9001
spec 157 17 2540
spec 9002 17 9003
spec 8992 1 9004
spec 8985 5 9005
spec 92 17 2540
mp 8979 9006 9007
mp 204 9008 2540
mp 8946 8975 9009
imp 1163 89
all 9011
imp 9012 89
imp 417 9013
imp 9014 89
imp 2584 9015
imp 9016 89
all 1161
imp 9018 89
imp 9017 9019
all 2557
imp 9021 89
imp 2566 9022
all 9023
spec 1283 112 2540
spec 9024 17 9025
spec 9020 5 9026
mp 926 9027 2540
mp 8942 9010 9028
intro 9029
mp 2375 2540 9030
= 619 127
imp 9032 89
all 9033
imp 9034 89
spec 181 112 2540
= 619 148
imp 9037 89
all 9038
imp 9039 89
= 1611 146
imp 9041 89
all 9042
imp 9043 89
imp 8958 5565
imp 9044 9045
spec 5578 70 5579
spec 9046 112 9047
* 112 168
+ 9049 1
= 9050 148
imp 9051 89
all 9052
imp 9053 89
= 619 9049
imp 9055 89
all 9056
imp 9057 89
* 127 356
= 1611 9059
imp 9060 89
all 9061
imp 9062 89
+ 9059 1
= 9064 5
imp 9065 89
all 9066
imp 9067 89
imp 9068 5565
imp 9063 9069
spec 5578 996 5579
spec 9070 70 9071
* 127 6
= 1611 9073
imp 9074 89
all 9075
imp 9076 89
imp 9017 9077
imp 417 9078
= 1499 996
imp 9080 89
all 9081
imp 9082 89
imp 2566 9083
imp 298 9084
all 9085
spec 1004 112 2540
spec 9086 17 9087
spec 9079 5 9088
mp 550 9089 2540
mp 926 9090 2540
mp 9058 9072 9091
= 9064 1158
imp 9093 89
all 9094
imp 9095 89
imp 5351 9096
imp 5684 9097
spec 8992 6 9004
spec 9098 1 9099
mp 8979 9100 9007
imp 204 89
spec 616 1 2540
spec 615 5 9103
mp 9102 9104 2540
mp 186 9101 9105
mp 9054 9092 9106
mp 9040 9048 9107
mp 2374 9108 2540
mp 9035 9036 9109
intro 9110
dne 9111
intro 9112
mp 2376 9031 9113
intro 9114
intro 9115
intro 9116
gen 9117
gen 9118
gen 9119
gen 9120
mp 2385 8940 9121
intro 9122
imp 421 89
spec 615 112 9103
= 722 112
imp 9126 89
all 9127
imp 9128 89
spec 181 17 2540
imp 121 2347
imp 983 9131
= 1611 17
imp 9133 89
all 9134
imp 9135 89
imp 108 5565
imp 9136 9137
all 9138
spec 125 168 2540
spec 9139 5 9140
spec 9132 17 9141
mp 2343 9142 2540
imp 2318 8250
imp 8264 9144
imp 8246 9145
imp 8190 9146
imp 7436 8333
imp 8347 9148
imp 8329 9149
imp 8273 9150
all 9151
imp 7464 432
imp 8428 9153
imp 8414 9154
imp 8357 9155
all 9156
all 9157
imp 8509 2358
imp 8495 9159
imp 8439 9160
all 9161
all 9162
all 9163
spec 2365 127 2540
spec 9164 112 9165
spec 9158 17 9166
spec 9152 5 9167
spec 9147 1 9168
mp 2265 9169 2540
mp 2339 9170 2540
mp 1364 9171 2540
mp 421 9172 2540
mp 432 9143 9173
mp 9129 9130 9174
intro 9175
mp 9124 9125 9176
intro 9177
intro 9178
intro 9179
intro 9180
gen 9181
gen 9182
gen 9183
gen 9184
gen 9185
mp 2372 9123 9186
intro 9187
imp 2343 89
imp 2347 89
imp 9190 421
spec 2021 17 2540
spec 9191 5 9192
spec 5578 1 5579
spec 9138 112 9194
imp 8264 5565
imp 983 9196
imp 8246 9197
imp 2252 9198
imp 8190 9199
imp 8347 5575
imp 9136 9201
imp 8329 9202
imp 1473 9203
imp 8273 9204
all 9205
imp 8428 2951
imp 2343 9207
imp 8414 9208
imp 2756 9209
imp 8357 9210
all 9211
all 9212
imp 8509 2347
imp 2343 9214
imp 8495 9215
imp 417 9216
imp 8439 9217
all 9218
all 9219
all 9220
spec 2356 127 2540
spec 9221 112 9222
spec 9213 17 9223
spec 9206 5 9224
spec 9200 1 9225
mp 2265 9226 2540
spec 8876 1 8877
spec 8875 112 9228
imp 8264 302
imp 8347 302
all 9231
spec 1142 127 2540
spec 8873 127 8878
mp 1717 9234 8880
mp 2265 9235 2540
mp 2252 9233 9236
spec 9232 5 9237
spec 9230 1 9238
mp 1364 9239 2540
mp 302 9229 9240
mp 421 9241 2540
mp 417 9227 9242
mp 2339 9243 2540
mp 2343 9244 2540
mp 1364 9245 2540
mp 2347 9195 9246
mp 421 9247 2540
mp 9035 9036 9248
intro 9249
mp 9189 9193 9250
intro 9251
intro 9252
intro 9253
intro 9254
gen 9255
gen 9256
gen 9257
gen 9258
gen 9259
mp 2366 9188 9260
intro 9261
+ 1006 1
= 9263 17
imp 9264 89
all 9265
imp 9266 89
* 17 576
= 1499 9268
imp 9269 89
all 9270
imp 9271 89
+ 9268 1
= 9273 5
imp 9274 89
all 9275
imp 9276 89
imp 9277 5575
imp 9272 9278
* 1 252
spec 7599 9280 7601
spec 9279 5 9281
mp 2322 9282 2540
imp 7676 2287
all 9284
all 9285
* 112 747
s 9287
+ 9288 1
= 9289 7684
imp 9290 89
all 9291
imp 9292 89
+ 7689 9287
= 17 9294
imp 9295 89
all 9296
imp 9297 89
imp 9298 89
imp 9293 9299
imp 9300 89
imp 9301 89
imp 9286 9302
imp 9303 89
imp 9304 89
imp 232 9305
imp 9306 89
imp 9307 89
all 9308
imp 9309 89
imp 9310 89
all 9311
imp 9312 89
imp 7759 8211
all 9314
all 9315
* 127 780
s 9317
+ 9318 1
= 9319 7765
imp 9320 89
all 9321
imp 9322 89
+ 7770 9317
= 17 9324
imp 9325 89
all 9326
imp 9327 89
imp 9328 89
imp 9323 9329
imp 9330 89
imp 9331 89
imp 9316 9332
imp 9333 89
imp 9334 89
imp 232 9335
imp 9336 89
imp 9337 89
all 9338
imp 9339 89
imp 9340 89
all 9341
imp 9342 89
imp 8732 2303
imp 9344 89
imp 9345 89
imp 232 9346
imp 9347 89
imp 9348 89
all 9349
imp 9350 89
imp 9351 89
all 9352
imp 9353 89
imp 9354 9277
imp 9343 9355
imp 2575 9356
imp 2756 9357
= 169 1439
imp 9359 89
all 9360
imp 9361 89
imp 9362 8294
all 9363
all 9364
s 1436
* 9366 5
s 9367
= 619 9368
imp 9369 89
all 9370
imp 9371 89
* 1 9368
+ 9373 127
= 17 9374
imp 9375 89
all 9376
imp 9377 89
imp 9378 89
imp 9372 9379
imp 9380 89
imp 9381 89
imp 9365 9382
imp 9383 89
imp 9384 89
imp 232 9385
imp 9386 89
imp 9387 89
all 9388
imp 9389 89
imp 9390 89
all 9391
imp 9392 89
imp 8754 6630
imp 9394 89
imp 9395 89
imp 232 9396
imp 9397 89
imp 9398 89
all 9399
imp 9400 89
imp 9401 89
all 9402
imp 9403 89
imp 9404 108
imp 9393 9405
imp 2583 9406
imp 2777 9407
all 9408
= 2615 112
imp 9410 89
all 9411
imp 9412 89
= 169 2716
imp 9414 89
all 9415
imp 9416 89
imp 9417 8379
all 9418
all 9419
s 1500
* 9421 5
s 9422
= 619 9423
imp 9424 89
all 9425
imp 9426 89
* 1 9423
+ 9428 127
= 17 9429
imp 9430 89
all 9431
imp 9432 89
imp 9433 89
imp 9427 9434
imp 9435 89
imp 9436 89
imp 9420 9437
imp 9438 89
imp 9439 89
imp 232 9440
imp 9441 89
imp 9442 89
all 9443
imp 9444 89
imp 9445 89
all 9446
imp 9447 89
imp 9448 8829
imp 9413 9449
imp 3120 9450
all 9451
all 9452
spec 8866 356 8867
spec 9453 17 9454
spec 9409 9280 9455
spec 9358 5 9456
mp 1473 9457 8882
mp 983 9458 2540
* 112 780
s 9460
+ 9461 1
= 9462 7765
imp 9463 89
all 9464
imp 9465 89
+ 7770 9460
= 17 9467
imp 9468 89
all 9469
imp 9470 89
imp 9471 89
imp 9466 9472
imp 9473 89
imp 9474 89
imp 9316 9475
imp 9476 89
imp 9477 89
imp 232 9478
imp 9479 89
imp 9480 89
all 9481
imp 9482 89
imp 9483 89
all 9484
imp 9485 89
imp 8225 9486
imp 850 8294
all 9488
all 9489
* 112 1438
s 9491
+ 9492 1
= 9493 859
imp 9494 89
all 9495
imp 9496 89
+ 864 9491
= 17 9498
imp 9499 89
all 9500
imp 9501 89
imp 9502 89
imp 9497 9503
imp 9504 89
imp 9505 89
imp 9490 9506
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
imp 8428 9517
all 9518
spec 887 252 2540
spec 9519 112 9520
spec 9487 1 9521
mp 2314 9522 2540
mp 9313 9459 9523
mp 8725 9524 2540
mp 9267 9283 9525
intro 9526
mp 2322 9527 8895
intro 9528
mp 2318 9529 8903
intro 9530
mp 2325 9531 8911
intro 9532
mp 2314 9533 8919
intro 9534
mp 2328 9535 2540
mp 9136 2540 9536
intro 9537
gen 9538
mp 2330 8704 9539
intro 9540
dne 9541
intro 9542
intro 9543
intro 9544
intro 9545
intro 9546
gen 9547
gen 9548
gen 9549
gen 9550
gen 9551
mp 2357 9262 9552
intro 9553
= 311 5
imp 9555 89
all 9556
imp 9557 89
imp 192 121
imp 9558 9559
spec 2212 5 2540
spec 9560 1 9561
= 2266 127
imp 9563 89
all 9564
imp 9565 89
imp 6611 2287
all 9567
all 9568
= 1611 6616
imp 9570 89
all 9571
imp 9572 89
+ 6621 252
= 17 9574
imp 9575 89
all 9576
imp 9577 89
imp 9578 89
imp 9573 9579
imp 9580 89
imp 9581 89
imp 9569 9582
imp 9583 89
imp 9584 89
imp 232 9585
imp 9586 89
imp 9587 89
all 9588
imp 9589 89
imp 9590 89
all 9591
imp 9592 89
imp 2314 9558
imp 9593 9594
imp 9566 9595
= 8096 252
imp 9597 89
all 9598
imp 9599 89
imp 7380 8211
all 9601
all 9602
imp 9603 8803
imp 9604 89
imp 9605 89
imp 232 9606
imp 9607 89
imp 9608 89
all 9609
imp 9610 89
imp 9611 89
all 9612
imp 9613 89
imp 8225 2209
imp 9614 9615
imp 9600 9616
all 9617
= 2938 112
imp 9619 89
all 9620
imp 9621 89
imp 1495 8294
all 9623
all 9624
= 619 1502
imp 9626 89
all 9627
imp 9628 89
+ 1507 127
= 17 9630
imp 9631 89
all 9632
imp 9633 89
imp 9634 89
imp 9629 9635
imp 9636 89
imp 9637 89
imp 9625 9638
imp 9639 89
imp 9640 89
imp 232 9641
imp 9642 89
imp 9643 89
all 9644
imp 9645 89
imp 9646 89
all 9647
imp 9648 89
imp 1080 8294
all 9650
all 9651
imp 9652 1115
imp 9653 89
imp 9654 89
imp 232 9655
imp 9656 89
imp 9657 89
all 9658
imp 9659 89
imp 9660 89
all 9661
imp 9662 89
imp 9663 2209
imp 9649 9664
imp 9622 9665
all 9666
all 9667
imp 8382 2229
imp 9669 89
imp 9670 89
imp 232 9671
imp 9672 89
imp 9673 89
all 9674
imp 9675 89
imp 9676 89
all 9677
imp 9678 89
imp 8828 2209
imp 9679 9680
imp 132 9681
all 9682
all 9683
all 9684
spec 2247 127 2540
spec 9685 112 9686
spec 9668 17 9687
spec 9618 5 9688
spec 9596 1 9689
mp 132 9690 2540
mp 2240 9691 2540
mp 2045 9692 2540
mp 2209 9562 9693
spec 7323 1 7324
imp 2314 302
mp 2252 9233 2540
spec 9232 17 9697
spec 9696 1 9698
mp 2045 9699 2540
mp 302 9695 9700
subst 1770 1 0 2540 7108
mp 2531 9701 9702
intro 9703
mp 192 9694 9704
intro 9705
intro 9706
intro 9707
intro 9708
gen 9709
gen 9710
gen 9711
gen 9712
gen 9713
mp 2261 9554 9714
intro 9715
imp 8347 89
all 9717
imp 8428 89
all 9719
imp 9720 89
spec 892 252 2540
spec 9721 1 9722
= 7265 112
imp 9724 89
all 9725
imp 9726 89
* 252 1
= 9728 5
imp 9729 89
all 9730
imp 9731 89
imp 8214 9582
imp 9733 89
imp 9734 89
imp 232 9735
imp 9736 89
imp 9737 89
all 9738
imp 9739 89
imp 9740 89
all 9741
imp 9742 89
s 2930
+ 9744 1
= 9745 6616
imp 9746 89
all 9747
imp 9748 89
+ 6621 2930
= 17 9750
imp 9751 89
all 9752
imp 9753 89
imp 9754 89
imp 9749 9755
imp 9756 89
imp 9757 89
imp 8214 9758
imp 9759 89
imp 9760 89
imp 232 9761
imp 9762 89
imp 9763 89
all 9764
imp 9765 89
imp 9766 89
all 9767
imp 9768 89
s 2895
+ 9770 1
= 9771 7385
imp 9772 89
all 9773
imp 9774 89
+ 7390 2895
= 17 9776
imp 9777 89
all 9778
imp 9779 89
imp 9780 89
imp 9775 9781
imp 9782 89
imp 9783 89
imp 8297 9784
imp 9785 89
imp 9786 89
imp 232 9787
imp 9788 89
imp 9789 89
all 9790
imp 9791 89
imp 9792 89
all 9793
imp 9794 89
= 1158 1
imp 8308 9796
imp 9795 9797
imp 1495 8379
all 9799
all 9800
imp 9801 9638
imp 9802 89
imp 9803 89
imp 232 9804
imp 9805 89
imp 9806 89
all 9807
imp 9808 89
imp 9809 89
all 9810
imp 9811 89
imp 9801 7808
imp 9813 89
imp 9814 89
imp 232 9815
imp 9816 89
imp 9817 89
all 9818
imp 9819 89
imp 9820 89
all 9821
imp 9822 89
imp 9823 104
imp 9812 9824
all 9825
imp 8848 1317
imp 9827 89
imp 9828 89
imp 232 9829
imp 9830 89
imp 9831 89
all 9832
imp 9833 89
imp 9834 89
all 9835
imp 9836 89
imp 8859 104
imp 9837 9838
all 9839
all 9840
spec 1333 569 2540
spec 9841 127 9842
spec 9826 311 9843
spec 9798 17 9844
imp 568 8294
all 9846
all 9847
= 9771 8570
imp 9849 89
all 9850
imp 9851 89
+ 8575 2895
= 17 9853
imp 9854 89
all 9855
imp 9856 89
imp 9857 89
imp 9852 9858
imp 9859 89
imp 9860 89
imp 9848 9861
imp 9862 89
imp 9863 89
imp 232 9864
imp 9865 89
imp 9866 89
all 9867
imp 9868 89
imp 9869 89
all 9870
imp 9871 89
+ 1491 576
= 169 9873
imp 9874 89
all 9875
imp 9876 89
imp 9877 8294
all 9878
all 9879
* 576 112
s 9881
+ 9882 1
+ 780 252
s 9884
* 9885 5
s 9886
= 9883 9887
imp 9888 89
all 9889
imp 9890 89
* 1 9887
+ 9892 9881
= 17 9893
imp 9894 89
all 9895
imp 9896 89
imp 9897 89
imp 9891 9898
imp 9899 89
imp 9900 89
imp 9880 9901
imp 9902 89
imp 9903 89
imp 232 9904
imp 9905 89
imp 9906 89
all 9907
imp 9908 89
imp 9909 89
all 9910
imp 9911 89
imp 9663 9912
+ 1412 569
= 169 9914
imp 9915 89
all 9916
imp 9917 89
imp 9918 8379
all 9919
all 9920
* 747 112
s 9922
+ 9923 1
+ 1438 127
s 9925
* 9926 5
s 9927
= 9924 9928
imp 9929 89
all 9930
imp 9931 89
* 1 9928
+ 9933 9922
= 17 9934
imp 9935 89
all 9936
imp 9937 89
imp 9938 89
imp 9932 9939
imp 9940 89
imp 9941 89
imp 9921 9942
imp 9943 89
imp 9944 89
imp 232 9945
imp 9946 89
imp 9947 89
all 9948
imp 9949 89
imp 9950 89
all 9951
imp 9952 89
imp 8509 9953
all 9954
= 1499 7385
imp 9956 89
all 9957
imp 9958 89
+ 7390 569
= 17 9960
imp 9961 89
all 9962
imp 9963 89
imp 9964 89
imp 9959 9965
imp 9966 89
imp 9967 89
imp 9603 9968
imp 9969 89
imp 9970 89
imp 232 9971
imp 9972 89
imp 9973 89
all 9974
imp 9975 89
imp 9976 89
all 9977
imp 9978 89
imp 9625 7808
imp 9980 89
imp 9981 89
imp 232 9982
imp 9983 89
imp 9984 89
all 9985
imp 9986 89
imp 9987 89
all 9988
imp 9989 89
imp 740 8460
all 9991
all 9992
imp 9993 834
imp 9994 89
imp 9995 89
imp 232 9996
imp 9997 89
imp 9998 89
all 9999
imp 10000 89
imp 10001 89
all 10002
imp 10003 89
+ 1670 569
= 169 10005
imp 10006 89
all 10007
imp 10008 89
imp 10009 8460
all 10010
all 10011
+ 1491 127
s 10013
* 10014 5
s 10015
= 1375 10016
imp 10017 89
all 10018
imp 10019 89
* 1 10016
+ 10021 1373
= 17 10022
imp 10023 89
all 10024
imp 10025 89
imp 10026 89
imp 10020 10027
imp 10028 89
imp 10029 89
imp 10012 10030
imp 10031 89
imp 10032 89
imp 232 10033
imp 10034 89
imp 10035 89
all 10036
imp 10037 89
imp 10038 89
all 10039
imp 10040 89
imp 10004 10041
all 10042
all 10043
imp 9990 10044
* 5 1661
s 10046
+ 10047 1
= 10048 258
imp 10049 89
all 10050
imp 10051 89
+ 263 10046
= 127 10053
imp 10054 89
all 10055
imp 10056 89
imp 10057 89
imp 10052 10058
imp 10059 89
imp 251 10060
imp 740 10061
all 10062
all 10063
imp 10064 834
imp 10065 89
imp 10066 89
imp 232 10067
imp 10068 89
imp 10069 89
all 10070
imp 10071 89
imp 10072 89
all 10073
imp 10074 89
imp 1369 10061
all 10076
all 10077
imp 10078 1393
imp 10079 89
imp 10080 89
imp 232 10081
imp 10082 89
imp 10083 89
all 10084
imp 10085 89
imp 10086 89
all 10087
imp 10088 89
imp 10075 10089
all 10090
all 10091
imp 8509 10092
all 10093
spec 1410 569 2540
spec 10094 252 10095
spec 10045 112 10096
mp 9979 10097 2540
spec 9955 5 10098
spec 9913 1 10099
mp 8347 10100 2540
subst 9872 532 127 2540 10101
mp 9769 9845 10102
mp 9743 10103 2540
= 311 311
= 7265 1158
imp 10106 89
spec 10107 1 2540
refl 311
law 10109
mp 10105 10108 10110
intro 10111
subst 9732 311 17 10104 10112
mp 9727 2540 10113
intro 10114
gen 10115
mp 9718 9723 10116
intro 10117
dne 10118
mp 315 2540 10119
intro 10120
gen 10121
mp 131 2540 10122
intro 10123
dne 10124
intro 10125
intro 10126
intro 10127
gen 10128
gen 10129
gen 10130
gen 10131
gen 10132
mp 2248 9716 10133
intro 10134
all 1223
imp 10136 89
= 113 148
imp 10138 89
all 10139
imp 10140 89
= 128 146
imp 10142 89
all 10143
imp 10144 89
imp 8958 692
imp 10145 10146
spec 8109 70 8110
spec 10147 5 10148
= 128 1158
imp 10150 89
all 10151
imp 10152 89
imp 302 10153
spec 332 17 2540
spec 10154 1 10155
spec 5729 1 5730
mp 97 10157 4625
subst 191 0 1 2540 5735
mp 191 2540 10159
intro 10160
mp 5727 10158 10161
mp 302 10156 10162
mp 10141 10149 10163
= 148 1
imp 10165 8958
spec 110 70 2540
spec 10166 5 10167
mp 2206 10168 2540
mp 10137 10164 10169
intro 10170
mul0 17
law 10172
= 148 311
refl 70
law 10175
subst 10174 1 0 2540 10176
subst 10165 7143 0 10173 10177
= 1 148
subst 10179 70 5 2540 10176
subst 1165 70 0 10178 10180
mp 909 2540 10181
intro 10182
mp 192 10171 10183
mp 117 2540 10184
intro 10185
gen 10186
mp 2208 2540 10187
intro 10188
dne 10189
intro 10190
intro 10191
gen 10192
gen 10193
mp 2213 10135 10194
intro 10195
= 51 51
imp 1711 10197
= 2994 51
imp 10199 89
all 10200
imp 10201 89
imp 10202 89
imp 2417 10203
imp 10204 89
imp 1717 10205
imp 10206 89
imp 10198 10207
imp 10208 89
= 5 51
imp 1711 10210
= 2997 51
imp 10212 89
all 10213
imp 10214 89
imp 10215 89
imp 6147 10216
imp 10217 89
imp 1717 10218
imp 10219 89
imp 10211 10220
imp 10221 89
imp 2203 104
imp 10222 10223
all 10224
imp 908 10210
= 1287 51
imp 10227 89
all 10228
imp 10229 89
imp 10230 89
imp 797 10231
imp 10232 89
imp 550 10233
imp 10234 89
imp 10226 10235
imp 10236 89
imp 908 1049
= 944 51
imp 10239 89
all 10240
imp 10241 89
imp 10242 89
imp 480 10243
imp 10244 89
imp 550 10245
imp 10246 89
imp 10238 10247
imp 10248 89
imp 10249 104
imp 10237 10250
all 10251
all 10252
spec 1303 51 2540
spec 10253 216 10254
spec 10225 1 10255
spec 10224 51 10256
mp 2203 10257 2540
* 216 0
+ 10259 51
= 10260 51
imp 10261 89
imp 2417 10262
imp 10263 89
+ 10259 1
= 10265 51
imp 10266 89
imp 1775 10267
imp 10268 89
imp 10269 2203
= 2998 51
imp 10271 89
imp 1775 10272
imp 10273 89
imp 10274 2203
all 10275
= 894 51
imp 10277 89
imp 480 10278
imp 10279 89
imp 10280 10249
all 10281
all 10282
spec 959 51 2540
spec 10283 216 10284
spec 10276 0 10285
spec 10270 51 10286
= 217 6
imp 10288 89
all 10289
imp 10290 89
imp 302 10291
spec 175 51 2540
spec 10292 51 10293
spec 92 51 2540
mp 6111 10294 10295
mp 2417 2540 10296
= 10260 1
+ 0 51
spec 3 51 2540
= 10260 5160
= 10259 1
* 4726 0
mul0 4726
law 10304
* 1 0
= 10259 10306
refl 10259
law 10308
subst 10307 216 4726 4776 10309
subst 10302 10303 0 10305 10310
refl 10260
law 10312
subst 10301 10259 0 10311 10313
subst 10298 10299 51 10300 10314
mp 10261 10297 10315
intro 10316
mp 10264 10287 10317
mp 10209 10258 10318
intro 10319
gen 10320
mp 2205 10196 10321
intro 10322
imp 1921 89
spec 198 1 2540
mp 192 10325 2540
imp 2030 191
imp 1364 2053
imp 10328 89
imp 10329 89
all 10330
imp 10331 89
imp 550 10332
imp 2026 10333
imp 10334 89
imp 1190 10335
imp 10336 89
imp 10337 89
imp 10327 10338
imp 10339 89
imp 10340 89
all 10341
imp 10342 89
imp 2270 191
imp 740 2287
all 10345
all 10346
imp 10347 834
imp 10348 89
imp 10349 89
imp 232 10350
imp 10351 89
imp 10352 89
all 10353
imp 10354 89
imp 10355 89
all 10356
imp 10357 89
= 722 1006
imp 10359 89
all 10360
imp 10361 89
imp 10362 89
imp 337 10363
imp 10364 89
imp 10365 89
imp 10358 10366
imp 10367 89
imp 10368 89
all 10369
imp 10370 89
imp 298 10371
imp 2265 10372
imp 10373 89
imp 932 10374
imp 10375 89
imp 10376 89
imp 10344 10377
imp 10378 89
imp 10379 89
all 10380
imp 10381 89
subst 961 5 193 2540 6501
= 2119 1006
imp 10384 89
all 10385
imp 10386 89
imp 10387 89
imp 2117 10388
imp 10389 89
imp 10390 89
imp 10358 10391
imp 10392 89
imp 10393 89
all 10394
imp 10395 89
imp 2113 10396
imp 2265 10397
imp 10398 89
imp 2109 10399
imp 10400 89
imp 10401 89
imp 10344 10402
imp 10403 89
imp 10404 89
all 10405
imp 10406 89
spec 2145 17 2540
imp 1975 89
imp 692 89
imp 10410 914
spec 616 17 2540
spec 10411 51 10412
mp 10409 10413 2540
mp 1971 10408 10414
spec 10407 1 10415
subst 10382 193 5 10383 10416
mp 10343 2540 10417
intro 10418
gen 10419
mp 196 10326 10420
intro 10421
dne 10422
mp 2189 2540 10423
intro 10424
spec 2187 0 2540
imp 1975 1922
imp 236 1096
all 10428
all 10429
imp 10430 1037
imp 10431 89
imp 10432 89
imp 232 10433
imp 10434 89
imp 10435 89
all 10436
imp 10437 89
imp 10438 89
all 10439
imp 10440 89
imp 10441 2085
imp 10442 89
imp 10443 89
all 10444
imp 10445 89
imp 302 10446
imp 1971 10447
imp 10448 89
imp 1924 10449
imp 10450 89
imp 10451 89
imp 10427 10452
imp 10453 89
spec 2182 5 2540
subst 10454 0 1 9702 10455
mp 1964 10426 10456
intro 10457
mp 2189 2540 10458
intro 10459
mp 192 10425 10460
intro 10461
dne 10462
mp 2189 2540 10463
intro 10464
imp 1975 10454
spec 2185 5 2540
spec 10466 1 10467
mp 1921 10468 2540
mp 1964 10426 10469
intro 10470
mp 2189 2540 10471
intro 10472
mp 10324 10465 10473
intro 10474
dne 10475
gen 10476
gen 10477
mp 2191 10323 10478
intro 10479
mp 1923 2540 7190
mp 1924 2540 7190
spec 181 51 2540
imp 121 2107
imp 1971 10484
imp 108 2107
imp 1928 10486
all 10487
spec 125 216 2540
spec 10488 5 10489
spec 10485 51 10490
mp 1928 10491 2540
mp 1921 10492 2540
mp 2412 10483 10493
intro 10494
dne 10495
intro 10496
intro 10497
mp 1958 10482 10498
intro 10499
mp 1961 10481 10500
intro 10501
intro 10502
gen 10503
gen 10504
mp 2186 10480 10505
intro 10506
mp 2151 2540 7190
mp 2152 2540 7190
spec 181 0 2540
= 2 0
imp 10511 89
all 10512
imp 10513 89
imp 97 302
imp 2156 10515
spec 8876 0 8877
spec 10516 0 10517
mp 2156 10518 2540
spec 92 0 2540
mp 10514 10519 10520
mp 2156 10510 10521
intro 10522
dne 10523
intro 10524
intro 10525
mp 2176 10509 10526
intro 10527
mp 2179 10508 10528
intro 10529
gen 10530
mp 2183 10507 10531
intro 10532
s 6
= 10534 0
imp 10535 191
= 289 256
imp 10537 89
all 10538
imp 10539 89
= 8 2118
imp 10541 89
all 10542
imp 10543 89
s 2118
+ 10545 1
= 10546 1991
imp 10547 89
all 10548
imp 10549 89
imp 10550 89
imp 10544 10551
imp 10552 89
imp 10553 89
imp 1990 10554
imp 10555 89
imp 10556 89
all 10557
imp 10558 89
imp 10540 10559
imp 1971 10560
imp 10561 89
imp 10536 10562
imp 10563 89
imp 10564 89
imp 1976 10565
imp 10566 89
imp 10567 89
all 10568
imp 10569 89
imp 2143 10570
all 10571
imp 1921 191
imp 6106 191
= 217 1943
imp 10575 89
all 10576
imp 10577 89
imp 10578 89
imp 2150 10579
imp 10580 89
imp 10581 89
imp 845 10582
imp 10583 89
imp 10584 89
all 10585
imp 10586 89
imp 6111 10587
imp 1928 10588
imp 10589 89
imp 10574 10590
imp 10591 89
imp 10592 89
imp 10573 10593
imp 10594 89
imp 10595 89
all 10596
imp 10597 89
ind 2143
imp 6106 1922
= 217 2161
imp 10601 89
all 10602
imp 10603 89
imp 10604 89
imp 2150 10605
imp 10606 89
imp 10607 89
imp 1048 10608
imp 10609 89
imp 10610 89
all 10611
imp 10612 89
imp 6111 10613
imp 2107 10614
imp 10615 89
imp 10600 10616
imp 10617 89
imp 10618 89
imp 2151 10619
imp 10620 89
spec 10596 0 2540
spec 1966 1 2540
spec 1965 51 10623
mp 2107 10624 2540
mp 10621 10622 10625
intro 10626
mp 10598 10599 10627
= 256 0
imp 10629 191
= 289 2118
imp 10631 89
all 10632
imp 10633 89
= 8 857
imp 10635 89
all 10636
imp 10637 89
s 857
+ 10639 1
= 10640 253
imp 10641 89
all 10642
imp 10643 89
imp 10644 89
imp 10638 10645
imp 10646 89
imp 10647 89
imp 1364 10648
imp 10649 89
imp 10650 89
all 10651
imp 10652 89
imp 10634 10653
imp 2026 10654
imp 10655 89
imp 10630 10656
imp 10657 89
imp 10658 89
imp 10327 10659
imp 10660 89
imp 10661 89
all 10662
imp 10663 89
= 289 356
imp 10665 89
all 10666
imp 10667 89
= 168 0
imp 10669 191
= 8 618
imp 10671 89
all 10672
imp 10673 89
+ 857 1
= 10675 253
imp 10676 89
all 10677
imp 10678 89
imp 10679 89
imp 10674 10680
imp 10681 89
imp 10682 89
imp 1364 10683
imp 10684 89
imp 10685 89
all 10686
imp 10687 89
imp 10668 10688
imp 2026 10689
imp 10690 89
imp 10670 10691
imp 10692 89
imp 10693 89
imp 10327 10694
imp 10695 89
imp 10696 10688
imp 10668 10697
imp 2026 10698
imp 10379 10371
imp 298 10700
imp 2265 10701
all 10702
spec 2017 17 2540
spec 10703 6 10704
spec 10699 1 10705
mp 1971 10706 2540
spec 293 5 2540
mp 2113 10707 10708
mp 2140 10709 2540
= 2118 0
imp 10711 191
= 289 857
imp 10713 89
all 10714
imp 10715 89
s 620
= 8 10717
imp 10718 89
all 10719
imp 10720 89
s 10717
+ 10722 1
= 10723 1006
imp 10724 89
all 10725
imp 10726 89
imp 10727 89
imp 10721 10728
imp 10729 89
imp 10730 89
imp 10358 10731
imp 10732 89
imp 10733 89
all 10734
imp 10735 89
imp 10716 10736
imp 2265 10737
imp 10738 89
imp 10712 10739
imp 10740 89
imp 10741 89
imp 10344 10742
imp 10743 89
imp 10744 89
all 10745
imp 10746 89
imp 2030 2108
imp 10629 2108
= 169 2614
imp 10750 89
all 10751
imp 10752 89
imp 10753 1350
all 10754
all 10755
* 10717 5
s 10757
= 722 10758
imp 10759 89
all 10760
imp 10761 89
* 1 10758
+ 10763 112
= 17 10764
imp 10765 89
all 10766
imp 10767 89
imp 10768 89
imp 10762 10769
imp 10770 89
imp 10771 89
imp 10756 10772
imp 10773 89
imp 10774 89
imp 232 10775
imp 10776 89
imp 10777 89
all 10778
imp 10779 89
imp 10780 89
all 10781
imp 10782 89
imp 10783 10648
imp 10784 89
imp 10785 89
all 10786
imp 10787 89
imp 10634 10788
imp 2026 10789
imp 10790 89
imp 10749 10791
imp 10792 89
imp 10793 89
imp 10748 10794
imp 10795 89
spec 10745 6 2540
imp 2270 10669
imp 191 10669
= 722 7684
imp 10800 89
all 10801
imp 10802 89
+ 7689 112
= 17 10804
imp 10805 89
all 10806
imp 10807 89
imp 10808 89
imp 10803 10809
imp 10810 89
imp 10811 89
imp 9286 10812
imp 10813 89
imp 10814 89
imp 232 10815
imp 10816 89
imp 10817 89
all 10818
imp 10819 89
imp 10820 89
all 10821
imp 10822 89
= 169 1006
imp 10824 89
all 10825
imp 10826 89
imp 10827 89
imp 204 10828
imp 10829 89
imp 10830 89
imp 10823 10831
imp 10832 89
imp 10833 89
all 10834
imp 10835 89
imp 302 10836
imp 2265 10837
imp 10838 89
imp 10799 10839
imp 10840 89
imp 10841 89
imp 10798 10842
imp 10843 89
+ 1991 1
= 10845 2118
imp 10846 89
all 10847
imp 10848 89
* 17 252
+ 10850 1
= 10851 5
imp 10852 89
all 10853
imp 10854 89
= 8 10850
imp 10856 89
all 10857
imp 10858 89
= 1991 1
imp 10859 10860
imp 10855 10861
spec 214 1127 2540
spec 10862 256 10863
= 10640 5
imp 10865 89
all 10866
imp 10867 89
imp 10868 89
imp 10869 10638
spec 2021 256 2540
spec 10870 1127 10871
mp 10551 10872 2540
mp 10849 10864 10873
mp 2123 10874 2540
imp 850 1096
all 10876
all 10877
* 112 569
s 10879
+ 10880 1
= 10881 859
imp 10882 89
all 10883
imp 10884 89
+ 864 10879
= 17 10886
imp 10887 89
all 10888
imp 10889 89
imp 10890 89
imp 10885 10891
imp 10892 89
imp 10893 89
imp 10878 10894
imp 10895 89
imp 10896 89
imp 232 10897
imp 10898 89
imp 10899 89
all 10900
imp 10901 89
imp 10902 89
all 10903
imp 10904 89
imp 10783 10844
imp 2265 10906
imp 8194 909
imp 1080 8211
all 10909
all 10910
imp 10911 1115
imp 10912 89
imp 10913 89
imp 232 10914
imp 10915 89
imp 10916 89
all 10917
imp 10918 89
imp 10919 89
all 10920
imp 10921 89
= 169 815
imp 10923 89
all 10924
imp 10925 89
imp 10926 89
imp 204 10927
imp 10928 89
imp 10929 89
imp 10922 10930
imp 10931 89
imp 10932 89
all 10933
imp 10934 89
imp 302 10935
imp 8190 10936
imp 10937 89
imp 2077 10938
imp 10939 89
imp 10940 89
imp 10908 10941
imp 10942 89
imp 10358 10943
imp 8190 10944
all 10945
spec 2102 112 2540
spec 10946 6 10947
spec 10907 1127 10948
mp 2026 10949 2540
* 112 576
s 10951
+ 10952 1
= 10953 10758
imp 10954 89
all 10955
imp 10956 89
+ 10763 10951
= 17 10958
imp 10959 89
all 10960
imp 10961 89
imp 10962 89
imp 10957 10963
imp 10964 89
imp 10965 89
imp 10756 10966
imp 10967 89
imp 10968 89
imp 232 10969
imp 10970 89
imp 10971 89
all 10972
imp 10973 89
imp 10974 89
all 10975
imp 10976 89
imp 2045 10977
imp 850 2287
all 10979
all 10980
= 9289 859
imp 10982 89
all 10983
imp 10984 89
+ 864 9287
= 17 10986
imp 10987 89
all 10988
imp 10989 89
imp 10990 89
imp 10985 10991
imp 10992 89
imp 10993 89
imp 10981 10994
imp 10995 89
imp 10996 89
imp 232 10997
imp 10998 89
imp 10999 89
all 11000
imp 11001 89
imp 11002 89
all 11003
imp 11004 89
imp 10358 11005
all 11006
spec 887 112 2540
spec 11007 5 11008
spec 10978 1 11009
mp 1990 11010 2540
mp 10905 10950 11011
subst 10844 1127 256 10875 11012
mp 10796 10797 11013
intro 11014
mp 10747 2540 11015
intro 11016
imp 10629 909
imp 2045 10648
imp 11019 89
imp 11020 89
all 11021
imp 11022 89
imp 10634 11023
imp 2026 11024
imp 11025 89
imp 11018 11026
imp 11027 89
imp 11028 89
imp 2031 11029
imp 11030 89
spec 10745 5 2540
imp 10711 908
imp 2314 10731
imp 11034 89
imp 11035 89
all 11036
imp 11037 89
imp 10716 11038
imp 2265 11039
imp 11040 89
imp 11033 11041
imp 11042 89
imp 11043 89
imp 2271 11044
imp 11045 89
imp 10644 11046
imp 10638 11047
imp 2045 11048
imp 10716 11049
imp 2265 11050
= 289 10717
imp 11052 89
all 11053
imp 11054 89
= 857 0
imp 11056 909
= 8 7682
imp 11058 89
all 11059
imp 11060 89
s 7682
+ 11062 1
= 11063 815
imp 11064 89
all 11065
imp 11066 89
imp 11067 89
imp 11061 11068
imp 11069 89
imp 11070 89
imp 10922 11071
imp 11072 89
imp 11073 89
all 11074
imp 11075 89
imp 11055 11076
imp 8190 11077
imp 11078 89
imp 11057 11079
imp 11080 89
imp 11081 89
imp 10908 11082
imp 11083 89
imp 10727 11084
imp 10721 11085
imp 10358 11086
imp 11055 11087
imp 8190 11088
all 11089
= 722 815
imp 11091 89
all 11092
imp 11093 89
imp 8277 909
= 619 1081
imp 11096 89
all 11097
imp 11098 89
imp 11099 89
imp 421 11100
imp 11101 89
imp 11102 89
imp 9663 11103
imp 11104 89
imp 11105 89
all 11106
imp 11107 89
imp 550 11108
imp 8273 11109
imp 11110 89
imp 910 11111
imp 11112 89
imp 11113 89
imp 11095 11114
imp 11115 89
imp 11094 11116
imp 337 11117
imp 8347 11118
imp 550 11119
imp 8273 11120
all 11121
all 11122
spec 2074 112 2540
spec 11123 256 11124
spec 11090 5 11125
spec 11051 1 11126
mp 2026 11127 2540
spec 293 168 2540
mp 10634 11128 11129
mp 1990 11130 2540
= 722 2118
imp 11132 89
all 11133
imp 11134 89
= 25 618
imp 11136 89
all 11137
imp 11138 89
imp 2347 108
imp 11139 11140
spec 125 1 2540
spec 124 168 11142
spec 11141 256 11143
mp 2117 11144 2540
spec 102 168 2540
mp 11135 11145 11146
mp 10544 11131 11147
mp 10550 11148 2540
mp 11031 11032 11149
intro 11150
mp 10747 2540 11151
intro 11152
mp 10551 11017 11153
intro 11154
dne 11155
intro 11156
mp 2123 2540 2540
intro 11158
intro 11159
mp 2125 2540 11160
intro 11161
dne 11162
mp 2123 11157 11163
intro 11164
mp 2117 2540 2540
intro 11166
intro 11167
mp 2125 2540 11168
intro 11169
dne 11170
mp 2117 11165 11171
intro 11172
mp 2126 2540 2540
intro 11174
intro 11175
mp 2128 2540 11176
intro 11177
dne 11178
mp 2126 11173 11179
intro 11180
mp 1990 2540 2540
intro 11182
intro 11183
mp 2128 2540 11184
intro 11185
dne 11186
mp 1990 11181 11187
intro 11188
mp 2129 11189 2540
mp 10747 2540 11190
intro 11191
gen 11192
mp 2131 10710 11193
intro 11194
dne 11195
mp 10664 2540 11196
intro 11197
gen 11198
mp 2142 2540 11199
intro 11200
dne 11201
intro 11202
gen 11203
mp 10572 10628 11204
intro 11205
gen 11206
mp 2146 10533 11207
intro 11208
= 7 1943
imp 11210 89
all 11211
imp 11212 89
imp 2030 908
imp 909 908
imp 2216 2303
imp 11216 89
imp 11217 89
imp 232 11218
imp 11219 89
imp 11220 89
all 11221
imp 11222 89
imp 11223 89
all 11224
imp 11225 89
= 722 253
imp 11227 89
all 11228
imp 11229 89
imp 11230 89
imp 337 11231
imp 11232 89
imp 11233 89
imp 11226 11234
imp 11235 89
imp 11236 89
all 11237
imp 11238 89
imp 298 11239
imp 2026 11240
imp 11241 89
imp 11215 11242
imp 11243 89
imp 11244 89
imp 11214 11245
imp 11246 89
imp 2081 11247
imp 204 11248
imp 1126 11249
imp 298 11250
imp 2026 11251
imp 2270 909
= 619 1006
imp 11254 89
all 11255
imp 11256 89
imp 11257 89
imp 421 11258
imp 11259 89
imp 11260 89
imp 8264 11261
imp 11262 89
imp 11263 89
all 11264
imp 11265 89
imp 550 11266
imp 2265 11267
imp 11268 89
imp 910 11269
imp 11270 89
imp 11271 89
imp 11253 11272
imp 11273 89
imp 11230 11274
imp 337 11275
imp 1364 11276
imp 550 11277
imp 2265 11278
all 11279
= 619 815
imp 11281 89
all 11282
imp 11283 89
imp 11284 89
imp 421 11285
imp 11286 89
imp 11287 89
imp 10922 11288
imp 11289 89
imp 11290 89
all 11291
imp 11292 89
imp 550 11293
imp 8190 11294
imp 11295 89
imp 910 11296
imp 11297 89
imp 11298 89
imp 10908 11299
imp 11300 89
imp 10362 11301
imp 337 11302
imp 10358 11303
imp 550 11304
imp 8190 11305
all 11306
all 11307
spec 2074 17 2540
spec 11308 1 11309
spec 11280 5 11310
spec 11252 1 11311
mp 1971 11312 2540
imp 1126 302
imp 1364 302
all 11315
spec 1142 17 2540
spec 8873 17 8878
mp 1717 11318 8880
mp 1971 11319 2540
mp 550 11317 11320
spec 11316 5 11321
spec 11314 1 11322
mp 845 11323 2540
mp 302 11313 11324
mp 845 11325 2540
spec 92 1 2540
mp 92 11326 11327
+ 219 1
= 11329 1943
imp 11330 89
all 11331
imp 11332 89
= 7 219
imp 11334 89
all 11335
imp 11336 89
= 169 5696
imp 11338 89
all 11339
imp 11340 89
= 5697 5
imp 11342 89
all 11343
imp 11344 89
imp 11345 186
imp 11341 11346
s 55
spec 5354 11348 5355
spec 11347 4759 11349
= 193 11348
= 6 1
imp 11352 186
spec 110 193 2540
spec 11353 11348 11354
= 1 219
= 219 1
= 1 5162
= 5162 1
s 4508
+ 5 0
s 11361
= 11362 193
add0 1
law 11364
refl 11360
law 11366
subst 11363 4508 1 11365 11367
addS 1 0
law 11369
subst 11359 11360 193 11368 11370
refl 5160
law 11372
subst 11358 5160 193 11371 11373
= 219 193
refl 11348
law 11376
subst 11375 55 1 5184 11377
subst 11357 193 5160 11374 11378
subst 11357 5160 289 5166 11379
subst 11356 11348 289 11380 11377
subst 11352 5160 289 5166 11374
subst 11352 289 11348 11381 11382
mp 11351 11355 11383
mp 11337 11350 11384
= 1191 1943
imp 11386 89
all 11387
imp 11388 89
= 11329 148
imp 11390 89
all 11391
imp 11392 89
= 5697 146
imp 11394 89
all 11395
imp 11396 89
imp 8958 11345
imp 11397 11398
+ 5607 1
= 11400 17
imp 11401 89
all 11402
imp 11403 89
= 11400 5
imp 11405 89
all 11406
imp 11407 89
imp 108 11408
imp 11404 11409
all 11410
spec 125 11348 2540
spec 11411 70 11412
spec 11399 4759 11413
= 5697 1158
imp 11415 89
all 11416
imp 11417 89
imp 108 11418
imp 298 11419
imp 2026 11420
= 5697 7980
imp 11422 89
all 11423
imp 11424 89
imp 108 11425
imp 298 11426
imp 2265 11427
all 11428
spec 5714 17 5715
spec 11429 1 11430
spec 11421 1 11431
mp 1971 11432 2540
mp 302 11433 11324
mp 92 11434 11327
mp 11393 11414 11435
= 70 4759
spec 10166 4759 10167
= 311 1127
spec 66 17 2540
spec 11439 1 11440
mp 11437 11438 11441
mp 11389 11436 11442
mp 11333 11385 11443
mp 11213 11328 11444
intro 11445
intro 11446
gen 11447
gen 11448
gen 11449
mp 2103 11209 11450
intro 11451
imp 5688 2107
imp 2265 11453
spec 10488 112 10489
spec 11454 51 11455
mp 2026 11456 2540
mp 2030 11457 2540
mp 2412 10483 11458
intro 11459
dne 11460
intro 11461
mp 2031 2540 11462
= 113 0
imp 11464 89
all 11465
imp 11466 89
imp 692 302
imp 417 11468
spec 8876 17 8877
spec 11469 0 11470
mp 550 11471 2540
imp 1788 692
spec 110 17 2540
spec 11473 0 11474
mp 908 11475 2540
mp 11467 11472 11476
mp 2156 10510 11477
intro 11478
dne 11479
intro 11480
mp 910 2540 11481
spec 2056 1 2540
mp 337 2540 2540
mp 1995 11484 2540
intro 11485
mp 1998 11182 11486
intro 11487
mp 2001 11483 11488
intro 11489
intro 11490
intro 11491
mp 2060 11482 11492
intro 11493
mp 2063 11463 11494
intro 11495
intro 11496
intro 11497
intro 11498
intro 11499
intro 11500
gen 11501
gen 11502
gen 11503
gen 11504
mp 2075 11452 11505
intro 11506
mp 186 2540 9105
intro 11508
dne 11509
intro 11510
gen 11511
gen 11512
mp 2022 11507 11513
intro 11514
mp 2009 2540 2540
intro 11516
intro 11517
mp 2011 2540 11518
intro 11519
dne 11520
mp 2006 2540 2540
intro 11522
intro 11523
mp 2008 11521 11524
intro 11525
dne 11526
mp 1971 11527 2540
mp 298 11528 2540
intro 11529
intro 11530
intro 11531
gen 11532
gen 11533
gen 11534
mp 2018 11515 11535
intro 11536
imp 1024 276
imp 11538 89
imp 11539 89
imp 232 11540
imp 11541 89
imp 11542 89
all 11543
imp 11544 89
imp 11545 89
all 11546
imp 11547 89
= 7 4731
imp 11549 89
all 11550
imp 11551 89
imp 11552 89
imp 302 11553
imp 11554 89
imp 11555 89
imp 11548 11556
imp 11557 89
spec 1954 51 2540
spec 287 5 2540
mp 11548 2540 11560
mp 302 2540 2540
= 1 4731
refl 218
law 11564
subst 11563 218 5 4737 11565
subst 186 5 218 11566 2540
mp 11552 11562 11567
intro 11568
mp 11555 11561 11569
intro 11570
mp 11558 11559 11571
intro 11572
intro 11573
intro 11574
mp 1958 10482 11575
intro 11576
mp 1961 10481 11577
intro 11578
intro 11579
gen 11580
gen 11581
mp 1967 11537 11582
intro 11583
imp 1886 1021
all 11585
all 11586
imp 11587 1905
imp 11588 89
imp 11589 89
imp 232 11590
imp 11591 89
imp 11592 89
all 11593
imp 11594 89
imp 11595 89
all 11596
imp 11597 89
* 112 127
s 11599
+ 11600 1
= 11601 1891
imp 11602 89
all 11603
imp 11604 89
+ 1896 11599
= 17 11606
imp 11607 89
all 11608
imp 11609 89
imp 11610 89
imp 11605 11611
imp 11612 89
imp 11613 89
imp 11587 11614
imp 11615 89
imp 11616 89
imp 232 11617
imp 11618 89
imp 11619 89
all 11620
imp 11621 89
imp 11622 89
all 11623
imp 11624 89
imp 1048 11625
spec 887 1 2540
spec 886 0 11627
spec 11626 51 11628
spec 287 1 2540
mp 287 11629 11630
subst 11598 55 1 5184 11631
gen 11632
mp 1917 11584 11633
intro 11634
+ 3752 1412
= 169 11636
imp 11637 89
all 11638
imp 11639 89
imp 11640 1432
all 11641
all 11642
+ 3080 1438
s 11644
* 11645 5
s 11646
= 722 11647
imp 11648 89
all 11649
imp 11650 89
* 1 11647
+ 11652 112
= 17 11653
imp 11654 89
all 11655
imp 11656 89
imp 11657 89
imp 11651 11658
imp 11659 89
imp 11660 89
imp 11643 11661
imp 11662 89
imp 11663 89
imp 232 11664
imp 11665 89
imp 11666 89
all 11667
imp 11668 89
imp 11669 89
all 11670
imp 11671 89
imp 11672 89
all 11673
+ 1438 569
spec 2539 11675 2541
= 127 5
= 894 1661
imp 11678 89
imp 480 11679
imp 11680 89
imp 11681 89
all 11682
imp 11683 89
imp 298 11684
imp 11685 89
imp 932 11686
imp 11687 89
imp 11688 89
all 11689
= 894 3752
imp 11691 89
imp 480 11692
imp 11693 89
imp 11694 89
all 11695
imp 11696 89
imp 298 11697
imp 11698 89
imp 932 11699
imp 11700 89
imp 11701 89
all 11702
imp 11703 89
spec 940 1670 2540
spec 11704 1 11705
= 252 17
= 569 112
+ 3676 1661
= 169 11709
imp 11710 89
all 11711
imp 11712 89
imp 11713 1432
all 11714
all 11715
+ 3686 1670
s 11717
* 11718 5
s 11719
= 722 11720
imp 11721 89
all 11722
imp 11723 89
* 1 11720
+ 11725 112
= 17 11726
imp 11727 89
all 11728
imp 11729 89
imp 11730 89
imp 11724 11731
imp 11732 89
imp 11733 89
imp 11716 11734
imp 11735 89
imp 11736 89
imp 232 11737
imp 11738 89
imp 11739 89
all 11740
imp 11741 89
imp 11742 89
all 11743
imp 11744 89
imp 11745 89
all 11746
spec 2539 1671 2541
= 576 127
= 894 3686
imp 11750 89
imp 480 11751
imp 11752 89
imp 11753 89
all 11754
imp 11755 89
imp 298 11756
imp 11757 89
imp 932 11758
imp 11759 89
imp 11760 89
all 11761
= 894 3888
imp 11763 89
imp 480 11764
imp 11765 89
imp 11766 89
all 11767
imp 11768 89
imp 298 11769
imp 11770 89
imp 932 11771
imp 11772 89
imp 11773 89
all 11774
imp 11775 89
spec 940 1661 2540
spec 11776 1 11777
= 747 252
= 780 569
= 1438 1
= 569 5
imp 1711 11782
= 2615 216
imp 11784 89
all 11785
imp 11786 89
+ 1722 576
= 11788 17
imp 11789 89
all 11790
imp 11791 89
imp 11792 89
imp 11787 11793
imp 11794 89
imp 1717 11795
imp 11796 89
imp 11783 11797
imp 11798 89
= 576 17
imp 1711 11800
= 1437 216
imp 11802 89
all 11803
imp 11804 89
+ 1722 747
= 11806 112
imp 11807 89
all 11808
imp 11809 89
imp 11810 89
imp 11805 11811
imp 11812 89
imp 1717 11813
imp 11814 89
imp 11801 11815
imp 11816 89
= 576 1
imp 7373 11818
imp 11817 11819
imp 1711 1285
= 2997 127
imp 11822 89
all 11823
imp 11824 89
imp 11825 89
imp 6147 11826
imp 11827 89
imp 1717 11828
imp 11829 89
imp 11821 11830
imp 11831 89
imp 1711 942
= 1776 127
imp 11834 89
all 11835
imp 11836 89
imp 11837 89
imp 1775 11838
imp 11839 89
imp 1717 11840
imp 11841 89
imp 11833 11842
imp 11843 89
imp 11844 104
imp 11832 11845
all 11846
= 5 127
imp 908 11848
= 1287 252
imp 11850 89
all 11851
imp 11852 89
imp 11853 89
imp 797 11854
imp 11855 89
imp 550 11856
imp 11857 89
imp 11849 11858
imp 11859 89
imp 908 2995
= 944 252
imp 11862 89
all 11863
imp 11864 89
imp 11865 89
imp 480 11866
imp 11867 89
imp 550 11868
imp 11869 89
imp 11861 11870
imp 11871 89
imp 11872 104
imp 11860 11873
all 11874
all 11875
spec 1303 5 2540
spec 11876 216 11877
spec 11847 569 11878
spec 11820 1 11879
imp 1711 11818
= 11806 5
imp 11882 89
all 11883
imp 11884 89
imp 11885 89
imp 11805 11886
imp 11887 89
imp 1717 11888
imp 11889 89
imp 11881 11890
imp 11891 89
+ 4030 3686
= 169 11893
imp 11894 89
all 11895
imp 11896 89
imp 11897 1432
all 11898
all 11899
s 11709
* 11901 5
s 11902
= 1611 11903
imp 11904 89
all 11905
imp 11906 89
* 1 11903
+ 11908 252
= 17 11909
imp 11910 89
all 11911
imp 11912 89
imp 11913 89
imp 11907 11914
imp 11915 89
imp 11916 89
imp 11900 11917
imp 11918 89
imp 11919 89
imp 232 11920
imp 11921 89
imp 11922 89
all 11923
imp 11924 89
imp 11925 89
all 11926
imp 11927 89
= 4978 3080
imp 11929 89
imp 3124 11930
imp 11931 89
imp 11932 89
all 11933
imp 11934 89
imp 3120 11935
imp 11936 89
imp 4976 11937
imp 11938 89
= 2717 7025
imp 11940 89
all 11941
imp 11942 89
+ 7030 1491
= 17 11944
imp 11945 89
all 11946
imp 11947 89
imp 11948 89
imp 11943 11949
imp 11950 89
imp 11951 89
imp 7023 11952
imp 11953 89
imp 11954 89
imp 232 11955
imp 11956 89
imp 11957 89
all 11958
imp 11959 89
imp 11960 89
all 11961
imp 11962 89
= 1661 0
= 1670 0
imp 11964 11965
= 289 3752
imp 11967 89
all 11968
imp 11969 89
= 7 3686
imp 11971 89
all 11972
imp 11973 89
* 3752 3080
+ 11975 1
= 11976 3888
imp 11977 89
imp 11974 11978
imp 11979 89
imp 11980 89
all 11981
imp 11982 89
imp 11970 11983
imp 11984 89
imp 11966 11985
imp 11986 89
= 169 4030
imp 11988 89
all 11989
imp 11990 89
imp 11991 1432
all 11992
all 11993
+ 3889 1
* 3677 5
s 11996
= 11995 11997
imp 11998 89
all 11999
imp 12000 89
* 1 11997
+ 12002 3888
= 17 12003
imp 12004 89
all 12005
imp 12006 89
imp 12007 89
imp 12001 12008
imp 12009 89
imp 12010 89
imp 11994 12011
imp 12012 89
imp 12013 89
imp 232 12014
imp 12015 89
imp 12016 89
all 12017
imp 12018 89
imp 12019 89
all 12020
imp 12021 89
= 169 4179
imp 12023 89
all 12024
imp 12025 89
imp 12026 1432
all 12027
all 12028
+ 3677 1
* 3879 5
s 12031
= 12030 12032
imp 12033 89
all 12034
imp 12035 89
* 1 12032
+ 12037 3676
= 17 12038
imp 12039 89
all 12040
imp 12041 89
imp 12042 89
imp 12036 12043
imp 12044 89
imp 12045 89
imp 12029 12046
imp 12047 89
imp 12048 89
imp 232 12049
imp 12050 89
imp 12051 89
all 12052
imp 12053 89
imp 12054 89
all 12055
imp 12056 89
= 3752 0
= 3080 0
imp 12058 12059
= 289 3686
imp 12061 89
all 12062
imp 12063 89
= 7 3888
imp 12065 89
all 12066
imp 12067 89
* 3686 1661
+ 12069 1
= 12070 3676
imp 12071 89
imp 12068 12072
imp 12073 89
imp 12074 89
all 12075
imp 12076 89
imp 12064 12077
imp 12078 89
imp 12060 12079
imp 12080 89
= 169 3888
imp 12082 89
all 12083
imp 12084 89
imp 12085 1432
all 12086
all 12087
s 3752
* 12089 5
s 12090
= 2735 12091
imp 12092 89
all 12093
imp 12094 89
* 1 12091
+ 12096 1412
= 17 12097
imp 12098 89
all 12099
imp 12100 89
imp 12101 89
imp 12095 12102
imp 12103 89
imp 12104 89
imp 12088 12105
imp 12106 89
imp 12107 89
imp 232 12108
imp 12109 89
imp 12110 89
all 12111
imp 12112 89
imp 12113 89
all 12114
imp 12115 89
imp 3475 3115
* 1438 780
+ 12118 1
= 12119 1661
imp 12120 89
imp 3480 12121
imp 12122 89
imp 12123 89
all 12124
imp 12125 89
imp 3474 12126
imp 12127 89
imp 12117 12128
imp 12129 89
+ 4179 3888
= 169 12131
imp 12132 89
all 12133
imp 12134 89
imp 12135 1432
all 12136
all 12137
+ 3878 3752
s 12139
* 12140 5
s 12141
= 1499 12142
imp 12143 89
all 12144
imp 12145 89
* 1 12142
+ 12147 569
= 17 12148
imp 12149 89
all 12150
imp 12151 89
imp 12152 89
imp 12146 12153
imp 12154 89
imp 12155 89
imp 12138 12156
imp 12157 89
imp 12158 89
imp 232 12159
imp 12160 89
imp 12161 89
all 12162
imp 12163 89
imp 12164 89
all 12165
imp 12166 89
= 1159 3676
imp 12168 89
imp 1157 12169
imp 12170 89
imp 12171 89
all 12172
imp 12173 89
imp 417 12174
imp 12175 89
imp 2584 12176
imp 12177 89
= 747 1
imp 12178 12179
imp 12167 12180
imp 12130 12181
imp 12116 12182
imp 12081 12183
imp 12057 12184
v n23
= 169 12186
imp 12187 89
all 12188
imp 12189 89
imp 12190 1432
all 12191
all 12192
+ 3879 1
* 4031 5
s 12195
= 12194 12196
imp 12197 89
all 12198
imp 12199 89
* 1 12196
+ 12201 3878
= 17 12202
imp 12203 89
all 12204
imp 12205 89
imp 12206 89
imp 12200 12207
imp 12208 89
imp 12209 89
imp 12193 12210
imp 12211 89
imp 12212 89
imp 232 12213
imp 12214 89
imp 12215 89
all 12216
imp 12217 89
imp 12218 89
all 12219
imp 12220 89
= 3686 0
imp 12222 11964
= 289 3888
imp 12224 89
all 12225
imp 12226 89
= 7 3676
imp 12228 89
all 12229
imp 12230 89
* 3888 3752
+ 12232 1
= 12233 3878
imp 12234 89
imp 12231 12235
imp 12236 89
imp 12237 89
all 12238
imp 12239 89
imp 12227 12240
imp 12241 89
imp 12223 12242
imp 12243 89
= 169 3676
imp 12245 89
all 12246
imp 12247 89
imp 12248 1432
all 12249
all 12250
+ 3146 1
* 3687 5
s 12253
= 12252 12254
imp 12255 89
all 12256
imp 12257 89
* 1 12254
+ 12259 1670
= 17 12260
imp 12261 89
all 12262
imp 12263 89
imp 12264 89
imp 12258 12265
imp 12266 89
imp 12267 89
imp 12251 12268
imp 12269 89
imp 12270 89
imp 232 12271
imp 12272 89
imp 12273 89
all 12274
imp 12275 89
imp 12276 89
all 12277
imp 12278 89
imp 3512 3475
* 1491 1438
+ 12281 1
= 12282 3752
imp 12283 89
imp 3517 12284
imp 12285 89
imp 12286 89
all 12287
imp 12288 89
imp 3511 12289
imp 12290 89
imp 12280 12291
imp 12292 89
+ 12186 3676
= 169 12294
imp 12295 89
all 12296
imp 12297 89
imp 12298 1432
all 12299
all 12300
s 11893
* 12302 5
s 12303
= 619 12304
imp 12305 89
all 12306
imp 12307 89
* 1 12304
+ 12309 127
= 17 12310
imp 12311 89
all 12312
imp 12313 89
imp 12314 89
imp 12308 12315
imp 12316 89
imp 12317 89
imp 12301 12318
imp 12319 89
imp 12320 89
imp 232 12321
imp 12322 89
imp 12323 89
all 12324
imp 12325 89
imp 12326 89
all 12327
imp 12328 89
= 894 3878
imp 12330 89
imp 480 12331
imp 12332 89
imp 12333 89
all 12334
imp 12335 89
imp 298 12336
imp 12337 89
imp 932 12338
imp 12339 89
= 780 1
imp 12340 12341
imp 12329 12342
imp 12293 12343
imp 12279 12344
imp 12244 12345
imp 12221 12346
all 12347
v n24
= 169 12349
imp 12350 89
all 12351
imp 12352 89
imp 12353 1432
all 12354
all 12355
+ 4031 1
* 4180 5
s 12358
= 12357 12359
imp 12360 89
all 12361
imp 12362 89
* 1 12359
+ 12364 4030
= 17 12365
imp 12366 89
all 12367
imp 12368 89
imp 12369 89
imp 12363 12370
imp 12371 89
imp 12372 89
imp 12356 12373
imp 12374 89
imp 12375 89
imp 232 12376
imp 12377 89
imp 12378 89
all 12379
imp 12380 89
imp 12381 89
all 12382
imp 12383 89
= 3888 0
imp 12385 12058
= 289 3676
imp 12387 89
all 12388
imp 12389 89
= 7 3878
imp 12391 89
all 12392
imp 12393 89
* 3676 3686
+ 12395 1
= 12396 4030
imp 12397 89
imp 12394 12398
imp 12399 89
imp 12400 89
all 12401
imp 12402 89
imp 12390 12403
imp 12404 89
imp 12386 12405
imp 12406 89
= 169 3878
imp 12408 89
all 12409
imp 12410 89
imp 12411 1432
all 12412
all 12413
+ 3981 1
* 3889 5
s 12416
= 12415 12417
imp 12418 89
all 12419
imp 12420 89
* 1 12417
+ 12422 3080
= 17 12423
imp 12424 89
all 12425
imp 12426 89
imp 12427 89
imp 12421 12428
imp 12429 89
imp 12430 89
imp 12414 12431
imp 12432 89
imp 12433 89
imp 232 12434
imp 12435 89
imp 12436 89
all 12437
imp 12438 89
imp 12439 89
all 12440
imp 12441 89
= 1491 0
imp 12443 908
= 289 1412
imp 12445 89
all 12446
imp 12447 89
= 7 1670
imp 12449 89
all 12450
imp 12451 89
* 1412 112
+ 12453 1
= 12454 3686
imp 12455 89
imp 12452 12456
imp 12457 89
imp 12458 89
all 12459
imp 12460 89
imp 12448 12461
imp 12462 89
imp 12444 12463
imp 12464 89
+ 12349 3878
= 169 12466
imp 12467 89
all 12468
imp 12469 89
imp 12470 1432
all 12471
all 12472
s 12131
* 12474 5
s 12475
= 619 12476
imp 12477 89
all 12478
imp 12479 89
* 1 12476
+ 12481 127
= 17 12482
imp 12483 89
all 12484
imp 12485 89
imp 12486 89
imp 12480 12487
imp 12488 89
imp 12489 89
imp 12473 12490
imp 12491 89
imp 12492 89
imp 232 12493
imp 12494 89
imp 12495 89
all 12496
imp 12497 89
imp 12498 89
all 12499
imp 12500 89
= 894 4030
imp 12502 89
imp 480 12503
imp 12504 89
imp 12505 89
all 12506
imp 12507 89
imp 298 12508
imp 12509 89
imp 932 12510
imp 12511 89
imp 12512 1165
imp 12501 12513
imp 12465 12514
imp 12442 12515
imp 12407 12516
imp 12384 12517
all 12518
all 12519
v n25
= 169 12521
imp 12522 89
all 12523
imp 12524 89
imp 12525 1432
all 12526
all 12527
+ 4180 1
s 12186
* 12530 5
s 12531
= 12529 12532
imp 12533 89
all 12534
imp 12535 89
* 1 12532
+ 12537 4179
= 17 12538
imp 12539 89
all 12540
imp 12541 89
imp 12542 89
imp 12536 12543
imp 12544 89
imp 12545 89
imp 12528 12546
imp 12547 89
imp 12548 89
imp 232 12549
imp 12550 89
imp 12551 89
all 12552
imp 12553 89
imp 12554 89
all 12555
imp 12556 89
= 3676 0
imp 12558 12222
= 289 3878
imp 12560 89
all 12561
imp 12562 89
= 7 4030
imp 12564 89
all 12565
imp 12566 89
* 3878 3888
+ 12568 1
= 12569 4179
imp 12570 89
imp 12567 12571
imp 12572 89
imp 12573 89
all 12574
imp 12575 89
imp 12563 12576
imp 12577 89
imp 12559 12578
imp 12579 89
= 1499 11997
imp 12581 89
all 12582
imp 12583 89
+ 12002 569
= 17 12585
imp 12586 89
all 12587
imp 12588 89
imp 12589 89
imp 12584 12590
imp 12591 89
imp 12592 89
imp 11994 12593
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
= 1529 3888
imp 12605 89
imp 1157 12606
imp 12607 89
imp 12608 89
all 12609
imp 12610 89
imp 417 12611
imp 12612 89
imp 1528 12613
imp 12614 89
+ 12521 4030
= 169 12616
imp 12617 89
all 12618
imp 12619 89
imp 12620 1432
all 12621
all 12622
s 12294
* 12624 5
s 12625
= 619 12626
imp 12627 89
all 12628
imp 12629 89
* 1 12626
+ 12631 127
= 17 12632
imp 12633 89
all 12634
imp 12635 89
imp 12636 89
imp 12630 12637
imp 12638 89
imp 12639 89
imp 12623 12640
imp 12641 89
imp 12642 89
imp 232 12643
imp 12644 89
imp 12645 89
all 12646
imp 12647 89
imp 12648 89
all 12649
imp 12650 89
= 894 4179
imp 12652 89
imp 480 12653
imp 12654 89
imp 12655 89
all 12656
imp 12657 89
imp 298 12658
imp 12659 89
imp 932 12660
imp 12661 89
imp 12662 1165
imp 12651 12663
imp 12615 12664
imp 12604 12665
imp 12580 12666
imp 12557 12667
all 12668
all 12669
all 12670
v n26
= 169 12672
imp 12673 89
all 12674
imp 12675 89
imp 12676 1432
all 12677
all 12678
+ 12530 1
s 12349
* 12681 5
s 12682
= 12680 12683
imp 12684 89
all 12685
imp 12686 89
* 1 12683
+ 12688 12186
= 17 12689
imp 12690 89
all 12691
imp 12692 89
imp 12693 89
imp 12687 12694
imp 12695 89
imp 12696 89
imp 12679 12697
imp 12698 89
imp 12699 89
imp 232 12700
imp 12701 89
imp 12702 89
all 12703
imp 12704 89
imp 12705 89
all 12706
imp 12707 89
= 3878 0
imp 12709 1468
= 289 4030
imp 12711 89
all 12712
imp 12713 89
= 7 4179
imp 12715 89
all 12716
imp 12717 89
* 4030 252
+ 12719 1
= 12720 12186
imp 12721 89
imp 12718 12722
imp 12723 89
imp 12724 89
all 12725
imp 12726 89
imp 12714 12727
imp 12728 89
imp 12710 12729
imp 12730 89
= 1499 12032
imp 12732 89
all 12733
imp 12734 89
+ 12037 569
= 17 12736
imp 12737 89
all 12738
imp 12739 89
imp 12740 89
imp 12735 12741
imp 12742 89
imp 12743 89
imp 12029 12744
imp 12745 89
imp 12746 89
imp 232 12747
imp 12748 89
imp 12749 89
all 12750
imp 12751 89
imp 12752 89
all 12753
imp 12754 89
+ 12672 4179
= 169 12756
imp 12757 89
all 12758
imp 12759 89
imp 12760 1432
all 12761
all 12762
s 12466
* 12764 5
s 12765
= 619 12766
imp 12767 89
all 12768
imp 12769 89
* 1 12766
+ 12771 127
= 17 12772
imp 12773 89
all 12774
imp 12775 89
imp 12776 89
imp 12770 12777
imp 12778 89
imp 12779 89
imp 12763 12780
imp 12781 89
imp 12782 89
imp 232 12783
imp 12784 89
imp 12785 89
all 12786
imp 12787 89
imp 12788 89
all 12789
imp 12790 89
= 894 12186
imp 12792 89
imp 480 12793
imp 12794 89
imp 12795 89
all 12796
imp 12797 89
imp 298 12798
imp 12799 89
imp 932 12800
imp 12801 89
imp 12802 1165
imp 12791 12803
imp 1540 12804
imp 12755 12805
imp 12731 12806
imp 12708 12807
all 12808
all 12809
all 12810
all 12811
v n27
= 169 12813
imp 12814 89
all 12815
imp 12816 89
imp 12817 1432
all 12818
all 12819
s 12521
* 12821 5
s 12822
= 1437 12823
imp 12824 89
all 12825
imp 12826 89
* 1 12823
+ 12828 747
= 17 12829
imp 12830 89
all 12831
imp 12832 89
imp 12833 89
imp 12827 12834
imp 12835 89
imp 12836 89
imp 12820 12837
imp 12838 89
imp 12839 89
imp 232 12840
imp 12841 89
imp 12842 89
all 12843
imp 12844 89
imp 12845 89
all 12846
imp 12847 89
= 1479 12349
imp 12849 89
imp 1477 12850
imp 12851 89
imp 12852 89
all 12853
imp 12854 89
imp 1473 12855
imp 12856 89
imp 1469 12857
imp 12858 89
= 1499 12196
imp 12860 89
all 12861
imp 12862 89
+ 12201 569
= 17 12864
imp 12865 89
all 12866
imp 12867 89
imp 12868 89
imp 12863 12869
imp 12870 89
imp 12871 89
imp 12193 12872
imp 12873 89
imp 12874 89
imp 232 12875
imp 12876 89
imp 12877 89
all 12878
imp 12879 89
imp 12880 89
all 12881
imp 12882 89
+ 12813 12186
= 169 12884
imp 12885 89
all 12886
imp 12887 89
imp 12888 1432
all 12889
all 12890
s 12616
* 12892 5
s 12893
= 619 12894
imp 12895 89
all 12896
imp 12897 89
* 1 12894
+ 12899 127
= 17 12900
imp 12901 89
all 12902
imp 12903 89
imp 12904 89
imp 12898 12905
imp 12906 89
imp 12907 89
imp 12891 12908
imp 12909 89
imp 12910 89
imp 232 12911
imp 12912 89
imp 12913 89
all 12914
imp 12915 89
imp 12916 89
all 12917
imp 12918 89
= 894 12349
imp 12920 89
imp 480 12921
imp 12922 89
imp 12923 89
all 12924
imp 12925 89
imp 298 12926
imp 12927 89
imp 932 12928
imp 12929 89
imp 12930 1165
imp 12919 12931
imp 1540 12932
imp 12883 12933
imp 12859 12934
imp 12848 12935
all 12936
all 12937
all 12938
all 12939
all 12940
v n28
= 169 12942
imp 12943 89
all 12944
imp 12945 89
imp 12946 1432
all 12947
all 12948
s 12672
* 12950 5
s 12951
= 1437 12952
imp 12953 89
all 12954
imp 12955 89
* 1 12952
+ 12957 747
= 17 12958
imp 12959 89
all 12960
imp 12961 89
imp 12962 89
imp 12956 12963
imp 12964 89
imp 12965 89
imp 12949 12966
imp 12967 89
imp 12968 89
imp 232 12969
imp 12970 89
imp 12971 89
all 12972
imp 12973 89
imp 12974 89
all 12975
imp 12976 89
= 1479 12521
imp 12978 89
imp 1477 12979
imp 12980 89
imp 12981 89
all 12982
imp 12983 89
imp 1473 12984
imp 12985 89
imp 1469 12986
imp 12987 89
+ 12942 1491
= 169 12989
imp 12990 89
all 12991
imp 12992 89
imp 12993 1432
all 12994
all 12995
+ 12672 780
s 12997
* 12998 5
s 12999
= 619 13000
imp 13001 89
all 13002
imp 13003 89
* 1 13000
+ 13005 127
= 17 13006
imp 13007 89
all 13008
imp 13009 89
imp 13010 89
imp 13004 13011
imp 13012 89
imp 13013 89
imp 12996 13014
imp 13015 89
imp 13016 89
imp 232 13017
imp 13018 89
imp 13019 89
all 13020
imp 13021 89
imp 13022 89
all 13023
imp 13024 89
= 894 12521
imp 13026 89
imp 480 13027
imp 13028 89
imp 13029 89
all 13030
imp 13031 89
imp 298 13032
imp 13033 89
imp 932 13034
imp 13035 89
imp 13036 1165
imp 13025 13037
imp 1540 13038
imp 1527 13039
imp 12988 13040
imp 12977 13041
all 13042
all 13043
all 13044
all 13045
all 13046
all 13047
= 1479 12672
imp 13049 89
imp 1477 13050
imp 13051 89
imp 13052 89
all 13053
imp 13054 89
imp 1473 13055
imp 13056 89
imp 1469 13057
imp 13058 89
= 894 12672
imp 13060 89
imp 480 13061
imp 13062 89
imp 13063 89
all 13064
imp 13065 89
imp 298 13066
imp 13067 89
imp 932 13068
imp 13069 89
imp 13070 1165
imp 1577 13071
imp 1540 13072
imp 1527 13073
imp 13059 13074
imp 1466 13075
all 13076
all 13077
all 13078
all 13079
all 13080
all 13081
all 13082
spec 1602 3686 2540
spec 13083 3752 13084
spec 13048 1412 13085
spec 12941 1661 13086
spec 12812 1670 13087
spec 12671 747 13088
spec 12520 576 13089
spec 12348 17 13090
spec 12185 5 13091
mp 12022 13092 2540
mp 11987 13093 2540
mp 11963 13094 2540
mp 11939 13095 2540
mp 11928 13096 2540
mp 4114 13097 2540
subst 11892 576 5 13098 2540
mp 11799 11880 13099
mp 1787 13100 2540
refl 569
law 13102
subst 4820 569 1 13101 13103
= 1437 11903
imp 13105 89
all 13106
imp 13107 89
+ 11908 747
= 17 13109
imp 13110 89
all 13111
imp 13112 89
imp 13113 89
imp 13108 13114
imp 13115 89
imp 13116 89
imp 11900 13117
imp 13118 89
imp 13119 89
imp 232 13120
imp 13121 89
imp 13122 89
all 13123
imp 13124 89
imp 13125 89
all 13126
imp 13127 89
= 2669 12142
imp 13129 89
all 13130
imp 13131 89
+ 12147 780
= 17 13133
imp 13134 89
all 13135
imp 13136 89
imp 13137 89
imp 13132 13138
imp 13139 89
imp 13140 89
imp 12138 13141
imp 13142 89
imp 13143 89
imp 232 13144
imp 13145 89
imp 13146 89
all 13147
imp 13148 89
imp 13149 89
all 13150
imp 13151 89
= 2762 3878
imp 13153 89
imp 2760 13154
imp 13155 89
imp 13156 89
all 13157
imp 13158 89
imp 2756 13159
imp 13160 89
imp 2752 13161
imp 13162 89
= 1529 3676
imp 13164 89
imp 1157 13165
imp 13166 89
imp 13167 89
all 13168
imp 13169 89
imp 417 13170
imp 13171 89
imp 1528 13172
imp 13173 89
imp 7373 2996
imp 13174 13175
imp 12167 13176
imp 4664 13177
imp 13163 13178
imp 13152 13179
= 2701 12304
imp 13181 89
all 13182
imp 13183 89
+ 12309 1438
= 17 13185
imp 13186 89
all 13187
imp 13188 89
imp 13189 89
imp 13184 13190
imp 13191 89
imp 13192 89
imp 12301 13193
imp 13194 89
imp 13195 89
imp 232 13196
imp 13197 89
imp 13198 89
all 13199
imp 13200 89
imp 13201 89
all 13202
imp 13203 89
= 4667 4030
imp 13205 89
imp 2783 13206
imp 13207 89
imp 13208 89
all 13209
imp 13210 89
imp 2777 13211
imp 13212 89
imp 4665 13213
imp 13214 89
= 252 569
imp 1711 13216
= 1499 216
imp 13218 89
all 13219
imp 13220 89
+ 1722 569
= 13222 576
imp 13223 89
all 13224
imp 13225 89
imp 13226 89
imp 13221 13227
imp 13228 89
imp 1717 13229
imp 13230 89
imp 13217 13231
imp 13232 89
= 2615 12304
imp 13234 89
all 13235
imp 13236 89
+ 12309 576
= 17 13238
imp 13239 89
all 13240
imp 13241 89
imp 13242 89
imp 13237 13243
imp 13244 89
imp 13245 89
imp 12301 13246
imp 13247 89
imp 13248 89
imp 232 13249
imp 13250 89
imp 13251 89
all 13252
imp 13253 89
imp 13254 89
all 13255
imp 13256 89
= 7413 3878
imp 13258 89
imp 6797 13259
imp 13260 89
imp 13261 89
all 13262
imp 13263 89
imp 2252 13264
imp 13265 89
imp 7411 13266
imp 13267 89
imp 1787 8163
imp 13268 13269
imp 13257 13270
imp 13233 13271
imp 13215 13272
imp 13204 13273
all 13274
= 2717 12476
imp 13276 89
all 13277
imp 13278 89
+ 12481 1491
= 17 13280
imp 13281 89
all 13282
imp 13283 89
imp 13284 89
imp 13279 13285
imp 13286 89
imp 13287 89
imp 12473 13288
imp 13289 89
imp 13290 89
imp 232 13291
imp 13292 89
imp 13293 89
all 13294
imp 13295 89
imp 13296 89
all 13297
imp 13298 89
= 4978 4179
imp 13300 89
imp 3124 13301
imp 13302 89
imp 13303 89
all 13304
imp 13305 89
imp 3120 13306
imp 13307 89
imp 4976 13308
imp 13309 89
= 569 576
imp 1711 13311
= 11788 747
imp 13313 89
all 13314
imp 13315 89
imp 13316 89
imp 11787 13317
imp 13318 89
imp 1717 13319
imp 13320 89
imp 13312 13321
imp 13322 89
= 1611 12476
imp 13324 89
all 13325
imp 13326 89
+ 12481 252
= 17 13328
imp 13329 89
all 13330
imp 13331 89
imp 13332 89
imp 13327 13333
imp 13334 89
imp 13335 89
imp 12473 13336
imp 13337 89
imp 13338 89
imp 232 13339
imp 13340 89
imp 13341 89
all 13342
imp 13343 89
imp 13344 89
all 13345
imp 13346 89
= 915 4030
imp 13348 89
imp 914 13349
imp 13350 89
imp 13351 89
all 13352
imp 13353 89
imp 550 13354
imp 13355 89
imp 910 13356
imp 13357 89
imp 1787 3651
imp 13358 13359
imp 13347 13360
imp 13323 13361
imp 13310 13362
imp 13299 13363
all 13364
all 13365
= 2735 12626
imp 13367 89
all 13368
imp 13369 89
+ 12631 1412
= 17 13371
imp 13372 89
all 13373
imp 13374 89
imp 13375 89
imp 13370 13376
imp 13377 89
imp 13378 89
imp 12623 13379
imp 13380 89
imp 13381 89
imp 232 13382
imp 13383 89
imp 13384 89
all 13385
imp 13386 89
imp 13387 89
all 13388
imp 13389 89
= 12119 12186
imp 13391 89
imp 3480 13392
imp 13393 89
imp 13394 89
all 13395
imp 13396 89
imp 3474 13397
imp 13398 89
imp 12117 13399
imp 13400 89
= 112 747
imp 1711 13402
= 1723 780
imp 13404 89
all 13405
imp 13406 89
imp 13407 89
imp 1721 13408
imp 13409 89
imp 1717 13410
imp 13411 89
imp 13403 13412
imp 13413 89
= 1611 12626
imp 13415 89
all 13416
imp 13417 89
+ 12631 252
= 17 13419
imp 13420 89
all 13421
imp 13422 89
imp 13423 89
imp 13418 13424
imp 13425 89
imp 13426 89
imp 12623 13427
imp 13428 89
imp 13429 89
imp 232 13430
imp 13431 89
imp 13432 89
all 13433
imp 13434 89
imp 13435 89
all 13436
imp 13437 89
= 915 4179
imp 13439 89
imp 914 13440
imp 13441 89
imp 13442 89
all 13443
imp 13444 89
imp 550 13445
imp 13446 89
imp 910 13447
imp 13448 89
imp 13449 1789
imp 13438 13450
imp 13414 13451
imp 13401 13452
imp 13390 13453
all 13454
all 13455
all 13456
= 12252 12766
imp 13458 89
all 13459
imp 13460 89
+ 12771 1670
= 17 13462
imp 13463 89
all 13464
imp 13465 89
imp 13466 89
imp 13461 13467
imp 13468 89
imp 13469 89
imp 12763 13470
imp 13471 89
imp 13472 89
imp 232 13473
imp 13474 89
imp 13475 89
all 13476
imp 13477 89
imp 13478 89
all 13479
imp 13480 89
imp 3512 1468
* 1491 252
+ 13483 1
= 13484 12349
imp 13485 89
imp 3517 13486
imp 13487 89
imp 13488 89
all 13489
imp 13490 89
imp 3511 13491
imp 13492 89
imp 13482 13493
imp 13494 89
= 1611 12766
imp 13496 89
all 13497
imp 13498 89
+ 12771 252
= 17 13500
imp 13501 89
all 13502
imp 13503 89
imp 13504 89
imp 13499 13505
imp 13506 89
imp 13507 89
imp 12763 13508
imp 13509 89
imp 13510 89
imp 232 13511
imp 13512 89
imp 13513 89
all 13514
imp 13515 89
imp 13516 89
all 13517
imp 13518 89
= 915 12186
imp 13520 89
imp 914 13521
imp 13522 89
imp 13523 89
all 13524
imp 13525 89
imp 550 13526
imp 13527 89
imp 910 13528
imp 13529 89
imp 13530 1789
imp 13519 13531
imp 1734 13532
imp 13495 13533
imp 13481 13534
all 13535
all 13536
all 13537
all 13538
= 1437 12894
imp 13540 89
all 13541
imp 13542 89
+ 12899 747
= 17 13544
imp 13545 89
all 13546
imp 13547 89
imp 13548 89
imp 13543 13549
imp 13550 89
imp 13551 89
imp 12891 13552
imp 13553 89
imp 13554 89
imp 232 13555
imp 13556 89
imp 13557 89
all 13558
imp 13559 89
imp 13560 89
all 13561
imp 13562 89
= 1611 12894
imp 13564 89
all 13565
imp 13566 89
+ 12899 252
= 17 13568
imp 13569 89
all 13570
imp 13571 89
imp 13572 89
imp 13567 13573
imp 13574 89
imp 13575 89
imp 12891 13576
imp 13577 89
imp 13578 89
imp 232 13579
imp 13580 89
imp 13581 89
all 13582
imp 13583 89
imp 13584 89
all 13585
imp 13586 89
= 915 12349
imp 13588 89
imp 914 13589
imp 13590 89
imp 13591 89
all 13592
imp 13593 89
imp 550 13594
imp 13595 89
imp 910 13596
imp 13597 89
imp 13598 1789
imp 13587 13599
imp 1734 13600
imp 12988 13601
imp 13563 13602
all 13603
all 13604
all 13605
all 13606
all 13607
= 1437 13000
imp 13609 89
all 13610
imp 13611 89
+ 13005 747
= 17 13613
imp 13614 89
all 13615
imp 13616 89
imp 13617 89
imp 13612 13618
imp 13619 89
imp 13620 89
imp 12996 13621
imp 13622 89
imp 13623 89
imp 232 13624
imp 13625 89
imp 13626 89
all 13627
imp 13628 89
imp 13629 89
all 13630
imp 13631 89
= 1611 13000
imp 13633 89
all 13634
imp 13635 89
+ 13005 252
= 17 13637
imp 13638 89
all 13639
imp 13640 89
imp 13641 89
imp 13636 13642
imp 13643 89
imp 13644 89
imp 12996 13645
imp 13646 89
imp 13647 89
imp 232 13648
imp 13649 89
imp 13650 89
all 13651
imp 13652 89
imp 13653 89
all 13654
imp 13655 89
= 915 12521
imp 13657 89
imp 914 13658
imp 13659 89
imp 13660 89
all 13661
imp 13662 89
imp 550 13663
imp 13664 89
imp 910 13665
imp 13666 89
imp 13667 1789
imp 13656 13668
imp 1734 13669
imp 13059 13670
imp 13632 13671
all 13672
all 13673
all 13674
all 13675
all 13676
all 13677
spec 13678 1412 2540
spec 13608 252 13679
spec 13539 127 13680
spec 13457 112 13681
spec 13366 17 13682
spec 13275 5 13683
spec 13180 1 13684
mp 13128 13685 2540
mp 4079 13686 2540
mp 1734 13687 2540
mp 11928 13688 2540
mp 4114 13689 2540
mp 1787 13690 2540
subst 2996 1 569 13104 13691
= 780 127
imp 1711 13693
= 2701 216
imp 13695 89
all 13696
imp 13697 89
+ 1722 1438
= 13699 252
imp 13700 89
all 13701
imp 13702 89
imp 13703 89
imp 13698 13704
imp 13705 89
imp 1717 13706
imp 13707 89
imp 13694 13708
imp 13709 89
= 1438 252
imp 1711 13711
= 2717 216
imp 13713 89
all 13714
imp 13715 89
+ 1722 1491
= 13717 569
imp 13718 89
all 13719
imp 13720 89
imp 13721 89
imp 13716 13722
imp 13723 89
imp 1717 13724
imp 13725 89
imp 13712 13726
imp 13727 89
imp 3243 11781
imp 13728 13729
= 5 569
imp 1711 13731
= 2997 576
imp 13733 89
all 13734
imp 13735 89
imp 13736 89
imp 6147 13737
imp 13738 89
imp 1717 13739
imp 13740 89
imp 13732 13741
imp 13742 89
imp 4690 104
imp 13743 13744
all 13745
= 5 576
imp 908 13747
= 1287 747
imp 13749 89
all 13750
imp 13751 89
imp 13752 89
imp 797 13753
imp 13754 89
imp 550 13755
imp 13756 89
imp 13748 13757
imp 13758 89
imp 5472 104
imp 13759 13760
all 13761
all 13762
spec 1303 127 2540
spec 13763 216 13764
spec 13746 780 13765
spec 13730 112 13766
imp 1711 11781
= 13717 5
imp 13769 89
all 13770
imp 13771 89
imp 13772 89
imp 13716 13773
imp 13774 89
imp 1717 13775
imp 13776 89
imp 13768 13777
imp 13778 89
imp 12443 3512
* 1412 1491
+ 13781 1
= 13782 1661
imp 13783 89
imp 12452 13784
imp 13785 89
imp 13786 89
all 13787
imp 13788 89
imp 12448 13789
imp 13790 89
imp 13780 13791
imp 13792 89
= 12415 7025
imp 13794 89
all 13795
imp 13796 89
+ 7030 3080
= 17 13798
imp 13799 89
all 13800
imp 13801 89
imp 13802 89
imp 13797 13803
imp 13804 89
imp 13805 89
imp 7023 13806
imp 13807 89
imp 13808 89
imp 232 13809
imp 13810 89
imp 13811 89
all 13812
imp 13813 89
imp 13814 89
all 13815
imp 13816 89
imp 11964 12059
* 3752 1661
+ 13819 1
= 13820 3676
imp 13821 89
imp 11974 13822
imp 13823 89
imp 13824 89
all 13825
imp 13826 89
imp 11970 13827
imp 13828 89
imp 13818 13829
imp 13830 89
imp 12058 11964
* 3686 3752
+ 13833 1
= 13834 3878
imp 13835 89
imp 12068 13836
imp 13837 89
imp 13838 89
all 13839
imp 13840 89
imp 12064 13841
imp 13842 89
imp 13832 13843
imp 13844 89
+ 4132 1
= 13846 12091
imp 13847 89
all 13848
imp 13849 89
+ 12096 1661
= 17 13851
imp 13852 89
all 13853
imp 13854 89
imp 13855 89
imp 13850 13856
imp 13857 89
imp 13858 89
imp 12088 13859
imp 13860 89
imp 13861 89
imp 232 13862
imp 13863 89
imp 13864 89
all 13865
imp 13866 89
imp 13867 89
all 13868
imp 13869 89
= 1412 0
imp 13871 12443
= 289 1670
imp 13873 89
all 13874
imp 13875 89
= 7 3080
imp 13877 89
all 13878
imp 13879 89
* 1670 1412
+ 13881 1
= 13882 3752
imp 13883 89
imp 13880 13884
imp 13885 89
imp 13886 89
all 13887
imp 13888 89
imp 13876 13889
imp 13890 89
imp 13872 13891
imp 13892 89
imp 2751 191
* 576 5
+ 13895 1
= 13896 3878
imp 13897 89
imp 2760 13898
imp 13899 89
imp 13900 89
all 13901
imp 13902 89
imp 2756 13903
imp 13904 89
imp 13894 13905
imp 13906 89
= 1491 1
imp 13907 13908
imp 13152 13909
imp 13893 13910
imp 13870 13911
imp 13845 13912
imp 12057 13913
imp 12222 12058
* 3888 3686
+ 13916 1
= 13917 4030
imp 13918 89
imp 12231 13919
imp 13920 89
imp 13921 89
all 13922
imp 13923 89
imp 12227 13924
imp 13925 89
imp 13915 13926
imp 13927 89
+ 12089 1
= 13929 12254
imp 13930 89
all 13931
imp 13932 89
+ 12259 3752
= 17 13934
imp 13935 89
all 13936
imp 13937 89
imp 13938 89
imp 13933 13939
imp 13940 89
imp 13941 89
imp 12251 13942
imp 13943 89
imp 13944 89
imp 232 13945
imp 13946 89
imp 13947 89
all 13948
imp 13949 89
imp 13950 89
all 13951
imp 13952 89
imp 11965 13871
= 289 3080
imp 13955 89
all 13956
imp 13957 89
= 7 1661
imp 13959 89
all 13960
imp 13961 89
* 3080 1670
+ 13963 1
= 13964 3686
imp 13965 89
imp 13962 13966
imp 13967 89
imp 13968 89
all 13969
imp 13970 89
imp 13958 13971
imp 13972 89
imp 13954 13973
imp 13974 89
= 1412 1
imp 12512 13976
imp 12329 13977
imp 13975 13978
imp 13953 13979
imp 13928 13980
imp 12221 13981
all 13982
imp 12385 12222
* 3676 3888
+ 13985 1
= 13986 4179
imp 13987 89
imp 12394 13988
imp 13989 89
imp 13990 89
all 13991
imp 13992 89
imp 12390 13993
imp 13994 89
imp 13984 13995
imp 13996 89
+ 3687 1
= 13998 12417
imp 13999 89
all 14000
imp 14001 89
+ 12422 3686
= 17 14003
imp 14004 89
all 14005
imp 14006 89
imp 14007 89
imp 14002 14008
imp 14009 89
imp 14010 89
imp 12414 14011
imp 14012 89
imp 14013 89
imp 232 14014
imp 14015 89
imp 14016 89
all 14017
imp 14018 89
imp 14019 89
all 14020
imp 14021 89
imp 12059 908
= 289 1661
imp 14024 89
all 14025
imp 14026 89
= 7 3752
imp 14028 89
all 14029
imp 14030 89
* 1661 112
+ 14032 1
= 14033 3888
imp 14034 89
imp 14031 14035
imp 14036 89
imp 14037 89
all 14038
imp 14039 89
imp 14027 14040
imp 14041 89
imp 14023 14042
imp 14043 89
imp 12501 12663
imp 14044 14045
imp 14022 14046
imp 13997 14047
imp 12384 14048
all 14049
all 14050
imp 12558 12385
* 3878 3676
+ 14053 1
= 14054 12186
imp 14055 89
imp 12567 14056
imp 14057 89
imp 14058 89
all 14059
imp 14060 89
imp 12563 14061
imp 14062 89
imp 14052 14063
imp 14064 89
imp 12651 12803
imp 13174 14066
imp 12604 14067
imp 14065 14068
imp 12557 14069
all 14070
all 14071
all 14072
= 12720 12349
imp 14074 89
imp 12718 14075
imp 14076 89
imp 14077 89
all 14078
imp 14079 89
imp 12714 14080
imp 14081 89
imp 12710 14082
imp 14083 89
imp 12791 12931
imp 1540 14085
imp 12755 14086
imp 14084 14087
imp 12708 14088
all 14089
all 14090
all 14091
all 14092
imp 12919 13037
imp 1540 14094
imp 12883 14095
imp 12988 14096
imp 12848 14097
all 14098
all 14099
all 14100
all 14101
all 14102
imp 13025 13071
imp 1540 14104
imp 1527 14105
imp 13059 14106
imp 12977 14107
all 14108
all 14109
all 14110
all 14111
all 14112
all 14113
= 1479 12813
imp 14115 89
imp 1477 14116
imp 14117 89
imp 14118 89
all 14119
imp 14120 89
imp 1473 14121
imp 14122 89
imp 1469 14123
imp 14124 89
= 894 12813
imp 14126 89
imp 480 14127
imp 14128 89
imp 14129 89
all 14130
imp 14131 89
imp 298 14132
imp 14133 89
imp 932 14134
imp 14135 89
imp 14136 1165
imp 1577 14137
imp 1540 14138
imp 1527 14139
imp 14125 14140
imp 1466 14141
all 14142
all 14143
all 14144
all 14145
all 14146
all 14147
all 14148
spec 1602 3888 2540
spec 14149 3752 14150
spec 14114 1412 14151
spec 14103 1661 14152
spec 14093 3080 14153
spec 14073 1491 14154
spec 14051 1438 14155
spec 13983 252 14156
spec 13914 127 14157
mp 12022 14158 2540
mp 13831 14159 2540
mp 13817 14160 2540
mp 13793 14161 2540
mp 13128 14162 2540
mp 4079 14163 2540
subst 13779 1438 127 14164 2540
mp 13710 13767 14165
mp 1734 14166 2540
subst 11781 112 569 13692 14167
mp 11780 2540 14168
intro 14169
gen 14170
mp 2577 2579 14171
intro 14172
dne 14173
mp 11779 2540 14174
intro 14175
gen 14176
mp 11762 11778 14177
intro 14178
dne 14179
mp 11749 2540 14180
intro 14181
gen 14182
mp 11747 11748 14183
intro 14184
dne 14185
mp 11708 2540 14186
intro 14187
gen 14188
mp 2577 2579 14189
intro 14190
dne 14191
mp 11707 2540 14192
intro 14193
gen 14194
mp 11690 11706 14195
intro 14196
dne 14197
mp 11677 2540 14198
intro 14199
gen 14200
mp 11674 11676 14201
intro 14202
dne 14203
intro 14204
intro 14205
intro 14206
intro 14207
intro 14208
intro 14209
gen 14210
gen 14211
gen 14212
gen 14213
gen 14214
gen 14215
gen 14216
intro 14217
intro 14218
intro 14219
intro 14220
gen 14221
gen 14222
gen 14223
gen 14224
gen 14225
gen 14226
mp 1882 11635 14227
intro 14228
* 17 112
+ 14230 1
= 14231 780
imp 14232 89
imp 480 14233
imp 14234 89
imp 14235 89
all 14236
imp 14237 89
imp 298 14238
imp 14239 89
imp 11215 14240
imp 14241 89
imp 908 1209
+ 11599 1
= 14244 1438
imp 14245 89
imp 914 14246
imp 14247 89
imp 14248 89
all 14249
imp 14250 89
imp 550 14251
imp 14252 89
imp 14243 14253
imp 14254 89
= 1191 1438
imp 14256 89
imp 914 14257
imp 14258 89
imp 14259 89
all 14260
imp 14261 89
imp 550 14262
imp 14263 89
imp 1190 14264
imp 14265 89
imp 14266 1788
imp 14255 14267
= 147 1491
imp 14269 89
imp 1157 14270
imp 14271 89
imp 14272 89
all 14273
imp 14274 89
imp 417 14275
imp 14276 89
imp 1210 14277
imp 14278 89
= 1159 1491
imp 14280 89
imp 1157 14281
imp 14282 89
imp 14283 89
all 14284
imp 14285 89
imp 417 14286
imp 14287 89
imp 2584 14288
imp 14289 89
imp 14290 104
imp 14279 14291
all 14292
imp 4178 104
imp 1769 14294
all 14295
all 14296
spec 1207 747 2540
spec 14297 5 14298
spec 14293 17 14299
spec 14268 1 14300
imp 191 1209
= 10845 1438
imp 14303 89
imp 436 14304
imp 14305 89
imp 14306 89
all 14307
imp 14308 89
imp 302 14309
imp 14310 89
imp 14302 14311
imp 14312 89
* 747 569
s 14314
+ 14315 1
= 14316 1552
imp 14317 89
all 14318
imp 14319 89
+ 1557 14314
= 17 14321
imp 14322 89
all 14323
imp 14324 89
imp 14325 89
imp 14320 14326
imp 14327 89
imp 14328 89
imp 1548 14329
imp 14330 89
imp 14331 89
imp 232 14332
imp 14333 89
imp 14334 89
all 14335
imp 14336 89
imp 14337 89
all 14338
imp 14339 89
+ 1670 1412
= 169 14341
imp 14342 89
all 14343
imp 14344 89
imp 14345 1432
all 14346
all 14347
+ 1491 1438
s 14349
* 14350 5
s 14351
= 1611 14352
imp 14353 89
all 14354
imp 14355 89
* 1 14352
+ 14357 252
= 17 14358
imp 14359 89
all 14360
imp 14361 89
imp 14362 89
imp 14356 14363
imp 14364 89
imp 14365 89
imp 14348 14366
imp 14367 89
imp 14368 89
imp 232 14369
imp 14370 89
imp 14371 89
all 14372
imp 14373 89
imp 14374 89
all 14375
imp 14376 89
= 722 14352
imp 14378 89
all 14379
imp 14380 89
+ 14357 112
= 17 14382
imp 14383 89
all 14384
imp 14385 89
imp 14386 89
imp 14381 14387
imp 14388 89
imp 14389 89
imp 14348 14390
imp 14391 89
imp 14392 89
imp 232 14393
imp 14394 89
imp 14395 89
all 14396
imp 14397 89
imp 14398 89
all 14399
imp 14400 89
imp 14401 1165
imp 14377 14402
+ 3080 1670
= 169 14404
imp 14405 89
all 14406
imp 14407 89
imp 14408 1432
all 14409
all 14410
s 1541
* 14412 5
s 14413
= 619 14414
imp 14415 89
all 14416
imp 14417 89
* 1 14414
+ 14419 127
= 17 14420
imp 14421 89
all 14422
imp 14423 89
imp 14424 89
imp 14418 14425
imp 14426 89
imp 14427 89
imp 14411 14428
imp 14429 89
imp 14430 89
imp 232 14431
imp 14432 89
imp 14433 89
all 14434
imp 14435 89
imp 14436 89
all 14437
imp 14438 89
= 722 14414
imp 14440 89
all 14441
imp 14442 89
+ 14419 112
= 17 14444
imp 14445 89
all 14446
imp 14447 89
imp 14448 89
imp 14443 14449
imp 14450 89
imp 14451 89
imp 14411 14452
imp 14453 89
imp 14454 89
imp 232 14455
imp 14456 89
imp 14457 89
all 14458
imp 14459 89
imp 14460 89
all 14461
imp 14462 89
imp 14463 104
imp 14439 14464
all 14465
imp 1080 1432
all 14467
all 14468
imp 14469 1317
imp 14470 89
imp 14471 89
imp 232 14472
imp 14473 89
imp 14474 89
all 14475
imp 14476 89
imp 14477 89
all 14478
imp 14479 89
imp 14469 1115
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
imp 14491 104
imp 14480 14492
all 14493
all 14494
+ 576 569
spec 1333 216 2540
spec 14495 14496 14497
spec 14466 5 14498
spec 14403 1373 14499
mp 1577 14500 2540
= 722 1441
imp 14502 89
all 14503
imp 14504 89
+ 1446 112
= 17 14506
imp 14507 89
all 14508
imp 14509 89
imp 14510 89
imp 14505 14511
imp 14512 89
imp 14513 89
imp 1435 14514
imp 14515 89
imp 14516 89
imp 232 14517
imp 14518 89
imp 14519 89
all 14520
imp 14521 89
imp 14522 89
all 14523
imp 14524 89
* 780 112
s 14526
+ 14527 1
= 14528 14352
imp 14529 89
all 14530
imp 14531 89
+ 14357 14526
= 17 14533
imp 14534 89
all 14535
imp 14536 89
imp 14537 89
imp 14532 14538
imp 14539 89
imp 14540 89
imp 14348 14541
imp 14542 89
imp 14543 89
imp 232 14544
imp 14545 89
imp 14546 89
all 14547
imp 14548 89
imp 14549 89
all 14550
imp 14551 89
imp 14525 14552
+ 3080 569
= 169 14554
imp 14555 89
all 14556
imp 14557 89
imp 14558 1432
all 14559
all 14560
* 1438 112
s 14562
+ 14563 1
+ 1412 127
s 14565
* 14566 5
s 14567
= 14564 14568
imp 14569 89
all 14570
imp 14571 89
* 1 14568
+ 14573 14562
= 17 14574
imp 14575 89
all 14576
imp 14577 89
imp 14578 89
imp 14572 14579
imp 14580 89
imp 14581 89
imp 14561 14582
imp 14583 89
imp 14584 89
imp 232 14585
imp 14586 89
imp 14587 89
all 14588
imp 14589 89
imp 14590 89
all 14591
imp 14592 89
imp 2431 14593
all 14594
+ 1661 569
= 169 14596
imp 14597 89
all 14598
imp 14599 89
imp 14600 1432
all 14601
all 14602
+ 1670 127
s 14604
* 14605 5
s 14606
= 1375 14607
imp 14608 89
all 14609
imp 14610 89
* 1 14607
+ 14612 1373
= 17 14613
imp 14614 89
all 14615
imp 14616 89
imp 14617 89
imp 14611 14618
imp 14619 89
imp 14620 89
imp 14603 14621
imp 14622 89
imp 14623 89
imp 232 14624
imp 14625 89
imp 14626 89
all 14627
imp 14628 89
imp 14629 89
all 14630
imp 14631 89
imp 2431 14632
all 14633
all 14634
imp 2882 14635
imp 1369 1432
all 14637
all 14638
imp 14639 1393
imp 14640 89
imp 14641 89
imp 232 14642
imp 14643 89
imp 14644 89
all 14645
imp 14646 89
imp 14647 89
all 14648
imp 14649 89
imp 2431 14650
all 14651
all 14652
imp 2431 14653
all 14654
spec 1410 216 2540
spec 14655 576 14656
spec 14636 252 14657
mp 1466 14658 2540
spec 14595 569 14659
spec 14553 112 14660
mp 1527 14661 2540
mp 14340 14501 14662
subst 961 5 1373 14663 6501
= 7981 569
imp 14665 89
imp 6797 14666
imp 14667 89
imp 14668 89
all 14669
imp 14670 89
imp 2252 14671
imp 14672 89
imp 8602 14673
imp 14674 89
* 569 127
= 14676 0
imp 14677 191
* 576 252
= 289 14679
imp 14680 89
all 14681
imp 14682 89
= 7 14314
imp 14684 89
all 14685
imp 14686 89
* 14679 5
+ 14688 1
= 14689 1438
imp 14690 89
imp 14687 14691
imp 14692 89
imp 14693 89
all 14694
imp 14695 89
imp 14683 14696
imp 14697 89
imp 14678 14698
imp 14699 89
imp 14675 14700
imp 2773 14701
imp 2252 14702
imp 2756 14703
= 6812 1491
imp 14705 89
imp 2783 14706
imp 14707 89
imp 14708 89
all 14709
imp 14710 89
imp 2777 14711
imp 14712 89
imp 6810 14713
imp 14714 89
* 569 5
+ 14716 1
= 14717 17
imp 14718 89
imp 1477 14719
imp 14720 89
imp 14721 89
all 14722
imp 14723 89
imp 1473 14724
imp 14725 89
imp 7460 14726
imp 14727 89
= 14679 0
imp 14729 191
= 289 14314
imp 14731 89
all 14732
imp 14733 89
* 780 576
= 7 14735
imp 14736 89
all 14737
imp 14738 89
* 14314 5
+ 14740 1
= 14741 1491
imp 14742 89
imp 14739 14743
imp 14744 89
imp 14745 89
all 14746
imp 14747 89
imp 14734 14748
imp 14749 89
imp 14730 14750
imp 14751 89
imp 14728 14752
imp 14715 14753
imp 1473 14754
imp 2777 14755
all 14756
= 6811 0
imp 14758 191
= 289 14526
imp 14760 89
all 14761
imp 14762 89
* 1438 127
= 7 14764
imp 14765 89
all 14766
imp 14767 89
* 14526 5
+ 14769 1
= 14770 1412
imp 14771 89
imp 14768 14772
imp 14773 89
imp 14774 89
all 14775
imp 14776 89
imp 14763 14777
imp 14778 89
imp 14759 14779
imp 14780 89
imp 1232 14781
imp 4704 14782
imp 550 14783
imp 3120 14784
all 14785
all 14786
= 147 1670
imp 14788 89
imp 1157 14789
imp 14790 89
imp 14791 89
all 14792
imp 14793 89
imp 417 14794
imp 14795 89
imp 1210 14796
imp 14797 89
= 1245 1670
imp 14799 89
imp 1243 14800
imp 14801 89
imp 14802 89
all 14803
imp 14804 89
imp 1238 14805
imp 14806 89
imp 1234 14807
imp 14808 89
imp 1232 14809
imp 14798 14810
imp 550 14811
imp 417 14812
all 14813
all 14814
all 14815
spec 1264 747 2540
spec 14816 252 14817
spec 14787 112 14818
spec 14757 127 14819
spec 14704 17 14820
spec 2883 252 2889
mp 1466 14822 2540
mp 1473 14821 14823
imp 14525 302
spec 2885 569 2888
spec 14825 112 14826
mp 1527 14827 2540
mp 417 14824 14828
mp 1490 14829 2540
mp 1540 14830 2540
subst 14313 1373 5 14664 14831
mp 14242 14301 14832
mp 1588 14833 2540
intro 14834
intro 14835
intro 14836
intro 14837
intro 14838
intro 14839
gen 14840
gen 14841
gen 14842
gen 14843
gen 14844
gen 14845
gen 14846
gen 14847
gen 14848
mp 1603 14229 14849
intro 14850
imp 850 1350
all 14852
all 14853
imp 14854 1065
imp 14855 89
imp 14856 89
imp 232 14857
imp 14858 89
imp 14859 89
all 14860
imp 14861 89
imp 14862 89
all 14863
imp 14864 89
+ 747 846
= 169 14866
imp 14867 89
all 14868
imp 14869 89
imp 14870 1350
all 14871
all 14872
+ 569 618
s 14874
* 14875 5
s 14876
= 1375 14877
imp 14878 89
all 14879
imp 14880 89
* 1 14877
+ 14882 1373
= 17 14883
imp 14884 89
all 14885
imp 14886 89
imp 14887 89
imp 14881 14888
imp 14889 89
imp 14890 89
imp 14873 14891
imp 14892 89
imp 14893 89
imp 232 14894
imp 14895 89
imp 14896 89
all 14897
imp 14898 89
imp 14899 89
all 14900
imp 14901 89
imp 14865 14902
all 14903
imp 1406 14904
all 14905
+ 576 0
= 169 14907
imp 14908 89
all 14909
imp 14910 89
imp 14911 1096
all 14912
all 14913
s 1148
+ 14915 1
s 6452
* 14917 5
s 14918
= 14916 14919
imp 14920 89
all 14921
imp 14922 89
* 1 14919
+ 14924 1148
= 17 14925
imp 14926 89
all 14927
imp 14928 89
imp 14929 89
imp 14923 14930
imp 14931 89
imp 14932 89
imp 14914 14933
imp 14934 89
imp 14935 89
imp 232 14936
imp 14937 89
imp 14938 89
all 14939
imp 14940 89
imp 14941 89
all 14942
imp 14943 89
imp 10441 14944
all 14945
ind 1406
= 169 4518
imp 14948 89
all 14949
imp 14950 89
imp 14951 1350
all 14952
all 14953
+ 569 0
s 14955
* 14956 5
s 14957
= 722 14958
imp 14959 89
all 14960
imp 14961 89
* 1 14958
+ 14963 112
= 17 14964
imp 14965 89
all 14966
imp 14967 89
imp 14968 89
imp 14962 14969
imp 14970 89
imp 14971 89
imp 14954 14972
imp 14973 89
imp 14974 89
imp 232 14975
imp 14976 89
imp 14977 89
all 14978
imp 14979 89
imp 14980 89
all 14981
imp 14982 89
= 1 69
= 70 17
imp 8548 1049
spec 1051 112 2540
spec 14986 1 14987
mp 10441 14988 2540
subst 1770 1 51 14989 7108
spec 53 5 2540
subst 14985 51 1 14990 14991
refl 59
law 14993
subst 14984 59 5 14992 14994
imp 568 1350
all 14996
all 14997
= 1611 8570
imp 14999 89
all 15000
imp 15001 89
+ 8575 252
= 17 15003
imp 15004 89
all 15005
imp 15006 89
imp 15007 89
imp 15002 15008
imp 15009 89
imp 15010 89
imp 14998 15011
imp 15012 89
imp 15013 89
imp 232 15014
imp 15015 89
imp 15016 89
all 15017
imp 15018 89
imp 15019 89
all 15020
imp 15021 89
+ 17 0
= 1 5626
add0 17
law 15025
refl 15023
law 15027
subst 15024 15023 17 15026 15028
subst 15022 17 15023 15029 2540
subst 14983 5 59 14995 15030
intro 15031
gen 15032
mp 14946 14947 15033
= 5 9280
imp 15035 89
imp 8264 15036
imp 15037 89
imp 15038 89
all 15039
imp 10753 2287
all 15041
all 15042
imp 15043 10772
imp 15044 89
imp 15045 89
imp 232 15046
imp 15047 89
imp 15048 89
all 15049
imp 15050 89
imp 15051 89
all 15052
imp 15053 89
* 1 569
= 5 15055
imp 15056 89
imp 9354 15057
imp 15058 89
imp 15059 89
all 15060
imp 15061 89
imp 15054 15062
imp 850 8211
all 15064
all 15065
imp 15066 1065
imp 15067 89
imp 15068 89
imp 232 15069
imp 15070 89
imp 15071 89
all 15072
imp 15073 89
imp 15074 89
all 15075
imp 15076 89
* 1 576
= 5 15078
imp 15079 89
imp 9663 15080
imp 15081 89
imp 15082 89
all 15083
imp 15084 89
imp 15077 15085
all 15086
spec 1137 127 2540
spec 15087 5 15088
spec 15063 1 15089
mp 14865 15090 2540
+ 780 2614
= 169 15092
imp 15093 89
all 15094
imp 15095 89
imp 15096 2287
all 15097
all 15098
s 14676
+ 15100 1
+ 576 620
s 15102
* 15103 5
s 15104
= 15101 15105
imp 15106 89
all 15107
imp 15108 89
* 1 15105
+ 15110 14676
= 17 15111
imp 15112 89
all 15113
imp 15114 89
imp 15115 89
imp 15109 15116
imp 15117 89
imp 15118 89
imp 15099 15119
imp 15120 89
imp 15121 89
imp 232 15122
imp 15123 89
imp 15124 89
all 15125
imp 15126 89
imp 15127 89
all 15128
imp 15129 89
+ 1438 1436
= 169 15131
imp 15132 89
all 15133
imp 15134 89
imp 15135 8211
all 15136
all 15137
s 14866
* 15139 5
s 15140
= 722 15141
imp 15142 89
all 15143
imp 15144 89
* 1 15141
+ 15146 112
= 17 15147
imp 15148 89
all 15149
imp 15150 89
imp 15151 89
imp 15145 15152
imp 15153 89
imp 15154 89
imp 15138 15155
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
* 311 252
* 1158 569
= 15168 1
* 112 9280
* 127 1006
= 15171 7265
subst 961 5 9280 2540 6501
refl 15170
law 15174
subst 15172 9280 5 15173 15175
* 1 854
= 1 15171
= 15171 1
* 1127 252
* 1991 1
* 5 7265
= 15181 15182
spec 86 1 2540
spec 85 112 15184
spec 15183 252 15185
= 15168 15055
* 1 127
= 7265 15188
spec 66 112 2540
spec 15189 1 15190
refl 15167
law 15192
subst 15187 311 1127 15191 15193
= 1 15168
* 1158 1
* 127 59
= 15196 15197
* 7980 1
* 252 59
= 15199 15200
all 15201
spec 86 112 2540
spec 15202 1 15203
spec 15198 252 15204
subst 15195 15167 15170 15205 15193
subst 15179 15167 15180 15194 15206
subst 15179 15180 15177 15186 15207
subst 15178 15170 15177 15208 15175
subst 15169 15180 15177 15186 15194
subst 15169 15177 15170 15209 15210
subst 15169 15170 148 15176 15211
imp 568 8211
all 15213
all 15214
* 2895 780
s 15216
+ 15217 1
= 15218 8570
imp 15219 89
all 15220
imp 15221 89
+ 8575 15216
= 17 15223
imp 15224 89
all 15225
imp 15226 89
imp 15227 89
imp 15222 15228
imp 15229 89
imp 15230 89
imp 15215 15231
imp 15232 89
imp 15233 89
imp 232 15234
imp 15235 89
imp 15236 89
all 15237
imp 15238 89
imp 15239 89
all 15240
imp 15241 89
+ 127 168
+ 252 112
s 15244
= 15245 1
+ 17 127
+ 51 15247
+ 252 356
= 1 15249
= 15249 1
+ 51 17
+ 127 15252
+ 252 5615
= 15254 1
+ 51 133
+ 51 15244
= 15257 289
+ 1 252
= 2266 15259
spec 15 127 2540
spec 15260 17 15261
refl 15256
law 15263
subst 15258 133 15247 15262 15264
+ 252 289
+ 51 2266
= 15266 15267
+ 569 8
+ 5 8096
= 15269 15270
all 15271
spec 34 127 2540
spec 15272 51 15273
spec 15268 17 15274
subst 15255 15256 15248 15265 15275
= 15249 2266
= 356 1
+ 17 51
+ 1 112
= 113 15280
spec 15 17 2540
spec 15281 51 15282
= 1 5618
= 5618 1
s 15023
= 5627 193
refl 15286
law 15288
subst 15287 15023 17 15026 15289
addS 17 0
law 15291
subst 15285 15286 168 15290 15292
refl 15279
law 15294
subst 15284 15279 168 15293 15295
subst 15278 15279 15252 15283 15296
refl 15243
law 15298
subst 15277 168 15252 15297 15299
subst 15251 15253 15248 15276 15300
subst 15250 15243 15248 15301 15299
+ 15247 51
+ 112 252
+ 15304 51
= 15305 1
+ 51 127
+ 17 15307
+ 112 289
+ 51 113
= 15309 15310
+ 127 8
+ 5 128
= 15312 15313
all 15314
spec 34 17 2540
spec 15315 51 15316
spec 15311 127 15317
+ 17 5623
+ 252 51
+ 112 15320
= 15321 113
spec 15260 51 15261
refl 15319
law 15324
subst 15322 5623 15307 15323 15325
+ 15304 1
+ 112 2266
= 15327 15328
+ 127 5
+ 15330 1
= 15331 15312
all 15332
spec 23 17 2540
spec 15333 127 15334
spec 15329 51 15335
subst 15306 15319 15308 15326 15336
subst 15306 15308 15248 15318 15337
s 15247
= 1 15305
+ 15247 0
s 15341
+ 15304 0
s 15343
= 15344 193
add0 15247
law 15346
refl 15342
law 15348
subst 15345 15341 15247 15347 15349
addS 15247 0
law 15351
subst 15306 15342 15339 15350 15352
refl 15303
law 15354
subst 15340 15303 15339 15353 15355
= 15245 193
refl 984
law 15358
subst 15357 133 15247 15262 15359
subst 15246 15339 15303 15356 15360
subst 15246 15303 15248 15338 15361
subst 15246 15248 15243 15302 15362
+ 780 576
= 169 15364
imp 15365 89
all 15366
imp 15367 89
imp 15368 2287
all 15369
all 15370
+ 576 252
s 15372
* 15373 5
s 15374
= 9745 15375
imp 15376 89
all 15377
imp 15378 89
* 1 15375
+ 15380 2930
= 17 15381
imp 15382 89
all 15383
imp 15384 89
imp 15385 89
imp 15379 15386
imp 15387 89
imp 15388 89
imp 15371 15389
imp 15390 89
imp 15391 89
imp 232 15392
imp 15393 89
imp 15394 89
all 15395
imp 15396 89
imp 15397 89
all 15398
imp 15399 89
+ 1438 747
= 169 15401
imp 15402 89
all 15403
imp 15404 89
imp 15405 8211
all 15406
all 15407
s 1365
* 15409 5
s 15410
= 722 15411
imp 15412 89
all 15413
imp 15414 89
* 1 15411
+ 15416 112
= 17 15417
imp 15418 89
all 15419
imp 15420 89
imp 15421 89
imp 15415 15422
imp 15423 89
imp 15424 89
imp 15408 15425
imp 15426 89
imp 15427 89
imp 232 15428
imp 15429 89
imp 15430 89
all 15431
imp 15432 89
imp 15433 89
all 15434
imp 15435 89
s 15401
= 169 15437
imp 15438 89
all 15439
imp 15440 89
imp 15441 8211
all 15442
all 15443
s 15409
* 15445 5
s 15446
= 9462 15447
imp 15448 89
all 15449
imp 15450 89
* 1 15447
+ 15452 9460
= 17 15453
imp 15454 89
all 15455
imp 15456 89
imp 15457 89
imp 15451 15458
imp 15459 89
imp 15460 89
imp 15444 15461
imp 15462 89
imp 15463 89
imp 232 15464
imp 15465 89
imp 15466 89
all 15467
imp 15468 89
imp 15469 89
all 15470
imp 15471 89
imp 15436 15472
spec 9519 133 9520
spec 15473 311 15474
= 9883 15411
imp 15476 89
all 15477
imp 15478 89
+ 15416 9881
= 17 15480
imp 15481 89
all 15482
imp 15483 89
imp 15484 89
imp 15479 15485
imp 15486 89
imp 15487 89
imp 15408 15488
imp 15489 89
imp 15490 89
imp 232 15491
imp 15492 89
imp 15493 89
all 15494
imp 15495 89
imp 15496 89
all 15497
imp 15498 89
imp 9354 15499
spec 15500 1 2540
mp 8264 15501 2540
mp 15400 15475 15502
subst 15242 984 15243 15363 15503
subst 15166 15167 148 15212 15504
intro 15505
mp 15035 2540 2540
intro 15507
intro 15508
mp 15037 2540 15509
intro 15510
dne 15511
mp 15035 15506 15512
intro 15513
mp 8264 2540 2540
intro 15515
intro 15516
mp 15037 2540 15517
intro 15518
dne 15519
mp 8264 15514 15520
intro 15521
mp 15038 15522 2540
mp 15130 2540 15523
intro 15524
gen 15525
mp 15040 15091 15526
intro 15527
dne 15528
intro 15529
gen 15530
intro 15531
gen 15532
mp 14906 15034 15533
intro 15534
gen 15535
gen 15536
gen 15537
mp 1411 14851 15538
intro 15539
imp 10753 1096
all 15541
all 15542
= 619 10758
imp 15544 89
all 15545
imp 15546 89
+ 10763 127
= 17 15548
imp 15549 89
all 15550
imp 15551 89
imp 15552 89
imp 15547 15553
imp 15554 89
imp 15555 89
imp 15543 15556
imp 15557 89
imp 15558 89
imp 232 15559
imp 15560 89
imp 15561 89
all 15562
imp 15563 89
imp 15564 89
all 15565
imp 15566 89
imp 15543 10772
imp 15568 89
imp 15569 89
imp 232 15570
imp 15571 89
imp 15572 89
all 15573
imp 15574 89
imp 15575 89
all 15576
imp 15577 89
imp 15578 104
imp 15567 15579
all 15580
all 15581
imp 1332 15582
all 15583
= 619 219
imp 15585 89
all 15586
imp 15587 89
+ 224 127
= 17 15589
imp 15590 89
all 15591
imp 15592 89
imp 15593 89
imp 15588 15594
imp 15595 89
imp 15596 89
imp 1931 15597
imp 15598 89
imp 15599 89
imp 232 15600
imp 15601 89
imp 15602 89
all 15603
imp 15604 89
imp 15605 89
all 15606
imp 15607 89
imp 1942 104
imp 15608 15609
all 15610
all 15611
ind 1332
imp 10441 1049
spec 1051 17 2540
spec 15614 1 15615
mp 1942 15616 2540
subst 1770 1 51 15617 7108
spec 15614 5 15615
mp 15608 15619 2540
subst 1165 51 1 15618 15620
intro 15621
intro 15622
gen 15623
gen 15624
mp 15612 15613 15625
= 17 15188
imp 15627 89
imp 11226 15628
imp 15629 89
imp 15630 89
all 15631
imp 7676 1350
all 15633
all 15634
imp 15635 10812
imp 15636 89
imp 15637 89
imp 232 15638
imp 15639 89
imp 15640 89
all 15641
imp 15642 89
imp 15643 89
all 15644
imp 15645 89
imp 9569 6630
imp 15647 89
imp 15648 89
imp 232 15649
imp 15650 89
imp 15651 89
all 15652
imp 15653 89
imp 15654 89
all 15655
imp 15656 89
imp 15657 15036
imp 15658 89
imp 15659 89
all 15660
imp 15661 89
imp 15646 15662
imp 10981 1065
imp 15664 89
imp 15665 89
imp 232 15666
imp 15667 89
imp 15668 89
all 15669
imp 15670 89
imp 15671 89
all 15672
imp 15673 89
imp 10922 15057
imp 15675 89
imp 15676 89
all 15677
imp 15678 89
imp 15674 15679
all 15680
spec 1137 112 2540
spec 15681 17 15682
spec 15663 5 15683
mp 15567 15684 2540
= 17 9280
imp 15686 89
imp 15657 15687
imp 15688 89
imp 15689 89
all 15690
= 619 7684
imp 15692 89
all 15693
imp 15694 89
+ 7689 127
= 17 15696
imp 15697 89
all 15698
imp 15699 89
imp 15700 89
imp 15695 15701
imp 15702 89
imp 15703 89
imp 15635 15704
imp 15705 89
imp 15706 89
imp 232 15707
imp 15708 89
imp 15709 89
all 15710
imp 15711 89
imp 15712 89
all 15713
imp 15714 89
imp 7759 2287
all 15716
all 15717
imp 15718 7779
imp 15719 89
imp 15720 89
imp 232 15721
imp 15722 89
imp 15723 89
all 15724
imp 15725 89
imp 15726 89
all 15727
imp 15728 89
imp 9603 7727
imp 15730 89
imp 15731 89
imp 232 15732
imp 15733 89
imp 15734 89
all 15735
imp 15736 89
imp 15737 89
all 15738
imp 15739 89
imp 15740 15057
imp 15741 89
imp 15742 89
all 15743
imp 15744 89
imp 15729 15745
spec 15087 112 15088
spec 15746 5 15747
mp 15715 15748 2540
* 17 569
= 15750 1
mp 15686 2540 2540
intro 15752
intro 15753
mp 15688 2540 15754
intro 15755
dne 15756
subst 942 17 9280 15757 3185
= 15750 15055
imp 9569 8767
imp 15760 89
imp 15761 89
imp 232 15762
imp 15763 89
imp 15764 89
all 15765
imp 15766 89
imp 15767 89
all 15768
imp 15769 89
= 1611 7385
imp 15771 89
all 15772
imp 15773 89
+ 7390 252
= 17 15775
imp 15776 89
all 15777
imp 15778 89
imp 15779 89
imp 15774 15780
imp 15781 89
imp 15782 89
imp 9603 15783
imp 15784 89
imp 15785 89
imp 232 15786
imp 15787 89
imp 15788 89
all 15789
imp 15790 89
imp 15791 89
all 15792
imp 15793 89
imp 15740 1165
imp 15794 15795
imp 9990 104
imp 9649 15797
all 15798
spec 15799 5 2540
spec 15796 1 15800
= 112 253
imp 15802 89
imp 15770 15803
mp 15770 2540 2540
intro 15805
intro 15806
mp 15804 2540 15807
intro 15808
dne 15809
mp 15770 15801 15810
mp 15657 2540 2540
intro 15812
intro 15813
mp 15688 2540 15814
intro 15815
dne 15816
mp 15657 15811 15817
refl 253
law 15819
subst 15759 5 1 15818 15820
subst 15751 9280 17 15758 15821
mp 15802 2540 2540
intro 15823
intro 15824
mp 15804 2540 15825
intro 15826
dne 15827
subst 2996 253 17 15822 15828
mp 5395 2540 15829
intro 15830
gen 15831
mp 15691 15749 15832
intro 15833
dne 15834
mp 37 2540 15835
intro 15836
gen 15837
mp 15632 15685 15838
intro 15839
dne 15840
intro 15841
intro 15842
gen 15843
gen 15844
intro 15845
gen 15846
mp 15584 15626 15847
gen 15848
mp 1334 15540 15849
intro 15850
imp 908 89
= 722 127
imp 15853 89
all 15854
imp 15855 89
imp 15856 1289
imp 15857 89
= 7266 252
imp 15859 89
all 15860
imp 15861 89
imp 15862 89
imp 7264 15863
imp 15864 89
imp 1147 15860
imp 15866 89
imp 5395 89
imp 104 15868
= 619 252
imp 15870 89
all 15871
imp 15872 89
+ 1158 112
= 15874 252
imp 15875 89
imp 15873 15876
imp 15877 89
= 1611 569
imp 15879 89
all 15880
imp 15881 89
+ 7412 127
= 15883 569
imp 15884 89
imp 15882 15885
imp 15886 89
imp 2996 89
imp 37 15888
imp 15889 89
imp 14668 15890
imp 15887 15891
= 1499 576
imp 15893 89
all 15894
imp 15895 89
+ 2930 252
= 15897 576
imp 15898 89
imp 15896 15899
imp 15900 89
= 14717 576
imp 15902 89
imp 1477 15903
imp 15904 89
imp 8163 89
imp 1164 15906
imp 15907 89
imp 15905 15908
imp 15901 15909
all 15910
= 722 747
imp 15912 89
all 15913
imp 15914 89
+ 2895 17
= 15916 747
imp 15917 89
imp 15915 15918
imp 15919 89
= 13896 747
imp 15921 89
imp 2760 15922
imp 15923 89
imp 11677 1166
imp 15925 89
imp 15924 15926
imp 15920 15927
all 15928
all 15929
= 722 780
imp 15931 89
all 15932
imp 15933 89
+ 9922 17
= 15935 780
imp 15936 89
imp 15934 15937
imp 15938 89
= 2785 780
imp 15940 89
imp 2783 15941
imp 15942 89
imp 15943 1168
imp 15939 15944
all 15945
all 15946
all 15947
= 1149 1438
imp 15949 89
imp 1147 15950
imp 15951 89
= 1159 1438
imp 15953 89
imp 1157 15954
imp 15955 89
imp 15956 1168
imp 15952 15957
all 15958
all 15959
all 15960
all 15961
spec 1175 252 2540
spec 15962 127 15963
spec 15948 5 15964
spec 15930 112 15965
spec 15911 1 15966
spec 15892 17 15967
mp 15878 15968 2540
mp 15867 15969 2540
mp 5395 2540 2540
intro 15971
intro 15972
mp 15869 15970 15973
intro 15974
dne 15975
intro 15976
mp 1147 2540 2540
mp 15859 15978 2540
intro 15979
mp 15867 15977 15980
mp 5395 2540 15981
intro 15982
gen 15983
mp 15861 2540 15984
intro 15985
dne 15986
intro 15987
mp 15862 2540 2540
intro 15989
intro 15990
mp 15864 2540 15991
intro 15992
dne 15993
mp 15862 15988 15994
intro 15995
mp 7264 2540 2540
intro 15997
intro 15998
mp 15864 2540 15999
intro 16000
dne 16001
mp 7264 15996 16002
intro 16003
imp 1209 11848
imp 417 15865
imp 16006 89
imp 16005 16007
mp 16006 2540 2540
intro 16009
intro 16010
mp 16008 2540 16011
intro 16012
dne 16013
mp 417 16014 5739
mp 15865 16004 16015
intro 16016
mp 15856 2540 2540
mp 1288 16018 2540
intro 16019
mp 15858 16017 16020
mp 37 2540 16021
intro 16022
gen 16023
mp 1290 2540 16024
intro 16025
dne 16026
intro 16027
mp 1291 2540 2540
intro 16029
intro 16030
mp 1293 2540 16031
intro 16032
dne 16033
mp 1291 16028 16034
intro 16035
mp 797 2540 2540
intro 16037
intro 16038
mp 1293 2540 16039
intro 16040
dne 16041
mp 797 16036 16042
intro 16043
mp 1295 2540 2540
intro 16045
intro 16046
mp 1297 2540 16047
intro 16048
dne 16049
= 0 17
imp 16051 89
= 2 112
imp 16053 89
all 16054
imp 16055 89
spec 5729 17 5730
spec 97 17 2540
mp 16056 16057 16058
subst 191 0 17 2540 5735
mp 908 2540 16060
intro 16061
mp 16052 16059 16062
mp 550 16050 16063
mp 1294 16044 16064
mp 104 2540 16065
intro 16066
mp 943 2540 2540
intro 16068
intro 16069
mp 954 2540 16070
intro 16071
dne 16072
mp 908 16073 2540
subst 1770 1 112 16074 7108
mp 1286 2540 2540
intro 16076
intro 16077
mp 1297 2540 16078
intro 16079
dne 16080
mp 908 16081 2540
subst 1165 112 1 16075 16082
mp 104 2540 16083
intro 16084
mp 15852 16067 16085
intro 16086
dne 16087
intro 16088
intro 16089
gen 16090
gen 16091
gen 16092
gen 16093
mp 1304 15851 16094
intro 16095
imp 955 89
all 16097
imp 909 2995
= 963 252
imp 16100 89
all 16101
imp 16102 89
imp 16103 89
imp 436 16104
imp 16105 89
imp 298 16106
imp 16107 89
imp 16099 16108
imp 16109 89
imp 16110 89
all 16111
imp 16112 89
spec 978 17 2540
spec 16113 5 16114
spec 917 1 2540
imp 1209 2995
= 7278 252
imp 16118 89
all 16119
imp 16120 89
imp 16121 89
imp 914 16122
imp 16123 89
imp 417 16124
imp 16125 89
imp 16117 16126
imp 16127 89
imp 16128 916
imp 1540 16129
= 7413 569
imp 16131 89
imp 6797 16132
imp 16133 89
imp 16134 89
all 16135
imp 16136 89
imp 2252 16137
imp 16138 89
imp 7411 16139
imp 16140 89
imp 1468 3231
+ 9728 5
= 16143 569
imp 16144 89
all 16145
imp 16146 89
imp 16147 89
imp 1157 16148
imp 16149 89
imp 2252 16150
imp 16151 89
imp 16142 16152
imp 16153 89
imp 16154 1160
imp 16141 16155
all 16156
spec 3275 17 3276
spec 16157 5 16158
spec 16130 1 16159
mp 926 16160 2540
mp 955 16161 2540
mp 895 16116 16162
intro 16163
mp 8942 2540 16164
intro 16165
gen 16166
mp 16098 16115 16167
intro 16168
dne 16169
intro 16170
gen 16171
gen 16172
gen 16173
mp 1284 16096 16174
intro 16175
* 618 17
+ 16177 1
= 16178 148
imp 16179 89
all 16180
imp 16181 89
= 1267 16177
imp 16183 89
all 16184
imp 16185 89
* 620 112
= 1375 16187
imp 16188 89
all 16189
imp 16190 89
+ 16187 1
= 16192 5
imp 16193 89
all 16194
imp 16195 89
= 1375 5
imp 16197 89
all 16198
imp 16199 89
imp 16196 16200
imp 16191 16201
= 15101 17
imp 16203 89
all 16204
imp 16205 89
= 15101 5
imp 16207 89
all 16208
imp 16209 89
imp 108 16210
imp 16206 16211
all 16212
s 148
spec 125 16214 2540
spec 16213 8569 16215
spec 16202 70 16216
+ 146 51
+ 16218 1
= 16219 16177
imp 16220 89
all 16221
imp 16222 89
= 1267 16218
imp 16224 89
all 16225
imp 16226 89
+ 1373 51
= 1375 16228
imp 16229 89
all 16230
imp 16231 89
+ 16228 1
= 16233 5
imp 16234 89
all 16235
imp 16236 89
imp 16237 16200
imp 16232 16238
+ 148 51
spec 16213 16240 16215
spec 16239 8569 16241
= 16214 16240
= 1266 1
imp 16244 16200
spec 110 16214 2540
spec 16245 16240 16246
+ 51 1943
= 1 16218
= 16218 1
+ 1943 51
* 17 127
+ 16252 1
+ 1 16252
= 16253 16254
spec 15 1943 2540
spec 16255 51 16256
= 16218 5160
spec 15189 5 15190
refl 16240
law 16260
subst 16258 148 1943 16259 16261
subst 16250 16251 16248 16257 16262
subst 16249 16240 16248 16263 16261
s 1943
+ 16252 51
= 1 16266
= 16266 1
+ 1943 0
s 16269
+ 16252 0
s 16271
= 16272 193
add0 1943
law 16274
refl 16270
law 16276
subst 16273 16269 1943 16275 16277
addS 1943 0
law 16279
subst 16268 16270 16265 16278 16280
refl 16251
law 16282
subst 16267 16251 16265 16281 16283
= 1266 193
refl 16214
law 16286
subst 16285 148 1943 16259 16287
subst 16244 16265 16251 16284 16288
subst 16244 16251 16248 16257 16289
subst 16244 16248 16240 16264 16290
mp 16243 16247 16291
mp 16227 16242 16292
+ 146 17
+ 16294 1
= 16295 16177
imp 16296 89
all 16297
imp 16298 89
= 16219 16294
imp 16300 89
all 16301
imp 16302 89
+ 1373 112
= 16233 16304
imp 16305 89
all 16306
imp 16307 89
+ 16304 1
= 16309 5
imp 16310 89
all 16311
imp 16312 89
imp 16313 16237
imp 16308 16314
+ 14676 51
+ 16316 1
= 16317 17
imp 16318 89
all 16319
imp 16320 89
= 16317 5
imp 16322 89
all 16323
imp 16324 89
imp 108 16325
imp 16321 16326
all 16327
+ 148 5
spec 125 16240 2540
spec 16328 16329 16330
spec 16315 8569 16331
= 147 146
imp 16333 89
all 16334
imp 16335 89
= 8961 1373
imp 16337 89
all 16338
imp 16339 89
+ 1373 5
= 16233 16341
imp 16342 89
all 16343
imp 16344 89
imp 302 16345
imp 16340 16346
+ 14676 1
= 16348 14676
imp 16349 89
all 16350
imp 16351 89
+ 14676 17
+ 16353 1
+ 14676 5
= 16354 16355
imp 16356 89
all 16357
imp 16358 89
imp 108 16359
imp 16352 16360
all 16361
+ 14679 1
= 16363 112
imp 16364 89
all 16365
imp 16366 89
+ 14679 17
+ 16368 1
= 16369 135
imp 16370 89
all 16371
imp 16372 89
imp 108 16373
imp 16367 16374
all 16375
all 16376
spec 144 148 2540
spec 16377 148 16378
spec 16362 51 16379
spec 16347 5 16380
spec 92 148 2540
mp 16336 16381 16382
mp 298 16383 2540
mp 16303 16332 16384
= 16329 8569
= 16294 1
imp 16387 16313
spec 110 16329 2540
spec 16388 8569 16389
+ 5 1943
= 1 16177
= 16177 1
* 5615 5
* 15307 17
= 16395 1
+ 218 148
+ 4731 146
= 16398 1
+ 5 148
+ 17 146
= 16401 25
refl 16400
law 16403
subst 16402 148 1943 16259 16404
+ 1 146
= 16398 16406
refl 16397
law 16408
subst 16407 218 5 4737 16409
subst 16399 16400 16391 16405 16410
* 15307 1
+ 55 7265
= 16412 16413
spec 4754 112 4755
spec 16414 5 16415
subst 16396 16397 16391 16411 16416
= 16177 4759
refl 8569
law 16419
subst 16418 356 5615 5650 16420
subst 16393 16394 16391 16417 16421
subst 16392 8569 16391 16422 16420
+ 1943 5
spec 16255 5 16256
= 16294 42
refl 16329
law 16427
subst 16426 148 1943 16259 16428
subst 16387 16424 16391 16425 16429
subst 16387 16391 8569 16423 16430
mp 16386 16390 16431
mp 16299 16385 16432
mp 16223 16293 16433
mp 16186 16217 16434
= 16192 1158
imp 16436 89
all 16437
imp 16438 89
imp 121 16439
imp 2575 16440
* 846 17
+ 16442 1
= 16443 7980
imp 16444 89
all 16445
imp 16446 89
imp 108 16447
imp 2583 16448
all 16449
* 2614 17
+ 16451 1
= 16452 148
imp 16453 89
all 16454
imp 16455 89
imp 108 16456
imp 9413 16457
all 16458
all 16459
spec 157 356 2540
spec 16460 17 16461
spec 16450 5 16462
spec 16441 1 16463
mp 983 16464 2540
mp 108 16465 2540
mp 16182 16435 16466
intro 16467
intro 16468
intro 16469
gen 16470
gen 16471
gen 16472
gen 16473
mp 1278 16176 16474
intro 16475
mp 1218 2540 2540
intro 16477
intro 16478
mp 1220 2540 16479
intro 16480
dne 16481
mp 417 16482 2540
= 1148 0
imp 16484 909
= 289 1239
imp 16486 89
all 16487
imp 16488 89
= 7 1478
imp 16490 89
all 16491
imp 16492 89
* 1239 17
+ 16494 1
= 16495 569
imp 16496 89
imp 16493 16497
imp 16498 89
imp 16499 89
all 16500
imp 16501 89
imp 16489 16502
imp 16503 89
imp 16485 16504
imp 16505 89
= 147 112
imp 16507 89
imp 1157 16508
imp 16509 89
imp 16510 89
all 16511
imp 16512 89
imp 417 16513
imp 16514 89
imp 1210 16515
mp 16514 2540 2540
intro 16517
intro 16518
mp 16516 2540 16519
intro 16520
dne 16521
mp 417 16522 2540
= 1239 0
imp 16524 908
= 289 1478
imp 16526 89
all 16527
imp 16528 89
= 7 2761
imp 16530 89
all 16531
imp 16532 89
* 1478 112
+ 16534 1
= 16535 576
imp 16536 89
imp 16533 16537
imp 16538 89
imp 16539 89
all 16540
imp 16541 89
imp 16529 16542
imp 16543 89
imp 16525 16544
imp 16545 89
+ 14716 17
s 16547
+ 16548 1
= 16549 1478
imp 16550 89
all 16551
imp 16552 89
+ 16494 16143
= 16554 569
imp 16555 89
imp 16553 16556
imp 16557 89
= 1478 0
imp 16559 1209
= 289 2761
imp 16561 89
all 16562
imp 16563 89
= 7 4666
imp 16565 89
all 16566
imp 16567 89
* 2761 127
+ 16569 1
= 16570 747
imp 16571 89
imp 16568 16572
imp 16573 89
imp 16574 89
all 16575
imp 16576 89
imp 16564 16577
imp 16578 89
imp 16560 16579
imp 16580 89
imp 16539 16581
* 2761 5
+ 16583 1
= 16584 747
imp 16585 89
imp 16568 16586
imp 16587 89
= 2761 0
imp 16589 909
= 289 4666
imp 16591 89
all 16592
imp 16593 89
= 7 4977
imp 16595 89
all 16596
imp 16597 89
* 4666 17
+ 16599 1
= 16600 780
imp 16601 89
imp 16598 16602
imp 16603 89
imp 16604 89
all 16605
imp 16606 89
imp 16594 16607
imp 16608 89
imp 16590 16609
imp 16610 89
imp 16588 16611
all 16612
imp 1581 5505
all 16614
all 16615
spec 930 569 2540
spec 16616 1239 16617
spec 16613 17 16618
spec 16582 16143 16619
* 569 6
+ 16621 1
= 16622 1478
imp 16623 89
all 16624
imp 16625 89
= 16549 16621
imp 16627 89
all 16628
imp 16629 89
* 576 17
+ 16631 112
s 16632
+ 16633 1
* 576 168
= 16634 16635
imp 16636 89
all 16637
imp 16638 89
+ 16635 1
= 16640 5
imp 16641 89
all 16642
imp 16643 89
= 16634 5
imp 16645 89
all 16646
imp 16647 89
imp 16644 16648
imp 16639 16649
+ 9922 127
s 16651
+ 16652 1
= 16653 17
imp 16654 89
all 16655
imp 16656 89
= 16653 5
imp 16658 89
all 16659
imp 16660 89
imp 108 16661
imp 16657 16662
all 16663
* 252 193
s 16143
spec 125 16666 2540
spec 16664 16665 16667
spec 16650 1239 16668
+ 14716 168
+ 16670 1
= 16671 16621
imp 16672 89
all 16673
imp 16674 89
= 16549 16670
imp 16676 89
all 16677
imp 16678 89
+ 16631 356
= 16634 16680
imp 16681 89
all 16682
imp 16683 89
+ 16680 1
= 16685 5
imp 16686 89
all 16687
imp 16688 89
imp 16689 16648
imp 16684 16690
+ 9728 6
spec 16664 16692 16667
spec 16691 16665 16693
= 16666 16692
= 16548 1
imp 16696 16648
spec 110 16666 2540
spec 16697 16692 16698
+ 9280 5
+ 51 16700
= 1 16670
= 16670 1
+ 9280 4750
+ 1006 289
+ 51 9263
= 16705 16706
+ 9268 8
+ 5 9273
= 16708 16709
all 16710
spec 34 9280 2540
spec 16711 51 16712
spec 16707 5 16713
+ 9280 6
+ 1006 168
= 16716 9263
= 168 1
= 25 42
spec 15 5 2540
spec 16719 51 16720
= 1 15279
= 15279 1
= 15286 193
add0 5
law 16725
refl 11362
law 16727
subst 16724 11361 5 16726 16728
addS 5 0
law 16730
subst 16723 11362 6 16729 16731
refl 5162
law 16733
subst 16722 5162 6 16732 16734
subst 16718 5162 4750 16721 16735
refl 16715
law 16737
subst 16717 6 4750 16736 16738
+ 1 168
= 16670 16740
* 569 1
= 16742 15055
spec 66 252 2540
spec 16743 1 16744
refl 16692
law 16746
subst 16741 9728 9280 16745 16747
subst 16703 16715 16704 16739 16748
subst 16703 16704 16701 16714 16749
subst 16702 16692 16701 16750 16747
+ 16700 51
+ 1006 17
+ 16753 51
= 16754 1
+ 9280 5162
+ 1006 15279
= 16757 9263
refl 16756
law 16759
subst 16758 5162 4750 16721 16760
+ 16753 1
+ 1006 25
= 16762 16763
+ 9268 5
+ 16765 1
= 16766 16708
all 16767
spec 23 9280 2540
spec 16768 5 16769
spec 16764 51 16770
subst 16755 16756 16704 16761 16771
subst 16755 16704 16701 16714 16772
s 16700
= 1 16754
+ 16700 0
s 16776
+ 16753 0
s 16778
= 16779 193
add0 16700
law 16781
refl 16777
law 16783
subst 16780 16776 16700 16782 16784
addS 16700 0
law 16786
subst 16755 16777 16774 16785 16787
refl 16752
law 16789
subst 16775 16752 16774 16788 16790
= 16548 193
= 16547 42
refl 16143
law 16794
subst 16793 9728 9280 16745 16795
refl 16666
law 16797
subst 16792 16143 16700 16796 16798
subst 16696 16774 16752 16791 16799
subst 16696 16752 16701 16773 16800
subst 16696 16701 16692 16751 16801
mp 16695 16699 16802
mp 16679 16694 16803
+ 14716 569
+ 16805 1
= 16806 16621
imp 16807 89
all 16808
imp 16809 89
= 16671 16805
imp 16811 89
all 16812
imp 16813 89
+ 16631 576
= 16685 16815
imp 16816 89
all 16817
imp 16818 89
+ 16815 1
= 16820 5
imp 16821 89
all 16822
imp 16823 89
imp 16824 16689
imp 16819 16825
+ 9922 618
+ 16827 1
= 16828 17
imp 16829 89
all 16830
imp 16831 89
= 16828 5
imp 16833 89
all 16834
imp 16835 89
imp 108 16836
imp 16832 16837
all 16838
+ 9728 252
spec 125 16692 2540
spec 16839 16840 16841
spec 16826 16665 16842
= 14717 14716
imp 16844 89
all 16845
imp 16846 89
+ 16631 1
= 16848 16631
imp 16849 89
all 16850
imp 16851 89
+ 16631 5
= 16685 16853
imp 16854 89
all 16855
imp 16856 89
imp 5351 16857
imp 16852 16858
+ 9922 1
= 16860 9922
imp 16861 89
all 16862
imp 16863 89
+ 15935 1
+ 9922 5
= 16865 16866
imp 16867 89
all 16868
imp 16869 89
imp 108 16870
imp 16864 16871
all 16872
* 780 127
+ 16874 1
= 16875 112
imp 16876 89
all 16877
imp 16878 89
+ 16874 17
+ 16880 1
= 16881 135
imp 16882 89
all 16883
imp 16884 89
imp 108 16885
imp 16879 16886
all 16887
all 16888
spec 144 9728 2540
spec 16889 9728 16890
spec 16873 6 16891
spec 16859 252 16892
spec 92 9728 2540
mp 16847 16893 16894
mp 740 16895 2540
mp 16814 16843 16896
= 16840 16665
= 16805 1
imp 16899 16824
spec 110 16840 2540
spec 16900 16665 16901
+ 9280 252
= 1 16621
= 16621 1
* 252 289
* 569 4750
= 16907 1
+ 252 9280
+ 1 569
= 8096 16910
spec 15 252 2540
spec 16911 9280 16912
+ 8065 9728
* 569 51
+ 16915 14716
= 16916 1
+ 252 9728
+ 569 14716
= 16919 8096
refl 16918
law 16921
subst 16920 9728 9280 16745 16922
+ 1 14716
= 16916 16924
spec 53 252 2540
refl 16914
law 16927
subst 16925 8065 252 16926 16928
subst 16917 16918 16909 16923 16929
* 569 289
+ 16915 16742
= 16931 16932
* 576 8
* 576 1
+ 13895 16935
= 16934 16936
all 16937
spec 74 252 2540
spec 16938 51 16939
spec 16933 1 16940
subst 16908 16914 16909 16930 16941
subst 16908 16909 16903 16913 16942
= 16621 16742
refl 16665
law 16945
subst 16944 193 289 11382 16946
subst 16905 16906 16903 16943 16947
subst 16904 16665 16903 16948 16946
= 16805 16910
refl 16840
law 16951
subst 16950 9728 9280 16745 16952
subst 16899 16903 16665 16949 16953
mp 16898 16902 16954
mp 16810 16897 16955
mp 16675 16804 16956
mp 16630 16669 16957
= 8096 569
imp 16959 89
all 16960
imp 16961 89
= 16640 13895
imp 16963 89
all 16964
imp 16965 89
imp 186 16966
imp 2942 16967
= 6812 2784
imp 16969 89
all 16970
imp 16971 89
imp 108 16972
imp 2947 16973
all 16974
= 2958 112
imp 16976 89
all 16977
imp 16978 89
= 2964 148
imp 16980 89
all 16981
imp 16982 89
imp 108 16983
imp 16979 16984
all 16985
all 16986
spec 157 252 2540
spec 16987 252 16988
spec 16975 193 16989
spec 16968 127 16990
spec 92 252 2540
mp 16962 16991 16992
mp 1157 16993 2540
mp 16626 16958 16994
mp 16553 2540 16995
+ 16534 16547
= 16997 1
* 252 147
+ 16999 5
* 569 16341
+ 17001 17
= 17002 1
+ 16742 17
= 17002 17004
refl 17000
law 17006
subst 17005 147 112 2540 17007
subst 17003 16341 569 2540 17008
* 127 252
* 17 17010
+ 5 17011
+ 9280 17012
= 1 17002
+ 9280 17011
+ 17015 5
* 252 569
* 112 17017
+ 1006 17018
+ 17019 17
= 17020 1
+ 17011 5
+ 9280 17022
+ 17018 17
+ 1006 17024
= 17025 9263
+ 17018 1
+ 1 17018
= 17027 17028
spec 15 17011 2540
spec 17029 5 17030
refl 17023
law 17032
subst 17026 17022 17012 17031 17033
+ 17019 1
+ 1006 17027
= 17035 17036
spec 16768 17011 16769
spec 17037 5 17038
subst 17021 17023 17013 17034 17039
= 17002 42
= 17001 1
* 252 16254
+ 5 854
* 569 17044
= 17045 1
* 252 16252
+ 9728 17047
* 569 854
+ 14716 17049
= 17050 1
+ 9280 17047
+ 1006 17049
= 17053 9263
= 17049 1
* 17 1239
* 112 1478
= 17057 311
spec 16743 127 16744
refl 17056
law 17060
subst 17058 1239 17010 17059 17061
* 10850 127
* 10879 1
* 112 16742
= 17064 17065
all 15198
spec 86 17 2540
spec 17067 252 17068
spec 17066 127 17069
* 7412 127
* 2930 252
= 17072 9280
spec 16743 17 16744
refl 17071
law 17075
subst 17073 7412 10850 17074 17076
= 1 17072
* 2930 1
* 569 311
= 17079 17080
* 13895 1
* 576 59
= 17082 17083
all 17084
spec 86 252 2540
spec 17085 17 17086
spec 17081 127 17087
subst 17078 17071 17047 17088 17076
subst 17055 17071 17063 17077 17089
subst 17055 17063 17056 17070 17090
subst 17055 17056 17011 17062 17091
refl 17052
law 17093
subst 17054 17047 17011 17092 17094
+ 1 17049
= 17050 17096
refl 17048
law 17098
subst 17097 9728 9280 16745 17099
subst 17051 17052 17015 17095 17100
* 569 8
+ 14716 16742
= 17102 17103
spec 16938 1 16939
spec 17104 16252 17105
subst 17046 17048 17015 17101 17106
= 17001 16742
= 16341 1
+ 854 1
+ 1 854
= 17110 17111
spec 15 16252 2540
spec 17112 1 17113
= 16341 13
= 9728 9280
spec 66 127 2540
spec 17116 17 17117
refl 147
law 17119
subst 17115 146 16252 17118 17120
subst 17109 16253 16254 17114 17121
refl 16999
law 17123
subst 17108 147 16254 17122 17124
subst 17042 17043 17015 17107 17125
subst 17041 16999 17015 17126 17007
subst 17003 17016 17013 17040 17127
subst 17014 17000 17013 17128 17007
+ 17011 16700
+ 17018 16753
= 17131 1
+ 17018 9263
= 17133 17036
* 569 576
* 127 17135
+ 17136 8
+ 17136 1
+ 5 17138
= 17137 17139
all 17140
spec 34 17011 2540
spec 17141 9280 17142
spec 17134 5 17143
subst 17132 17023 17013 17034 17144
+ 17011 16143
+ 17018 16547
= 17147 17027
refl 17146
law 17149
subst 17148 16143 16700 16796 17150
+ 1 16547
= 16997 17152
= 16534 1
* 17010 17
* 17017 112
= 17156 1
* 127 10850
* 252 10879
= 17159 1
* 16252 252
* 854 1
* 112 9728
= 17162 17163
spec 17067 127 17068
spec 17164 252 17165
* 146 252
* 1373 569
= 17168 15055
refl 17167
law 17170
subst 17169 146 16252 17118 17171
= 1 17168
* 1373 1
* 252 311
= 17174 17175
* 14716 1
* 569 59
= 17177 17178
all 17179
spec 86 127 2540
spec 17180 17 17181
spec 17176 252 17182
subst 17173 17167 17158 17183 17171
subst 17160 17167 17161 17172 17184
subst 17160 17161 17011 17166 17185
* 127 7412
* 252 2930
= 17188 9728
refl 17187
law 17190
subst 17189 7412 10850 17074 17191
* 17017 1
* 252 16742
= 17193 17194
spec 17180 252 17181
spec 17195 17 17196
subst 17157 17187 17158 17192 17197
subst 17157 17158 17011 17186 17198
= 16534 1127
refl 16494
law 17201
subst 17200 1239 17010 17059 17202
subst 17154 17155 17011 17199 17203
refl 16554
law 17205
subst 17153 16494 17011 17204 17206
subst 16998 17146 17130 17151 17207
subst 16998 17130 17013 17145 17208
subst 16998 17013 17000 17129 17209
subst 16998 17000 569 17009 17210
mp 16555 16996 17211
intro 17212
mp 16558 16620 17213
intro 17214
mp 16507 2540 2540
intro 17216
intro 17217
mp 16509 2540 17218
intro 17219
dne 17220
mp 16507 17215 17221
intro 17222
mp 1157 2540 2540
intro 17224
intro 17225
mp 16509 2540 17226
intro 17227
dne 17228
mp 1157 17223 17229
intro 17230
mp 16510 17231 2540
mp 16546 2540 17232
intro 17233
gen 17234
mp 16512 16523 17235
intro 17236
dne 17237
intro 17238
mp 1211 2540 2540
intro 17240
intro 17241
mp 1213 2540 17242
intro 17243
dne 17244
mp 1211 17239 17245
intro 17246
mp 1213 2540 17226
intro 17248
dne 17249
mp 1157 17247 17250
intro 17251
mp 1214 17252 2540
mp 16506 2540 17253
intro 17254
gen 17255
mp 1216 16483 17256
intro 17257
dne 17258
intro 17259
intro 17260
intro 17261
intro 17262
gen 17263
gen 17264
gen 17265
gen 17266
gen 17267
mp 1265 16476 17268
intro 17269
mp 923 2540 2540
intro 17271
intro 17272
mp 925 2540 17273
intro 17274
dne 17275
mp 550 17276 16063
mp 417 16482 5739
imp 5395 187
+ 1148 5
= 17280 252
imp 17281 89
imp 568 17282
imp 17283 89
= 722 569
imp 17285 89
all 17286
imp 17287 89
+ 1239 17
= 17289 569
imp 17290 89
imp 17288 17291
imp 17292 89
= 8961 569
imp 17294 89
imp 6797 17295
imp 17296 89
imp 5415 1166
imp 17298 89
imp 17297 17299
imp 17293 17300
= 619 576
imp 17302 89
all 17303
imp 17304 89
+ 1478 112
= 17306 576
imp 17307 89
imp 17305 17308
imp 17309 89
= 252 5
imp 1788 89
imp 17311 17312
imp 17313 89
imp 15905 17314
imp 17310 17315
all 17316
+ 2761 17
= 17318 747
imp 17319 89
imp 15915 17320
imp 17321 89
imp 11782 1166
imp 17323 89
imp 15924 17324
imp 17322 17325
all 17326
all 17327
spec 15948 112 15964
spec 17328 5 17329
spec 17317 17 17330
spec 17301 1 17331
mp 17284 17332 2540
mp 1214 17333 2540
mp 17279 17334 15973
intro 17335
dne 17336
intro 17337
mp 1211 17338 17245
intro 17339
mp 1157 17340 17250
intro 17341
mp 1214 17342 2540
mp 5395 2540 17343
intro 17344
gen 17345
mp 1216 17278 17346
intro 17347
dne 17348
intro 17349
mp 916 2540 2540
intro 17351
intro 17352
mp 918 2540 17353
intro 17354
dne 17355
mp 916 17350 17356
intro 17357
mp 914 2540 2540
intro 17359
intro 17360
mp 918 2540 17361
intro 17362
dne 17363
mp 914 17358 17364
intro 17365
mp 919 17366 2540
mp 37 2540 17367
intro 17368
gen 17369
mp 921 17277 17370
intro 17371
dne 17372
mp 104 2540 17373
intro 17374
mp 1190 2540 2540
intro 17376
intro 17377
mp 1201 2540 17378
intro 17379
dne 17380
mp 908 17381 2540
subst 1770 1 0 17382 7108
mp 910 2540 2540
intro 17384
intro 17385
mp 925 2540 17386
intro 17387
dne 17388
mp 908 17389 2540
subst 1165 0 1 17383 17390
mp 104 2540 17391
intro 17392
mp 15852 17375 17393
intro 17394
dne 17395
intro 17396
intro 17397
gen 17398
gen 17399
gen 17400
gen 17401
mp 1208 17270 17402
intro 17403
imp 16128 919
imp 1540 17405
imp 417 17406
imp 16154 1163
imp 16141 17408
imp 2252 17409
all 17410
imp 3271 2559
imp 3258 17412
imp 550 17413
all 17414
all 17415
spec 1182 112 2540
spec 17416 17 17417
spec 17411 5 17418
spec 17407 1 17419
mp 550 17420 16063
mp 926 17421 2540
mp 955 17422 2540
mp 895 2540 2540
intro 17424
intro 17425
mp 897 17423 17426
intro 17427
dne 17428
mp 895 2540 17429
intro 17430
= 502 1
spec 3 1 2540
= 502 13
= 406 1
* 0 5
spec 49 5 2540
= 406 4759
refl 69
law 17439
subst 17438 17 0 2540 17440
subst 17435 17436 0 17437 17441
refl 894
law 17443
subst 17434 69 0 17442 17444
subst 17432 2 1 17433 17445
subst 17432 1 112 16074 17446
mp 895 2540 17447
intro 17448
mp 15852 17431 17449
intro 17450
dne 17451
intro 17452
intro 17453
gen 17454
gen 17455
gen 17456
gen 17457
mp 1189 17404 17458
intro 17459
mp 550 17276 2540
= 502 127
imp 17462 89
imp 7264 17463
imp 17464 89
= 6798 569
imp 17466 89
imp 6797 17467
imp 17468 89
imp 6739 89
imp 1788 17470
imp 14668 15926
imp 17293 17472
spec 17317 1 17330
spec 17473 17 17474
mp 17284 17475 2540
mp 15867 17476 2540
mp 6739 2540 2540
intro 17478
intro 17479
mp 17471 17477 17480
intro 17481
dne 17482
subst 17469 5 17 17483 2540
intro 17484
mp 15867 17485 15980
mp 1153 2540 17486
intro 17487
gen 17488
mp 15861 2540 17489
intro 17490
dne 17491
intro 17492
mp 15862 17493 15994
intro 17494
mp 7264 17495 16002
intro 17496
mp 417 16014 2540
mp 15865 17497 17498
intro 17499
mp 916 17500 17356
intro 17501
mp 914 17502 17364
intro 17503
mp 919 17504 2540
mp 17465 2540 17505
intro 17506
gen 17507
mp 921 17461 17508
intro 17509
dne 17510
intro 17511
intro 17512
intro 17513
gen 17514
gen 17515
gen 17516
gen 17517
mp 1183 17460 17518
intro 17519
= 252 193
imp 17521 89
all 17522
spec 395 127 2540
= 289 618
imp 17525 89
all 17526
imp 17527 89
imp 2347 302
imp 17528 17529
spec 8876 168 8877
spec 17530 127 17531
imp 97 293
spec 175 0 2540
spec 17533 17 17534
mp 16056 17535 16058
mp 10668 17532 17536
intro 15978
intro 17538
mp 1152 2540 17539
intro 17540
dne 17541
mp 1147 17537 17542
mp 2252 17524 17543
= 127 17
imp 1164 89
imp 17545 17546
imp 17547 89
= 619 6
imp 17549 89
all 17550
imp 17551 89
* 193 127
+ 17553 112
= 17554 569
imp 17555 89
imp 17552 17556
imp 17557 89
* 193 17
+ 17559 5
= 17560 569
imp 17561 89
imp 173 17562
imp 17563 89
= 2266 112
imp 17565 89
all 17566
imp 17567 89
imp 7436 8163
imp 8100 17569
spec 214 127 2540
spec 17570 17 17571
= 722 168
imp 17573 89
all 17574
imp 17575 89
* 6 112
+ 17577 17
= 17578 576
+ 58 127
= 17580 576
imp 17581 421
imp 17579 17582
imp 17576 17583
= 619 356
imp 17585 89
all 17586
imp 17587 89
* 168 5
+ 17589 112
= 17590 747
* 168 1
+ 17592 252
= 17593 747
imp 17594 204
imp 17591 17595
imp 17588 17596
all 17597
= 1611 618
imp 17599 89
all 17600
imp 17601 89
+ 8569 127
= 17603 780
= 644 780
imp 17605 204
imp 17604 17606
imp 17602 17607
all 17608
all 17609
= 626 1438
= 629 1438
imp 17612 204
imp 17611 17613
imp 624 17614
all 17615
all 17616
all 17617
= 626 1491
= 629 1491
imp 17620 204
imp 17619 17621
imp 624 17622
all 17623
all 17624
all 17625
all 17626
spec 638 569 2540
spec 17627 1 17628
spec 17618 5 17629
spec 17610 112 17630
spec 17598 17 17631
spec 17584 127 17632
mp 173 17633 2540
mp 17561 17634 2540
mp 17555 17635 2540
mp 17568 17572 17636
= 1611 168
imp 17638 89
all 17639
imp 17640 89
* 6 252
+ 17642 127
= 17643 576
+ 58 17
= 17645 576
imp 17646 7436
imp 17644 17647
imp 17641 17648
= 1499 356
imp 17650 89
all 17651
imp 17652 89
+ 17589 252
= 17654 747
+ 17592 112
= 17656 747
imp 17657 204
imp 17655 17658
imp 17653 17659
all 17660
= 2615 618
imp 17662 89
all 17663
imp 17664 89
+ 8569 569
= 17666 780
imp 17667 17606
imp 17665 17668
all 17669
all 17670
spec 17618 112 17629
spec 17671 5 17672
spec 17661 127 17673
spec 17649 17 17674
mp 17552 17675 2540
mp 17555 17676 2540
mp 17561 17677 2540
mp 8048 17637 17678
mp 17545 2540 17679
+ 17553 5
= 17554 17681
= 5619 42
imp 17683 17545
= 15259 13
imp 17685 17311
all 17686
spec 46 112 2540
spec 17687 5 17688
spec 17684 17553 17689
= 17643 1
= 17578 17645
subst 3231 127 17 17679 4719
refl 17560
law 17694
subst 17692 17 127 17693 17695
= 1 17578
subst 17697 17560 569 2540 17695
subst 11818 17560 17681 17696 17698
subst 17691 569 17681 17699 2540
mp 17682 17690 17700
mp 1164 17680 17701
intro 17702
intro 17703
mp 17561 2540 2540
intro 17705
intro 17706
mp 17563 2540 17707
intro 17708
dne 17709
mp 17561 17704 17710
intro 17711
mp 173 2540 2540
intro 17713
intro 17714
mp 17563 2540 17715
intro 17716
dne 17717
mp 173 17712 17718
intro 17719
+ 1127 17
= 17721 576
imp 17722 89
imp 5351 17723
imp 17724 89
subst 17725 252 193 2540 2540
mp 17564 17720 17726
intro 17727
mp 17555 2540 2540
intro 17729
intro 17730
mp 17557 2540 17731
intro 17732
dne 17733
mp 17555 17728 17734
intro 17735
mp 17552 2540 2540
intro 17737
intro 17738
mp 17557 2540 17739
intro 17740
dne 17741
mp 17552 17736 17742
intro 17743
+ 9280 127
= 17745 576
imp 17746 89
imp 5565 17747
imp 17748 89
subst 17749 252 193 2540 2540
mp 17558 17744 17750
mp 17548 2540 17751
intro 17752
gen 17753
mp 17523 17544 17754
intro 17755
dne 17756
intro 17757
intro 17758
gen 17759
gen 17760
gen 17761
gen 17762
gen 17763
gen 17764
mp 1176 17520 17765
intro 17766
imp 1076 302
all 17768
imp 1140 17769
all 17770
imp 1048 302
all 17772
ind 1140
imp 1942 1049
spec 1051 5 2540
spec 17775 1 17776
mp 1048 17777 2540
subst 1770 1 51 17778 7108
subst 302 51 1 17779 10295
intro 17780
gen 17781
mp 17773 17774 17782
= 5 15188
imp 17784 89
imp 11226 17785
imp 17786 89
imp 17787 89
all 17788
imp 17789 89
imp 15578 17790
imp 15040 89
imp 14865 17792
all 17793
spec 1137 17 2540
spec 17794 5 17795
spec 17791 1 17796
mp 1076 17797 2540
mp 1128 2540 2540
intro 17799
intro 17800
mp 1130 2540 17801
intro 17802
dne 17803
subst 961 5 1127 17804 6501
spec 309 1 2540
spec 308 112 17806
imp 11226 302
spec 17808 1 2540
mp 1126 2540 2540
intro 17810
intro 17811
mp 1130 2540 17812
intro 17813
dne 17814
mp 1126 17809 17815
mp 302 17807 17816
mp 417 17817 2540
subst 302 1127 5 17805 17818
mp 298 2540 17819
intro 17820
gen 17821
mp 1133 17798 17822
intro 17823
dne 17824
intro 17825
gen 17826
intro 17827
gen 17828
mp 17771 17783 17829
intro 17830
gen 17831
mp 1143 17767 17832
intro 17833
imp 15632 89
= 112 9280
imp 17836 89
imp 15657 17837
imp 17838 89
imp 17839 89
all 17840
imp 17841 89
* 620 17
s 17843
= 7 17844
imp 17845 89
all 17846
imp 17847 89
* 1 17844
+ 17849 5
= 112 17850
imp 17851 89
all 17852
imp 17853 89
imp 17854 89
imp 17848 17855
imp 17856 89
imp 17857 89
all 17858
= 252 244
imp 17860 89
all 17861
imp 17862 89
imp 17863 89
imp 242 17864
imp 17865 89
imp 17866 89
all 17867
imp 17868 89
all 17869
spec 393 5 2540
spec 17870 1 17871
spec 391 112 17872
= 127 15055
imp 17874 89
imp 15740 17875
imp 17876 89
imp 17877 89
all 17878
imp 17879 89
spec 17878 1 2540
= 127 225
imp 17882 89
all 17883
imp 17884 89
imp 17885 89
imp 223 17886
imp 17887 89
= 569 244
imp 17889 89
all 17890
imp 17891 89
imp 17892 89
imp 242 17893
imp 17894 89
= 569 1342
imp 17896 89
all 17897
imp 17898 89
imp 17899 89
imp 1341 17900
imp 17901 89
imp 17895 17902
imp 1607 17903
all 17904
all 17905
= 169 1613
imp 17907 89
all 17908
imp 17909 89
+ 1618 17
= 127 17911
imp 17912 89
all 17913
imp 17914 89
imp 17915 89
imp 17910 17916
imp 17917 89
imp 17918 89
imp 17906 17919
imp 17920 89
imp 17921 89
imp 17888 17922
imp 17923 89
imp 17924 89
all 17925
imp 17926 89
spec 15655 17 2540
= 217 5696
imp 17929 89
all 17930
imp 17931 89
* 1 5696
+ 17933 51
= 112 17934
imp 17935 89
all 17936
imp 17937 89
imp 17938 89
imp 17932 17939
imp 17940 89
* 256 127
s 17942
= 1083 17943
imp 17944 89
all 17945
imp 17946 89
* 1 17943
+ 17948 1081
= 252 17949
imp 17950 89
all 17951
imp 17952 89
imp 17953 89
imp 17947 17954
imp 17955 89
imp 804 17956
imp 1080 17957
all 17958
all 17959
imp 17960 17858
imp 17961 89
imp 17962 89
imp 17941 17963
imp 17964 89
spec 17925 5 2540
mp 17941 2540 2540
= 722 1436
imp 17968 89
all 17969
imp 17970 89
= 7 441
imp 17972 89
all 17973
imp 17974 89
* 1 441
+ 17976 5
= 569 17977
imp 17978 89
all 17979
imp 17980 89
imp 17981 89
imp 17975 17982
imp 17983 89
* 2118 252
s 17985
= 1337 17986
imp 17987 89
all 17988
imp 17989 89
* 1 17986
+ 17991 1335
= 569 17992
imp 17993 89
all 17994
imp 17995 89
imp 17996 89
imp 17990 17997
imp 17998 89
imp 17984 17999
imp 17971 18000
* 256 569
s 18002
= 2274 18003
imp 18004 89
all 18005
imp 18006 89
* 1 18003
+ 18008 2272
= 576 18009
imp 18010 89
all 18011
imp 18012 89
imp 18013 89
imp 18007 18014
imp 18015 89
imp 585 18016
imp 7759 18017
all 18018
spec 18019 5 2540
spec 18001 1 18020
= 2938 2614
imp 18022 89
all 18023
imp 18024 89
= 2943 5
imp 18026 89
all 18027
imp 18028 89
imp 18029 5351
imp 15915 18030
= 619 17
imp 18032 89
all 18033
imp 18034 89
imp 108 2347
imp 18035 18036
all 18037
spec 125 6 2540
spec 18038 569 18039
spec 18031 846 18040
mp 1080 18041 2540
spec 102 569 2540
mp 18025 18042 18043
mp 10753 18021 18044
mp 804 18045 2540
intro 18046
intro 18047
gen 18048
gen 18049
mp 17960 2540 18050
mp 17857 18051 2540
intro 18052
mp 17962 17967 18053
intro 18054
mp 17965 17966 18055
intro 18056
mp 17927 17928 18057
intro 18058
mp 15657 2540 18059
* 10717 17
s 18061
= 1008 18062
imp 18063 89
all 18064
imp 18065 89
* 1 18062
+ 18067 1006
= 112 18068
imp 18069 89
all 18070
imp 18071 89
imp 18072 89
imp 18066 18073
imp 18074 89
= 619 18062
imp 18076 89
all 18077
imp 18078 89
+ 18067 127
= 112 18080
imp 18081 89
all 18082
imp 18083 89
imp 18084 89
imp 18079 18085
imp 18086 89
* 7682 112
s 18088
= 1611 18089
imp 18090 89
all 18091
imp 18092 89
* 1 18089
+ 18094 252
= 127 18095
imp 18096 89
all 18097
imp 18098 89
imp 18099 89
imp 18093 18100
imp 18101 89
= 7 18089
imp 18103 89
all 18104
imp 18105 89
+ 18094 5
= 127 18107
imp 18108 89
all 18109
imp 18110 89
imp 18111 89
imp 18106 18112
imp 18113 89
imp 18114 2996
imp 18102 18115
* 7763 127
s 18117
= 169 18118
imp 18119 89
all 18120
imp 18121 89
* 1 18118
+ 18123 17
= 252 18124
imp 18125 89
all 18126
imp 18127 89
imp 18128 89
imp 18122 18129
imp 18130 89
= 7 18118
imp 18132 89
all 18133
imp 18134 89
+ 18123 5
= 252 18136
imp 18137 89
all 18138
imp 18139 89
imp 18140 89
imp 18135 18141
imp 18142 89
imp 18143 104
imp 18131 18144
all 18145
= 169 441
imp 18147 89
all 18148
imp 18149 89
+ 17976 17
= 569 18151
imp 18152 89
all 18153
imp 18154 89
imp 18155 89
imp 18150 18156
imp 18157 89
imp 17984 104
imp 18158 18159
all 18160
all 18161
= 576 519
imp 18163 89
all 18164
imp 18165 89
imp 18166 89
imp 517 18167
imp 18168 89
= 576 674
imp 18170 89
all 18171
imp 18172 89
imp 18173 89
imp 673 18174
imp 18175 89
imp 18176 104
imp 18169 18177
all 18178
all 18179
all 18180
spec 687 17 2540
spec 18181 5 18182
spec 18162 618 18183
spec 18146 112 18184
spec 18116 9280 18185
mp 18087 18186 2540
= 1499 846
imp 18188 89
all 18189
imp 18190 89
* 846 112
s 18192
= 7 18193
imp 18194 89
all 18195
imp 18196 89
* 1 18193
+ 18198 5
= 127 18199
imp 18200 89
all 18201
imp 18202 89
imp 18203 89
imp 18197 18204
imp 18205 89
= 817 18089
imp 18207 89
all 18208
imp 18209 89
+ 18094 815
= 127 18211
imp 18212 89
all 18213
imp 18214 89
imp 18215 89
imp 18210 18216
imp 18217 89
imp 18206 18218
imp 18191 18219
imp 10753 17957
all 18221
spec 18222 127 2540
spec 18220 1 18223
spec 92 618 2540
mp 7755 18224 18225
mp 17857 18226 2540
mp 18075 18187 18227
mp 17836 18060 18228
intro 18229
mp 17839 17881 18230
intro 18231
mp 17880 2540 18232
intro 18233
gen 18234
mp 17859 17873 18235
intro 18236
dne 18237
intro 18238
mp 1064 2540 2540
intro 18240
intro 18241
mp 1066 2540 18242
intro 18243
dne 18244
mp 1064 18239 18245
intro 18246
mp 853 2540 2540
intro 18248
intro 18249
mp 1066 2540 18250
intro 18251
dne 18252
mp 853 18247 18253
intro 18254
mp 1067 2540 2540
intro 18256
intro 18257
mp 1069 2540 18258
intro 18259
dne 18260
mp 1067 18255 18261
intro 18262
mp 232 2540 2540
intro 18264
intro 18265
mp 1069 2540 18266
intro 18267
dne 18268
mp 232 18263 18269
intro 18270
mp 1070 18271 2540
mp 17842 2540 18272
intro 18273
gen 18274
mp 1072 2540 18275
intro 18276
dne 18277
mp 17835 2540 18278
intro 18279
gen 18280
mp 1075 2540 18281
intro 18282
dne 18283
intro 18284
gen 18285
gen 18286
gen 18287
mp 1138 17834 18288
intro 18289
= 17 51
= 619 5696
imp 18292 89
all 18293
imp 18294 89
+ 17933 127
= 112 18296
imp 18297 89
all 18298
imp 18299 89
imp 18300 89
imp 18295 18301
imp 18302 89
= 7 5696
imp 18304 89
all 18305
imp 18306 89
+ 17933 5
= 112 18308
imp 18309 89
all 18310
imp 18311 89
imp 18312 89
imp 18307 18313
imp 18314 89
imp 18315 1788
imp 18303 18316
= 169 5607
imp 18318 89
all 18319
imp 18320 89
* 1 5607
+ 18322 17
= 127 18323
imp 18324 89
all 18325
imp 18326 89
imp 18327 89
imp 18321 18328
imp 18329 89
= 7 5607
imp 18331 89
all 18332
imp 18333 89
+ 18322 5
= 127 18335
imp 18336 89
all 18337
imp 18338 89
imp 18339 89
imp 18334 18340
imp 18341 89
imp 18342 104
imp 18330 18343
all 18344
= 569 519
imp 18346 89
all 18347
imp 18348 89
imp 18349 89
imp 517 18350
imp 18351 89
= 569 674
imp 18353 89
all 18354
imp 18355 89
imp 18356 89
imp 673 18357
imp 18358 89
imp 18359 104
imp 18352 18360
all 18361
all 18362
all 18363
spec 687 5 2540
spec 18364 1 18365
spec 685 0 18366
spec 18345 17 18367
spec 18317 51 18368
mp 1036 18369 2540
mp 232 18370 2540
intro 18371
mp 1036 2540 2540
intro 18373
intro 18374
mp 1038 2540 18375
intro 18376
dne 18377
mp 1036 18372 18378
intro 18379
mp 1024 2540 2540
intro 18381
intro 18382
mp 1038 2540 18383
intro 18384
dne 18385
mp 1024 18380 18386
intro 18387
mp 1039 2540 2540
intro 18389
intro 18390
mp 1041 2540 18391
intro 18392
dne 18393
mp 1039 18388 18394
intro 18395
mp 1041 2540 18266
intro 18397
dne 18398
mp 232 18396 18399
intro 18400
mp 1042 18401 2540
mp 18291 2540 18402
intro 18403
gen 18404
mp 1044 2540 18405
intro 18406
dne 18407
mp 10210 2540 18408
intro 18409
gen 18410
mp 1047 2540 18411
intro 18412
dne 18413
intro 18414
gen 18415
gen 18416
mp 1052 18290 18417
intro 18418
mp 933 2540 2540
intro 18420
intro 18421
mp 935 2540 18422
intro 18423
dne 18424
mp 298 18425 2540
+ 5 406
s 18427
+ 18428 1
= 18429 9049
imp 18430 89
all 18431
imp 18432 89
= 619 18428
imp 18434 89
all 18435
imp 18436 89
+ 17 1148
s 18438
= 1611 18439
imp 18440 89
all 18441
imp 18442 89
+ 18439 1
= 18444 5
imp 18445 89
all 18446
imp 18447 89
imp 18448 5565
imp 18443 18449
+ 1 69
s 18451
spec 5578 18452 5579
spec 18450 996 18453
= 356 18452
spec 5612 18452 5613
= 618 193
+ 1 2161
= 1 18427
= 18427 8
spec 11439 5 11440
refl 18451
law 18462
subst 18460 69 2161 18461 18463
subst 18459 18451 18458 18464 18463
+ 2161 1
+ 1 14230
= 14231 18467
spec 15 2161 2540
spec 18468 1 18469
subst 17434 69 2161 18461 17444
subst 17432 18466 18458 18470 18471
subst 17432 18458 18451 18465 18472
= 1 502
subst 18474 894 112 2540 17444
subst 2996 894 18451 18473 18475
refl 356
law 18477
subst 18457 112 18451 18476 18478
mp 18455 18456 18479
mp 18437 18454 18480
+ 112 406
+ 18482 1
= 18483 9049
imp 18484 89
all 18485
imp 18486 89
= 18429 18482
imp 18488 89
all 18489
imp 18490 89
+ 127 1148
= 18444 18492
imp 18493 89
all 18494
imp 18495 89
+ 18492 1
= 18497 5
imp 18498 89
all 18499
imp 18500 89
imp 18501 18448
imp 18496 18502
+ 112 1239
s 18504
+ 18505 1
= 18506 17
imp 18507 89
all 18508
imp 18509 89
= 18506 5
imp 18511 89
all 18512
imp 18513 89
imp 108 18514
imp 18510 18515
all 18516
+ 17 69
spec 125 18452 2540
spec 18517 18518 18519
spec 18503 996 18520
= 915 406
imp 18522 89
all 18523
imp 18524 89
= 18444 15330
imp 18526 89
all 18527
imp 18528 89
imp 8954 18529
imp 7264 18530
+ 112 17
s 18532
+ 18533 1
= 18534 532
imp 18535 89
all 18536
imp 18537 89
imp 108 18538
imp 1147 18539
all 18540
spec 994 1 2540
spec 993 17 18542
spec 18541 69 18543
spec 18531 69 18544
mp 480 18545 2540
spec 92 69 2540
mp 18525 18546 18547
mp 18491 18521 18548
= 18518 996
= 18482 1
imp 18551 18501
spec 110 18518 2540
spec 18552 996 18553
+ 2161 17
= 1 9049
= 9049 1
* 17 4750
* 112 15252
= 18559 1
+ 17 2161
spec 15281 2161 15282
+ 7611 69
+ 7613 406
= 18564 1
= 18482 113
refl 18518
law 18567
subst 18566 69 2161 18461 18568
+ 1 406
= 18564 18570
refl 18563
law 18572
subst 18571 7611 17 7619 18573
subst 18565 18518 18561 18569 18574
spec 7631 5 7637
subst 18560 18563 18561 18575 18576
subst 18560 18561 18555 18562 18577
= 9049 311
refl 996
law 18580
subst 18579 6 4750 16736 18581
subst 18557 18558 18555 18578 18582
subst 18556 996 18555 18583 18581
subst 18551 18561 18555 18562 18569
subst 18551 18555 996 18584 18585
mp 18550 18554 18586
mp 18487 18549 18587
mp 18433 18481 18588
intro 18589
mp 897 2540 17426
intro 18591
dne 18592
mp 895 18590 18593
intro 18594
mp 480 2540 2540
intro 18596
intro 18597
mp 897 2540 18598
intro 18599
dne 18600
mp 480 18595 18601
intro 18602
mp 898 18603 2540
mp 9058 2540 18604
intro 18605
gen 18606
mp 900 18426 18607
intro 18608
dne 18609
intro 18610
intro 18611
gen 18612
gen 18613
gen 18614
mp 1005 18419 18615
intro 18616
+ 618 17
+ 18618 1
= 18619 135
imp 18620 89
all 18621
imp 18622 89
= 985 18618
imp 18624 89
all 18625
imp 18626 89
+ 15245 1
+ 620 112
= 18628 18629
imp 18630 89
all 18631
imp 18632 89
+ 18629 1
= 18634 5
imp 18635 89
all 18636
imp 18637 89
= 18628 5
imp 18639 89
all 18640
imp 18641 89
imp 18638 18642
imp 18633 18643
+ 1377 1
= 18645 17
imp 18646 89
all 18647
imp 18648 89
= 18645 5
imp 18650 89
all 18651
imp 18652 89
imp 108 18653
imp 18649 18654
all 18655
+ 356 5
s 135
spec 125 18658 2540
spec 18656 18657 18659
spec 18644 25 18660
= 18658 18657
= 984 1
imp 18663 18642
spec 110 18658 2540
spec 18664 18657 18665
= 1 18618
s 128
= 619 18668
spec 11 112 2540
spec 18669 5 18670
refl 18657
law 18672
subst 18667 18657 18658 18671 18673
mp 18662 18666 18674
mp 18627 18661 18675
= 18634 15330
imp 18677 89
all 18678
imp 18679 89
imp 121 18680
imp 2575 18681
+ 846 17
+ 18683 1
= 18684 532
imp 18685 89
all 18686
imp 18687 89
imp 108 18688
imp 2583 18689
all 18690
+ 2614 17
+ 18692 1
= 18693 135
imp 18694 89
all 18695
imp 18696 89
imp 108 18697
imp 9413 18698
all 18699
all 18700
spec 144 356 2540
spec 18701 17 18702
spec 18691 5 18703
spec 18682 1 18704
mp 983 18705 2540
mp 108 18706 2540
mp 18623 18676 18707
intro 18708
intro 18709
gen 18710
gen 18711
gen 18712
gen 18713
mp 995 18617 18714
intro 18715
imp 5385 89
all 18717
imp 18718 89
imp 302 18719
spec 906 5 2540
spec 18720 1 18721
mp 302 18722 10162
imp 16098 89
imp 16128 89
all 18725
imp 18726 89
spec 18725 1 2540
imp 919 16128
imp 1163 16154
all 18730
imp 2559 3271
all 18732
all 18733
spec 959 112 2540
spec 18734 17 18735
spec 18731 5 18736
spec 18729 1 18737
mp 898 18738 2540
mp 955 18728 18739
intro 18740
mp 18727 2540 18741
intro 18742
gen 18743
mp 900 2540 18744
intro 18745
dne 18746
mp 18724 2540 18747
intro 18748
gen 18749
mp 903 18723 18750
intro 18751
dne 18752
mp 977 2540 18753
intro 18754
= 5 5
imp 191 18756
+ 59 17
= 18758 17
imp 18759 89
all 18760
imp 18761 89
imp 18762 89
imp 186 18763
imp 18764 89
imp 302 18765
imp 18766 89
imp 18757 18767
imp 18768 89
spec 975 5 2540
intro 6501
mp 18757 2540 18771
mp 302 9695 2540
mp 2531 18773 9702
intro 18774
dne 18775
intro 18776
mp 18766 18772 18777
intro 18778
mp 18769 18770 18779
intro 18780
mp 977 2540 18781
intro 18782
mp 192 18755 18783
intro 18784
dne 18785
gen 18786
gen 18787
mp 979 18716 18788
intro 18789
spec 7323 17 7324
imp 186 302
imp 2113 18792
spec 8876 193 8877
spec 18793 17 18794
spec 17533 1 17534
mp 97 18796 4625
mp 293 18795 18797
mp 480 18798 18601
mp 550 18791 18799
subst 942 17 0 2540 3185
mp 16051 18800 18801
intro 18802
dne 18803
intro 18804
mp 943 2540 18805
mp 480 2540 18601
spec 946 5 2540
mp 895 18808 18593
intro 18809
mp 948 18807 18810
intro 18811
intro 18812
mp 952 18806 18813
intro 18814
intro 18815
gen 18816
gen 18817
gen 18818
gen 18819
mp 960 18790 18820
intro 18821
imp 1202 89
all 18823
imp 18824 89
imp 9017 89
all 18826
imp 18827 89
spec 18826 5 2540
imp 919 1540
imp 1163 16141
all 18831
imp 2559 3258
all 18833
all 18834
spec 930 112 2540
spec 18835 17 18836
spec 18832 5 18837
spec 18830 1 18838
mp 898 18839 2540
mp 926 18829 18840
intro 18841
mp 18828 2540 18842
intro 18843
gen 18844
mp 900 2540 18845
intro 18846
dne 18847
mp 18825 2540 18848
intro 18849
gen 18850
mp 903 18723 18851
intro 18852
dne 18853
mp 939 2540 18854
intro 18855
+ 7192 1
= 18857 17
imp 18858 89
imp 436 18859
imp 18860 89
imp 18861 89
all 18862
imp 18863 89
imp 302 18864
imp 18865 89
imp 1924 18866
imp 18867 89
spec 937 0 2540
mp 18865 10482 18777
intro 18870
mp 18868 18869 18871
intro 18872
mp 939 2540 18873
intro 18874
mp 192 18856 18875
intro 18876
dne 18877
gen 18878
gen 18879
mp 941 18822 18880
intro 18881
mp 910 2540 18805
spec 920 1 2540
mp 898 18884 2540
intro 18885
intro 18886
mp 923 18883 18887
intro 18888
intro 18889
gen 18890
gen 18891
gen 18892
gen 18893
mp 931 18882 18894
intro 18895
spec 395 1 2540
mp 302 18897 2540
imp 1198 89
all 18899
imp 18900 89
imp 2549 89
all 18902
imp 18903 89
+ 17592 5
= 18905 127
imp 18906 89
all 18907
imp 18908 89
imp 18909 89
imp 5327 18910
imp 18911 89
imp 18912 89
all 18913
spec 373 1 2540
spec 372 17 18915
= 7 618
imp 18917 89
all 18918
imp 18919 89
+ 8569 1
= 18921 252
imp 18922 89
imp 18920 18923
imp 18924 89
imp 18925 89
all 18926
imp 18927 89
imp 18928 89
all 18929
imp 18930 89
= 7 620
imp 18932 89
all 18933
imp 18934 89
+ 625 1
= 18936 569
imp 18937 89
imp 18935 18938
imp 18939 89
imp 18940 89
all 18941
imp 18942 89
imp 18943 89
all 18944
imp 18945 89
spec 18944 1 2540
imp 643 18907
imp 18948 89
spec 18926 5 2540
mp 643 2540 2540
mp 18906 18951 2540
intro 18952
mp 18949 18950 18953
intro 18954
mp 18928 18947 18955
intro 18956
mp 18946 2540 18957
intro 18958
gen 18959
mp 18908 2540 18960
intro 18961
dne 18962
intro 18963
mp 18909 2540 2540
intro 18965
intro 18966
mp 18911 2540 18967
intro 18968
dne 18969
mp 18909 18964 18970
intro 18971
mp 5327 2540 2540
intro 18973
intro 18974
mp 18911 2540 18975
intro 18976
dne 18977
mp 5327 18972 18978
intro 18979
mp 18912 18980 2540
mp 18931 2540 18981
intro 18982
gen 18983
mp 18914 18916 18984
intro 18985
dne 18986
subst 18904 193 5 10383 18987
mp 18901 2540 18988
intro 18989
gen 18990
mp 196 18898 18991
intro 18992
dne 18993
intro 18994
gen 18995
gen 18996
mp 907 18896 18997
intro 18998
imp 1076 89
all 19000
imp 19001 89
imp 891 19002
all 19003
imp 1048 89
all 19005
imp 19006 89
ind 891
spec 19005 51 2540
mp 287 19009 11630
intro 19010
mp 19007 19008 19011
imp 15578 89
all 19013
imp 19014 89
spec 19013 4759 2540
= 10881 10758
imp 19017 89
all 19018
imp 19019 89
+ 10763 10879
= 17 19021
imp 19022 89
all 19023
imp 19024 89
imp 19025 89
imp 19020 19026
imp 19027 89
imp 19028 89
imp 15543 19029
imp 19030 89
imp 19031 89
imp 232 19032
imp 19033 89
imp 19034 89
all 19035
imp 19036 89
imp 19037 89
all 19038
imp 19039 89
imp 1126 19040
= 10953 859
imp 19042 89
all 19043
imp 19044 89
+ 864 10951
= 17 19046
imp 19047 89
all 19048
imp 19049 89
imp 19050 89
imp 19045 19051
imp 19052 89
imp 19053 89
imp 14854 19054
imp 19055 89
imp 19056 89
imp 232 19057
imp 19058 89
imp 19059 89
all 19060
imp 19061 89
imp 19062 89
all 19063
imp 19064 89
imp 1364 19065
all 19066
spec 887 17 2540
spec 19067 5 19068
spec 19041 1 19069
mp 845 19070 2540
mp 884 19016 19071
intro 19072
mp 19015 2540 19073
intro 19074
gen 19075
mp 890 2540 19076
intro 19077
dne 19078
intro 19079
gen 19080
mp 19004 19012 19081
gen 19082
mp 893 18999 19083
intro 19084
* 127 569
s 19086
+ 19087 1
= 19088 10758
imp 19089 89
all 19090
imp 19091 89
+ 10763 19086
= 17 19093
imp 19094 89
all 19095
imp 19096 89
imp 19097 89
imp 19092 19098
imp 19099 89
imp 19100 89
imp 15543 19101
imp 19102 89
imp 19103 89
imp 232 19104
imp 19105 89
imp 19106 89
all 19107
imp 19108 89
imp 19109 89
all 19110
imp 19111 89
* 252 576
s 19113
+ 19114 1
= 19115 7684
imp 19116 89
all 19117
imp 19118 89
+ 7689 19113
= 17 19120
imp 19121 89
all 19122
imp 19123 89
imp 19124 89
imp 19119 19125
imp 19126 89
imp 19127 89
imp 15635 19128
imp 19129 89
imp 19130 89
imp 232 19131
imp 19132 89
imp 19133 89
all 19134
imp 19135 89
imp 19136 89
all 19137
imp 19138 89
= 7 438
imp 19140 89
all 19141
imp 19142 89
* 1 438
+ 19144 5
= 569 19145
imp 19146 89
all 19147
imp 19148 89
imp 19149 89
imp 19143 19150
imp 19151 89
imp 19152 251
imp 7676 19153
all 19154
all 19155
imp 19156 89
imp 19127 19157
imp 19158 89
imp 19159 89
all 19160
imp 19161 89
imp 19162 89
all 19163
imp 585 251
imp 7759 19165
all 19166
all 19167
imp 19168 89
imp 7778 19169
imp 19170 89
imp 19171 89
all 19172
imp 19173 89
imp 19174 89
all 19175
imp 19176 89
= 780 749
imp 19178 89
all 19179
imp 19180 89
imp 19181 89
imp 746 19182
imp 19183 89
imp 19184 251
imp 740 19185
all 19186
all 19187
imp 19188 89
imp 736 19189
imp 19190 89
imp 19191 89
all 19192
imp 19193 89
imp 19194 89
all 19195
imp 19196 89
all 19197
all 19198
spec 772 5 2540
spec 19199 1 19200
spec 770 356 19201
spec 19177 16252 19202
* 569 747
s 19204
+ 19205 1
= 19206 7765
imp 19207 89
all 19208
imp 19209 89
+ 7770 19204
= 17 19211
imp 19212 89
all 19213
imp 19214 89
imp 19215 89
imp 19210 19216
imp 19217 89
imp 19218 89
imp 15718 19219
imp 19220 89
imp 19221 89
imp 232 19222
imp 19223 89
imp 19224 89
all 19225
imp 19226 89
imp 19227 89
all 19228
imp 19229 89
imp 9362 8211
all 19231
all 19232
* 576 780
s 19234
+ 19235 1
= 19236 9368
imp 19237 89
all 19238
imp 19239 89
+ 9373 19234
= 17 19241
imp 19242 89
all 19243
imp 19244 89
imp 19245 89
imp 19240 19246
imp 19247 89
imp 19248 89
imp 19233 19249
imp 19250 89
imp 19251 89
imp 232 19252
imp 19253 89
imp 19254 89
all 19255
imp 19256 89
imp 19257 89
all 19258
imp 19259 89
= 112 225
imp 19261 89
all 19262
imp 19263 89
imp 19264 89
imp 223 19265
imp 19266 89
= 252 2279
imp 19268 89
all 19269
imp 19270 89
imp 19271 89
imp 2278 19272
imp 19273 89
imp 17866 19274
imp 7759 19275
all 19276
all 19277
= 112 19211
imp 19279 89
all 19280
imp 19281 89
imp 19282 89
imp 19210 19283
imp 19284 89
imp 19285 89
imp 19278 19286
imp 19287 89
imp 19288 89
imp 19267 19289
imp 19290 89
imp 19291 89
all 19292
imp 19293 89
spec 19258 5 2540
spec 19292 1 2540
= 217 5607
imp 19297 89
all 19298
imp 19299 89
+ 18322 51
= 127 19301
imp 19302 89
all 19303
imp 19304 89
imp 19305 89
imp 19300 19306
imp 19307 89
= 289 846
imp 19309 89
all 19310
imp 19311 89
= 289 2614
imp 19313 89
all 19314
imp 19315 89
= 7 5583
imp 19317 89
all 19318
imp 19319 89
* 1 5583
+ 19321 5
= 252 19322
imp 19323 89
all 19324
imp 19325 89
imp 19326 89
imp 19320 19327
imp 19328 89
imp 19329 18315
imp 19316 19330
spec 19155 0 2540
spec 19331 51 19332
spec 293 252 2540
mp 19312 19333 19334
mp 19308 19335 2540
mp 232 2540 19336
imp 13747 89
* 256 252
s 19339
= 1337 19340
imp 19341 89
all 19342
imp 19343 89
* 1 19340
+ 19345 1335
= 569 19346
imp 19347 89
all 19348
imp 19349 89
imp 19350 89
imp 19344 19351
imp 19352 89
+ 256 1
= 19354 1436
imp 19355 89
all 19356
imp 19357 89
= 2119 1500
imp 19359 89
all 19360
imp 19361 89
* 2118 569
s 19363
= 7 19364
imp 19365 89
all 19366
imp 19367 89
* 1 19364
+ 19369 5
= 576 19370
imp 19371 89
all 19372
imp 19373 89
imp 19374 89
imp 19368 19375
imp 19376 89
* 2118 127
s 19378
= 7 19379
imp 19380 89
all 19381
imp 19382 89
* 1 19379
+ 19384 5
= 252 19385
imp 19386 89
all 19387
imp 19388 89
imp 19389 89
imp 19383 19390
imp 19391 89
imp 19377 19392
imp 19362 19393
* 1 747
imp 756 19152
imp 9362 19396
all 19397
spec 19398 6 2540
spec 19394 19395 19399
= 2119 6
imp 19401 89
all 19402
imp 19403 89
imp 5351 19404
spec 175 6 2540
spec 19405 576 19406
mp 1607 19407 2540
mp 19358 19400 19408
* 356 569
s 19410
= 7 19411
imp 19412 89
all 19413
imp 19414 89
* 1 19411
+ 19416 5
= 576 19417
imp 19418 89
all 19419
imp 19420 89
imp 19421 89
imp 19415 19422
imp 19423 89
= 2274 19364
imp 19425 89
all 19426
imp 19427 89
+ 19369 2272
= 576 19429
imp 19430 89
all 19431
imp 19432 89
imp 19433 89
imp 19428 19434
imp 19435 89
imp 19424 19436
imp 15934 19437
* 256 576
s 19439
= 8198 19440
imp 19441 89
all 19442
imp 19443 89
* 1 19440
+ 19445 8196
= 747 19446
imp 19447 89
all 19448
imp 19449 89
imp 19450 89
imp 19444 19451
imp 19452 89
imp 756 19453
imp 7380 19454
all 19455
spec 19456 5 2540
spec 19438 1 19457
mp 1607 19458 2540
all 19398
imp 9417 790
all 19461
all 19462
= 722 1500
imp 19464 89
all 19465
imp 19466 89
imp 681 19424
imp 19467 19468
imp 19463 19469
* 168 780
s 19471
= 7 19472
imp 19473 89
all 19474
imp 19475 89
* 1 19472
+ 19477 5
= 1438 19478
imp 19479 89
all 19480
imp 19481 89
imp 19482 89
imp 19476 19483
imp 19484 89
imp 19485 756
imp 3793 19486
all 19487
all 19488
imp 19152 756
imp 9362 19490
imp 19489 19491
all 19492
* 168 1438
s 19494
= 7 19495
imp 19496 89
all 19497
imp 19498 89
* 1 19495
+ 19500 5
= 1491 19501
imp 19502 89
all 19503
imp 19504 89
imp 19505 89
imp 19499 19506
imp 19507 89
imp 19508 789
imp 568 19509
all 19510
all 19511
imp 585 789
imp 797 19513
imp 19512 19514
all 19515
all 19516
* 168 1491
s 19518
= 7 19519
imp 19520 89
all 19521
imp 19522 89
* 1 19519
+ 19524 5
= 1412 19525
imp 19526 89
all 19527
imp 19528 89
imp 19529 89
imp 19523 19530
imp 19531 89
= 1438 578
imp 19533 89
all 19534
imp 19535 89
imp 19536 89
imp 575 19537
imp 19538 89
imp 19532 19539
imp 568 19540
all 19541
all 19542
= 747 700
imp 19544 89
all 19545
imp 19546 89
imp 19547 89
imp 698 19548
imp 19549 89
imp 19550 19485
imp 797 19551
imp 19543 19552
all 19553
all 19554
all 19555
* 168 1412
s 19557
= 7 19558
imp 19559 89
all 19560
imp 19561 89
* 1 19558
+ 19563 5
= 1670 19564
imp 19565 89
all 19566
imp 19567 89
imp 19568 89
imp 19562 19569
imp 19570 89
imp 19571 585
imp 568 19572
all 19573
all 19574
imp 804 19508
imp 797 19576
imp 19575 19577
all 19578
all 19579
all 19580
all 19581
= 3080 782
imp 19583 89
all 19584
imp 19585 89
imp 19586 89
imp 779 19587
imp 19588 89
imp 19589 585
imp 568 19590
all 19591
all 19592
= 1412 578
imp 19594 89
all 19595
imp 19596 89
imp 19597 89
imp 575 19598
imp 19599 89
imp 804 19600
imp 797 19601
imp 19593 19602
all 19603
all 19604
all 19605
all 19606
all 19607
spec 813 252 2540
spec 19608 127 19609
spec 19582 112 19610
spec 19556 17 19611
spec 19517 2614 19612
spec 19493 5 19613
spec 19470 1 19614
mp 19460 19615 2540
mp 7676 19616 2540
mp 251 19617 2540
mp 19152 19459 19618
mp 19353 19409 19619
intro 19620
= 25 747
imp 19622 89
all 19623
imp 19624 89
imp 1166 5351
imp 121 19626
spec 210 5 2540
spec 19627 576 19628
spec 6590 576 6591
mp 7676 19630 2540
mp 19625 19629 19631
mp 19338 19632 2540
mp 1607 19621 19633
mp 1349 2540 19634
intro 19635
* 17 1438
s 19637
+ 19638 1
* 10534 127
s 19640
= 19639 19641
imp 19642 89
all 19643
imp 19644 89
* 1 19641
+ 19646 19637
= 252 19647
imp 19648 89
all 19649
imp 19650 89
imp 19651 89
imp 19645 19652
imp 19653 89
subst 961 5 576 2540 6501
* 9421 127
s 19656
= 2274 19657
imp 19658 89
all 19659
imp 19660 89
* 1 19657
+ 19662 2272
= 252 19663
imp 19664 89
all 19665
imp 19666 89
imp 19667 89
imp 19661 19668
imp 19669 89
* 1436 112
s 19671
= 7 19672
imp 19673 89
all 19674
imp 19675 89
* 1 19672
+ 19677 5
= 127 19678
imp 19679 89
all 19680
imp 19681 89
imp 19682 89
imp 19676 19683
imp 19684 89
= 2615 19672
imp 19686 89
all 19687
imp 19688 89
+ 19677 576
= 127 19690
imp 19691 89
all 19692
imp 19693 89
imp 19694 89
imp 19689 19695
imp 19696 89
* 1500 127
s 19698
= 1437 19699
imp 19700 89
all 19701
imp 19702 89
* 1 19699
+ 19704 747
= 252 19705
imp 19706 89
all 19707
imp 19708 89
imp 19709 89
imp 19703 19710
imp 19711 89
= 7 19699
imp 19713 89
all 19714
imp 19715 89
+ 19704 5
= 252 19717
imp 19718 89
all 19719
imp 19720 89
imp 19721 89
imp 19716 19722
imp 19723 89
imp 19724 11818
imp 19712 19725
* 1439 252
s 19727
= 169 19728
imp 19729 89
all 19730
imp 19731 89
* 1 19728
+ 19733 17
= 569 19734
imp 19735 89
all 19736
imp 19737 89
imp 19738 89
imp 19732 19739
imp 19740 89
= 7 19728
imp 19742 89
all 19743
imp 19744 89
+ 19733 5
= 569 19746
imp 19747 89
all 19748
imp 19749 89
imp 19750 89
imp 19745 19751
imp 19752 89
imp 19753 104
imp 19741 19754
all 19755
= 169 19411
imp 19757 89
all 19758
imp 19759 89
+ 19416 17
= 576 19761
imp 19762 89
all 19763
imp 19764 89
imp 19765 89
imp 19760 19766
imp 19767 89
imp 19424 104
imp 19768 19769
all 19770
all 19771
= 747 519
imp 19773 89
all 19774
imp 19775 89
imp 19776 89
imp 517 19777
imp 19778 89
= 747 674
imp 19780 89
all 19781
imp 19782 89
imp 19783 89
imp 673 19784
imp 19785 89
imp 19786 104
imp 19779 19787
all 19788
all 19789
all 19790
spec 687 112 2540
spec 19791 17 19792
spec 19772 576 19793
spec 19756 569 19794
spec 19726 1 19795
* 1436 252
s 19797
= 2615 19798
imp 19799 89
all 19800
imp 19801 89
* 1 19798
+ 19803 576
= 569 19804
imp 19805 89
all 19806
imp 19807 89
imp 19808 89
imp 19802 19809
imp 19810 89
= 1437 1436
imp 19812 89
all 19813
imp 19814 89
* 1500 569
s 19816
= 7 19817
imp 19818 89
all 19819
imp 19820 89
* 1 19817
+ 19822 5
= 576 19823
imp 19824 89
all 19825
imp 19826 89
imp 19827 89
imp 19821 19828
imp 19829 89
imp 19830 19724
imp 4579 19831
spec 19398 576 2540
spec 19832 569 19833
spec 92 2614 2540
mp 19815 19834 19835
mp 19811 19836 2540
mp 19697 19796 19837
= 169 482
imp 19839 89
all 19840
imp 19841 89
* 1 482
+ 19843 17
= 252 19844
imp 19845 89
all 19846
imp 19847 89
imp 19848 89
imp 19842 19849
imp 19850 89
subst 19851 5 576 2540 2540
mp 19685 19838 19852
subst 19670 569 1 19853 2540
subst 19654 576 5 19655 19854
mp 1349 2540 19855
intro 19856
mp 19338 19636 19857
intro 19858
dne 19859
intro 19860
intro 19861
gen 19862
gen 19863
mp 15635 2540 19864
mp 19127 19865 2540
intro 19866
mp 19130 19337 19867
intro 19868
mp 19133 19296 19869
intro 19870
mp 19294 19295 19871
intro 19872
intro 19873
mp 19156 2540 2540
intro 19875
intro 19876
mp 19158 2540 19877
intro 19878
dne 19879
mp 19156 19874 19880
intro 19881
mp 19127 2540 2540
intro 19883
intro 19884
mp 19158 2540 19885
intro 19886
dne 19887
mp 19127 19882 19888
intro 19889
mp 19159 19890 2540
mp 19260 2540 19891
intro 19892
gen 19893
mp 19161 2540 19894
intro 19895
dne 19896
mp 19230 2540 19897
intro 19898
gen 19899
mp 19164 19203 19900
intro 19901
dne 19902
intro 19903
mp 736 2540 2540
intro 19905
intro 19906
mp 835 2540 19907
intro 19908
dne 19909
mp 736 19904 19910
intro 19911
mp 833 2540 2540
intro 19913
intro 19914
mp 835 2540 19915
intro 19916
dne 19917
mp 833 19912 19918
intro 19919
mp 836 2540 2540
intro 19921
intro 19922
mp 838 2540 19923
intro 19924
dne 19925
mp 836 19920 19926
intro 19927
mp 838 2540 18266
intro 19929
dne 19930
mp 232 19928 19931
intro 19932
mp 839 19933 2540
mp 19139 2540 19934
intro 19935
gen 19936
mp 841 2540 19937
intro 19938
dne 19939
mp 19112 2540 19940
intro 19941
gen 19942
mp 844 2540 19943
intro 19944
dne 19945
intro 19946
gen 19947
gen 19948
gen 19949
mp 888 19085 19950
intro 19951
* 356 576
s 19953
= 7 19954
imp 19955 89
all 19956
imp 19957 89
* 1 19954
+ 19959 5
= 747 19960
imp 19961 89
all 19962
imp 19963 89
imp 19964 89
imp 19958 19965
imp 19966 89
imp 19967 89
all 19968
imp 789 89
all 19970
imp 19971 89
= 1438 244
imp 19973 89
all 19974
imp 19975 89
imp 19976 89
imp 242 19977
imp 19978 89
imp 19979 89
all 19980
imp 19981 89
all 19982
spec 393 569 2540
spec 19983 252 19984
spec 19972 5 19985
= 169 19954
imp 19987 89
all 19988
imp 19989 89
+ 19959 17
= 747 19991
imp 19992 89
all 19993
imp 19994 89
imp 19995 89
imp 19990 19996
imp 19997 89
* 618 747
s 19999
= 7 20000
imp 20001 89
all 20002
imp 20003 89
* 1 20000
+ 20005 5
= 780 20006
imp 20007 89
all 20008
imp 20009 89
imp 20010 89
imp 20004 20011
imp 20012 89
* 618 569
s 20014
= 169 20015
imp 20016 89
all 20017
imp 20018 89
* 1 20015
+ 20020 17
= 576 20021
imp 20022 89
all 20023
imp 20024 89
imp 20025 89
imp 20019 20026
imp 20027 89
= 7 20015
imp 20029 89
all 20030
imp 20031 89
+ 20020 5
= 576 20033
imp 20034 89
all 20035
imp 20036 89
imp 20037 89
imp 20032 20038
imp 20039 89
imp 20040 104
imp 20028 20041
* 620 576
s 20043
= 169 20044
imp 20045 89
all 20046
imp 20047 89
* 1 20044
+ 20049 17
= 747 20050
imp 20051 89
all 20052
imp 20053 89
imp 20054 89
imp 20048 20055
imp 20056 89
= 7 20044
imp 20058 89
all 20059
imp 20060 89
+ 20049 5
= 747 20062
imp 20063 89
all 20064
imp 20065 89
imp 20066 89
imp 20061 20067
imp 20068 89
imp 20069 104
imp 20057 20070
all 20071
* 356 747
s 20073
= 169 20074
imp 20075 89
all 20076
imp 20077 89
* 1 20074
+ 20079 17
= 780 20080
imp 20081 89
all 20082
imp 20083 89
imp 20084 89
imp 20078 20085
imp 20086 89
= 7 20074
imp 20088 89
all 20089
imp 20090 89
+ 20079 5
= 780 20092
imp 20093 89
all 20094
imp 20095 89
imp 20096 89
imp 20091 20097
imp 20098 89
imp 20099 104
imp 20087 20100
all 20101
all 20102
= 1438 519
imp 20104 89
all 20105
imp 20106 89
imp 20107 89
imp 517 20108
imp 20109 89
= 1438 674
imp 20111 89
all 20112
imp 20113 89
imp 20114 89
imp 673 20115
imp 20116 89
imp 20117 104
imp 20110 20118
all 20119
all 20120
all 20121
spec 687 252 2540
spec 20122 127 20123
spec 20103 17 20124
spec 20072 1 20125
spec 20042 5 20126
imp 20013 20040
imp 15873 20128
imp 740 19486
all 20130
spec 20131 17 2540
spec 20129 1 20132
mp 15856 20133 2540
mp 19967 20134 2540
mp 17984 20127 20135
mp 18158 20136 2540
subst 20013 1 5 20137 2540
mp 19998 2540 20138
intro 20139
gen 20140
mp 19969 19986 20141
intro 20142
dne 20143
intro 20144
intro 20145
intro 20146
gen 20147
gen 20148
gen 20149
gen 20150
gen 20151
gen 20152
gen 20153
mp 814 19952 20154
intro 20155
imp 421 341
imp 302 20157
all 20158
+ 252 17
+ 20160 1
= 20161 5
imp 20162 89
all 20163
imp 20164 89
imp 20165 89
imp 20159 20166
imp 20167 89
imp 20168 89
imp 302 20169
imp 20170 89
imp 20171 89
all 20172
+ 569 112
+ 20174 1
= 20175 5
imp 20176 89
all 20177
imp 20178 89
imp 20179 89
imp 344 20180
imp 20181 89
imp 20182 89
imp 302 20183
imp 20184 89
imp 20185 89
all 20186
imp 20187 89
spec 354 113 2540
spec 20188 5 20189
imp 789 251
imp 1080 20191
all 20192
all 20193
imp 20194 89
imp 1316 20195
imp 20196 89
imp 20197 89
all 20198
imp 20199 89
imp 20200 89
all 20201
imp 20202 89
imp 756 707
imp 740 20204
all 20205
all 20206
imp 20207 89
all 20208
imp 2318 341
imp 302 20210
all 20211
imp 789 707
imp 1080 20213
all 20214
all 20215
imp 20216 89
all 20217
imp 20218 89
imp 8100 20219
imp 20212 20220
imp 302 20221
= 2938 5
imp 20223 89
all 20224
imp 20225 89
imp 19485 707
imp 568 20227
all 20228
all 20229
imp 20230 89
all 20231
imp 20232 89
imp 20226 20233
imp 344 20234
imp 302 20235
all 20236
= 1491 578
imp 20238 89
all 20239
imp 20240 89
imp 20241 89
imp 575 20242
imp 20243 89
imp 20244 707
imp 568 20245
all 20246
all 20247
imp 20248 89
all 20249
imp 20250 89
imp 18029 20251
imp 344 20252
imp 302 20253
all 20254
all 20255
spec 720 127 2540
spec 20256 112 20257
spec 20237 17 20258
spec 20222 1 20259
mp 302 20260 2540
mp 20159 20261 2540
= 2266 20160
imp 20263 89
all 20264
imp 20265 89
= 8096 20174
imp 20267 89
all 20268
imp 20269 89
imp 20179 8100
imp 20270 20271
= 2938 17
imp 20273 89
all 20274
imp 20275 89
imp 108 20226
imp 20276 20277
all 20278
spec 125 127 2540
spec 20279 15330 20280
spec 20272 1 20281
= 15330 15330
spec 20264 5 2540
refl 15330
law 20285
mp 20283 20284 20286
intro 20287
mp 20266 20282 20288
mp 20165 20289 2540
mp 5688 20262 20290
imp 19485 251
imp 1607 20292
all 20293
all 20294
imp 20295 89
imp 1626 20296
imp 20297 89
imp 20298 89
all 20299
imp 20300 89
imp 20301 89
all 20302
imp 20303 89
s 16187
= 619 20305
imp 20306 89
all 20307
imp 20308 89
* 1 20305
+ 20310 127
= 5 20311
imp 20312 89
all 20313
imp 20314 89
imp 20315 89
imp 20309 20316
imp 20317 89
= 127 19145
imp 20319 89
all 20320
imp 20321 89
imp 20322 89
imp 19143 20323
imp 20324 89
= 112 19145
imp 20326 89
all 20327
imp 20328 89
imp 20329 89
imp 19143 20330
imp 20331 89
imp 20325 20332
imp 1080 20333
all 20334
all 20335
imp 20336 89
imp 20318 20337
imp 20338 89
imp 20339 89
all 20340
imp 2318 473
imp 302 20342
all 20343
imp 7436 554
imp 302 20345
all 20346
* 846 127
s 20348
= 169 20349
imp 20350 89
all 20351
imp 20352 89
* 1 20349
+ 20354 17
= 5 20355
imp 20356 89
all 20357
imp 20358 89
imp 20359 89
imp 20353 20360
imp 20361 89
= 252 578
imp 20363 89
all 20364
imp 20365 89
imp 20366 89
imp 575 20367
imp 20368 89
imp 20369 592
imp 1607 20370
all 20371
all 20372
imp 20373 89
imp 20362 20374
imp 20375 89
imp 20376 89
all 20377
imp 20378 89
imp 337 20379
imp 20347 20380
imp 550 20381
imp 337 425
imp 302 20383
all 20384
= 5 18151
imp 20386 89
all 20387
imp 20388 89
imp 20389 89
imp 18150 20390
imp 20391 89
= 569 749
imp 20393 89
all 20394
imp 20395 89
imp 20396 89
imp 746 20397
imp 20398 89
= 112 749
imp 20400 89
all 20401
imp 20402 89
imp 20403 89
imp 746 20404
imp 20405 89
imp 20399 20406
imp 568 20407
all 20408
all 20409
imp 20410 89
imp 20392 20411
imp 20412 89
imp 20413 89
all 20414
imp 20415 89
imp 421 20416
imp 20385 20417
imp 417 20418
all 20419
spec 608 1 2540
spec 607 5 20421
spec 20420 112 20422
spec 20382 17 20423
mp 298 20424 2540
mp 20344 20425 2540
= 20175 17
imp 20427 89
all 20428
imp 20429 89
= 113 20174
imp 20431 89
all 20432
imp 20433 89
+ 576 127
= 128 20435
imp 20436 89
all 20437
imp 20438 89
+ 20435 1
= 20440 5
imp 20441 89
all 20442
imp 20443 89
imp 20444 692
imp 20439 20445
spec 8109 20160 8110
spec 20446 5 20447
+ 17 252
= 20449 20160
spec 20432 252 2540
spec 15281 252 15282
mp 20450 20451 20452
intro 20453
mp 20434 20448 20454
mp 20430 20455 2540
mp 117 20426 20456
imp 19508 251
imp 6611 20458
all 20459
all 20460
imp 20461 89
imp 7338 20462
imp 20463 89
imp 20464 89
all 20465
imp 20466 89
imp 20467 89
all 20468
imp 20469 89
spec 20468 1 2540
imp 789 20332
imp 1080 20472
all 20473
all 20474
imp 20475 89
imp 20318 20476
imp 20477 89
spec 20299 17 2540
mp 20318 2540 2540
= 252 19417
imp 20481 89
all 20482
imp 20483 89
imp 20484 89
imp 19415 20485
imp 20486 89
= 127 19417
imp 20488 89
all 20489
imp 20490 89
imp 20491 89
imp 19415 20492
imp 20493 89
imp 20487 20494
imp 15915 20495
= 252 749
imp 20497 89
all 20498
imp 20499 89
imp 20500 89
imp 746 20501
imp 20502 89
imp 20399 20503
imp 6611 20504
all 20505
spec 20506 5 2540
spec 20496 1 20507
mp 1080 20508 2540
* 356 780
s 20510
= 7 20511
imp 20512 89
all 20513
imp 20514 89
* 1 20511
+ 20516 5
= 1438 20517
imp 20518 89
all 20519
imp 20520 89
imp 20521 89
imp 20515 20522
imp 20523 89
imp 20524 20487
imp 15915 20525
imp 19508 20399
imp 6611 20527
all 20528
spec 20529 5 2540
spec 20526 1 20530
mp 1080 20531 2540
mp 789 20532 2540
mp 20325 20509 20533
intro 20534
intro 20535
gen 20536
gen 20537
mp 20475 20480 20538
intro 20539
mp 20478 20479 20540
intro 20541
mp 20301 20471 20542
intro 20543
intro 20544
mp 20336 2540 2540
intro 20546
intro 20547
mp 20338 2540 20548
intro 20549
dne 20550
mp 20336 20545 20551
intro 20552
intro 20480
intro 20554
mp 20338 2540 20555
intro 20556
dne 20557
mp 20318 20553 20558
intro 20559
mp 20339 20560 2540
mp 20470 2540 20561
intro 20562
gen 20563
mp 20341 20457 20564
intro 20565
dne 20566
mp 20304 2540 20567
intro 20568
gen 20569
mp 20209 20291 20570
intro 20571
dne 20572
intro 20573
mp 20165 2540 2540
intro 20575
intro 20576
mp 20167 2540 20577
intro 20578
dne 20579
mp 20165 20574 20580
intro 20581
mp 20159 2540 2540
intro 20583
intro 20584
mp 20167 2540 20585
intro 20586
dne 20587
mp 20159 20582 20588
intro 20589
mp 20168 2540 2540
intro 20591
intro 20592
mp 20170 2540 20593
intro 20594
dne 20595
mp 20168 20590 20596
intro 20597
intro 11562
intro 20599
mp 20170 2540 20600
intro 20601
dne 20602
mp 302 20598 20603
intro 20604
mp 20171 20605 2540
mp 20203 2540 20606
intro 20607
gen 20608
mp 20173 20190 20609
intro 20610
dne 20611
gen 20612
gen 20613
gen 20614
gen 20615
mp 773 20156 20616
intro 20617
imp 756 20332
imp 7264 20619
all 20620
all 20621
imp 20622 89
all 20623
imp 20624 89
imp 337 20625
all 20626
= 25 17
imp 20628 89
all 20629
imp 20630 89
spec 20626 5 2540
spec 92 5 2540
mp 20631 20632 20633
intro 20634
= 169 618
imp 20636 89
all 20637
imp 20638 89
imp 20639 20619
all 20640
all 20641
imp 20642 89
all 20643
imp 20644 89
imp 480 20645
imp 20626 20646
all 20647
= 2 17
imp 20649 89
all 20650
imp 20651 89
imp 236 708
all 20653
all 20654
imp 20655 89
all 20656
imp 20657 89
imp 20652 20658
ind 20626
= 0 244
imp 20661 89
all 20662
imp 20663 89
imp 20664 89
imp 242 20665
imp 20666 89
imp 19152 20667
imp 236 20668
all 20669
all 20670
spec 20656 0 2540
= 169 17
imp 20673 89
all 20674
imp 20675 89
spec 181 5 2540
= 722 0
imp 20678 89
all 20679
imp 20680 89
imp 97 5351
imp 20681 20682
spec 18038 0 18039
spec 20683 5 20684
mp 236 20685 2540
spec 97 5 2540
mp 20652 20686 20687
mp 20676 20677 20688
intro 20689
dne 20690
intro 20691
intro 20692
gen 20693
gen 20694
mp 20671 20672 20695
intro 20696
intro 20697
mp 20659 20660 20698
= 169 620
imp 20700 89
all 20701
imp 20702 89
imp 789 592
imp 20703 20704
all 20705
all 20706
imp 20707 89
all 20708
imp 20709 89
imp 19424 89
all 20711
imp 756 89
all 20713
imp 20714 89
= 780 244
imp 20716 89
all 20717
imp 20718 89
imp 20719 89
imp 242 20720
imp 20721 89
imp 20722 89
all 20723
imp 20724 89
all 20725
spec 393 252 2540
spec 20726 127 20727
spec 20715 5 20728
imp 19485 20406
imp 850 20730
all 20731
all 20732
imp 20733 89
all 20734
imp 20735 89
* 618 252
s 20737
= 169 20738
imp 20739 89
all 20740
imp 20741 89
* 1 20738
+ 20743 17
= 5 20744
imp 20745 89
all 20746
imp 20747 89
imp 20748 89
imp 20742 20749
imp 20750 89
imp 20503 20406
imp 740 20752
all 20753
all 20754
imp 20755 89
imp 20751 20756
imp 20757 89
imp 20758 89
all 20759
= 59 569
imp 20761 89
all 20762
imp 20763 89
imp 2318 20764
imp 302 20765
all 20766
* 620 569
s 20768
= 169 20769
imp 20770 89
all 20771
imp 20772 89
* 1 20769
+ 20774 17
= 5 20775
imp 20776 89
all 20777
imp 20778 89
imp 20779 89
imp 20773 20780
imp 20781 89
= 569 782
imp 20783 89
all 20784
imp 20785 89
imp 20786 89
imp 779 20787
imp 20788 89
= 112 782
imp 20790 89
all 20791
imp 20792 89
imp 20793 89
imp 779 20794
imp 20795 89
imp 20789 20796
imp 1080 20797
all 20798
all 20799
imp 20800 89
imp 20782 20801
imp 20802 89
imp 20803 89
all 20804
imp 20805 89
imp 2318 20806
imp 20767 20807
imp 2252 20808
= 59 576
imp 20810 89
all 20811
imp 20812 89
imp 337 20813
imp 302 20814
all 20815
= 5 19991
imp 20817 89
all 20818
imp 20819 89
imp 20820 89
imp 19990 20821
imp 20822 89
= 576 19478
imp 20824 89
all 20825
imp 20826 89
imp 20827 89
imp 19476 20828
imp 20829 89
= 112 19478
imp 20831 89
all 20832
imp 20833 89
imp 20834 89
imp 19476 20835
imp 20836 89
imp 20830 20837
imp 568 20838
all 20839
all 20840
imp 20841 89
imp 20823 20842
imp 20843 89
imp 20844 89
all 20845
imp 20846 89
imp 7436 20847
imp 20816 20848
imp 1473 20849
all 20850
= 747 578
imp 20852 89
all 20853
imp 20854 89
imp 20855 89
imp 575 20856
imp 20857 89
imp 20858 592
imp 568 20859
all 20860
all 20861
imp 20862 89
imp 564 20863
imp 20864 89
imp 20865 89
all 20866
imp 20867 89
imp 337 20868
imp 557 20869
imp 550 20870
all 20871
all 20872
spec 608 5 2540
spec 20873 112 20874
spec 20851 17 20875
spec 20809 1 20876
mp 417 20877 2540
imp 7464 20764
imp 302 20879
spec 20880 1 2540
mp 302 20881 2540
imp 5688 108
imp 8333 20883
spec 124 112 11142
spec 20884 252 20885
mp 421 20886 2540
mp 8095 20887 2540
mp 7436 20882 20888
intro 20889
intro 20890
gen 20891
mp 428 20878 20892
= 2938 127
imp 20894 89
all 20895
imp 20896 89
imp 18029 108
imp 19625 20898
spec 124 569 11142
spec 20899 112 20900
* 618 576
s 20902
= 7 20903
imp 20904 89
all 20905
imp 20906 89
* 1 20903
+ 20908 5
= 747 20909
imp 20910 89
all 20911
imp 20912 89
imp 20913 89
imp 20907 20914
imp 20915 89
imp 20916 7823
imp 789 7866
all 20918
= 8 1438
imp 20920 89
all 20921
imp 20922 89
imp 19979 20923
all 20924
all 20925
spec 613 569 2540
spec 20926 252 20927
spec 20919 17 20928
spec 20917 1 20929
mp 19424 20930 2540
mp 7464 20901 20931
mp 20897 20932 2540
mp 421 20893 20933
imp 19508 20796
imp 10753 20935
all 20936
all 20937
imp 20938 89
all 20939
imp 20940 89
spec 20939 1 2540
imp 6142 89
= 722 576
imp 20944 89
all 20945
imp 20946 89
= 569 20092
imp 20948 89
all 20949
imp 20950 89
imp 20951 89
imp 20091 20952
imp 20953 89
= 127 20092
imp 20955 89
all 20956
imp 20957 89
imp 20958 89
imp 20091 20959
imp 20960 89
imp 20954 20961
imp 20947 20962
= 252 19478
imp 20964 89
all 20965
imp 20966 89
imp 20967 89
imp 19476 20968
imp 20969 89
imp 20830 20970
imp 1607 20971
all 20972
spec 20973 5 2540
spec 20963 1 20974
mp 740 20975 2540
* 356 1438
s 20977
= 7 20978
imp 20979 89
all 20980
imp 20981 89
* 1 20978
+ 20983 5
= 1491 20984
imp 20985 89
all 20986
imp 20987 89
imp 20988 89
imp 20982 20989
imp 20990 89
imp 20991 20954
imp 20947 20992
imp 19532 20830
imp 1607 20994
all 20995
spec 20996 5 2540
spec 20993 1 20997
mp 740 20998 2540
mp 19485 20999 2540
mp 20503 20976 21000
intro 21001
spec 19627 252 19628
spec 6590 252 6591
mp 850 21004 2540
mp 8120 21003 21005
mp 20943 21006 2540
mp 740 21002 21007
mp 20406 2540 21008
intro 21009
* 6 747
s 21011
= 169 21012
imp 21013 89
all 21014
imp 21015 89
* 1 21012
+ 21017 17
= 127 21018
imp 21019 89
all 21020
imp 21021 89
imp 21022 89
imp 21016 21023
imp 21024 89
subst 961 5 252 2540 6501
* 846 780
s 21027
= 7 21028
imp 21029 89
all 21030
imp 21031 89
* 1 21028
+ 21033 5
= 1438 21034
imp 21035 89
all 21036
imp 21037 89
imp 21038 89
imp 21032 21039
imp 21040 89
* 2614 747
s 21042
= 7 21043
imp 21044 89
all 21045
imp 21046 89
* 1 21043
+ 21048 5
= 127 21049
imp 21050 89
all 21051
imp 21052 89
imp 21053 89
imp 21047 21054
imp 21055 89
= 619 21028
imp 21057 89
all 21058
imp 21059 89
+ 21033 127
= 1438 21061
imp 21062 89
all 21063
imp 21064 89
imp 21065 89
imp 21060 21066
imp 21067 89
* 2614 1438
s 21069
= 1611 21070
imp 21071 89
all 21072
imp 21073 89
* 1 21070
+ 21075 252
= 1491 21076
imp 21077 89
all 21078
imp 21079 89
imp 21080 89
imp 21074 21081
imp 21082 89
= 7 21070
imp 21084 89
all 21085
imp 21086 89
+ 21075 5
= 1491 21088
imp 21089 89
all 21090
imp 21091 89
imp 21092 89
imp 21087 21093
imp 21094 89
imp 21095 2996
imp 21083 21096
* 1436 1491
s 21098
= 169 21099
imp 21100 89
all 21101
imp 21102 89
* 1 21099
+ 21104 17
= 1412 21105
imp 21106 89
all 21107
imp 21108 89
imp 21109 89
imp 21103 21110
imp 21111 89
= 7 21099
imp 21113 89
all 21114
imp 21115 89
+ 21104 5
= 1412 21117
imp 21118 89
all 21119
imp 21120 89
imp 21121 89
imp 21116 21122
imp 21123 89
imp 21124 104
imp 21112 21125
all 21126
* 356 1412
s 21128
= 169 21129
imp 21130 89
all 21131
imp 21132 89
* 1 21129
+ 21134 17
= 1670 21135
imp 21136 89
all 21137
imp 21138 89
imp 21139 89
imp 21133 21140
imp 21141 89
= 7 21129
imp 21143 89
all 21144
imp 21145 89
+ 21134 5
= 1670 21147
imp 21148 89
all 21149
imp 21150 89
imp 21151 89
imp 21146 21152
imp 21153 89
imp 21154 104
imp 21142 21155
all 21156
all 21157
= 3080 519
imp 21159 89
all 21160
imp 21161 89
imp 21162 89
imp 517 21163
imp 21164 89
= 3080 674
imp 21166 89
all 21167
imp 21168 89
imp 21169 89
imp 673 21170
imp 21171 89
imp 21172 104
imp 21165 21173
all 21174
all 21175
all 21176
spec 687 780 2540
spec 21177 747 21178
spec 21158 252 21179
spec 21127 112 21180
spec 21097 1 21181
mp 21068 21182 2540
mp 21041 21183 2540
subst 21056 112 1 21184 2540
intro 21185
* 6 1438
s 21187
= 169 21188
imp 21189 89
all 21190
imp 21191 89
* 1 21188
+ 21193 17
= 1491 21194
imp 21195 89
all 21196
imp 21197 89
imp 21198 89
imp 21192 21199
imp 21200 89
subst 3259 252 5 21026 5093
subst 21201 5 252 21202 2540
mp 21041 21186 21203
subst 21025 252 5 21026 21204
mp 20406 2540 21205
intro 21206
mp 20943 21010 21207
intro 21208
dne 21209
intro 21210
intro 21211
gen 21212
gen 21213
mp 20733 20942 21214
intro 21215
intro 21216
mp 20755 2540 2540
intro 21218
intro 21219
mp 20757 2540 21220
intro 21221
dne 21222
mp 20755 21217 21223
intro 21224
mp 20751 2540 2540
intro 21226
intro 21227
mp 20757 2540 21228
intro 21229
dne 21230
mp 20751 21225 21231
intro 21232
mp 20758 21233 2540
mp 20941 2540 21234
intro 21235
gen 21236
mp 20760 20934 21237
intro 21238
dne 21239
mp 20736 2540 21240
intro 21241
gen 21242
mp 20712 20729 21243
intro 21244
dne 21245
mp 20710 2540 21246
intro 21247
gen 21248
mp 20624 11484 21249
intro 21250
dne 21251
intro 21252
= 25 168
imp 21254 89
all 21255
imp 21256 89
imp 186 108
imp 21257 21258
spec 124 193 11142
spec 21259 17 21260
spec 102 1 2540
mp 102 21261 21262
mp 480 21263 2540
mp 337 21253 21264
intro 21265
intro 21266
gen 21267
mp 20648 20699 21268
mp 20627 20635 21269
intro 21270
intro 21271
intro 21272
gen 21273
gen 21274
gen 21275
gen 21276
mp 721 20618 21277
intro 21278
+ 527 5
= 21280 252
imp 21281 89
all 21282
imp 21283 89
imp 21284 89
imp 673 21285
imp 21286 89
+ 527 17
= 21288 252
imp 21289 89
all 21290
imp 21291 89
imp 21292 89
imp 517 21293
imp 21294 89
= 722 20738
imp 21296 89
all 21297
imp 21298 89
* 20738 1
+ 21300 112
= 21301 569
imp 21302 89
all 21303
imp 21304 89
imp 21305 89
imp 21299 21306
imp 21307 89
= 7 20738
imp 21309 89
all 21310
imp 21311 89
+ 21300 5
= 21313 569
imp 21314 89
all 21315
imp 21316 89
imp 21317 89
imp 21312 21318
imp 21319 89
imp 21320 1165
imp 21308 21321
* 20769 1
+ 21323 17
= 21324 576
imp 21325 89
all 21326
imp 21327 89
imp 21328 89
imp 20773 21329
imp 21330 89
= 7 20769
imp 21332 89
all 21333
imp 21334 89
+ 21323 5
= 21336 576
imp 21337 89
all 21338
imp 21339 89
imp 21340 89
imp 21335 21341
imp 21342 89
imp 21343 104
imp 21331 21344
all 21345
= 644 747
imp 21347 89
all 21348
imp 21349 89
imp 21350 89
imp 643 21351
imp 21352 89
= 362 747
imp 21354 89
all 21355
imp 21356 89
imp 21357 89
imp 360 21358
imp 21359 89
imp 21360 104
imp 21353 21361
all 21362
all 21363
spec 663 127 2540
spec 21364 237 21365
spec 21346 5 21366
spec 21322 1 21367
+ 20743 5
= 569 21369
imp 21370 89
all 21371
imp 21372 89
imp 21373 89
imp 21312 21374
imp 21375 89
imp 21376 21320
* 571 1
+ 21378 5
= 21379 576
imp 21380 89
all 21381
imp 21382 89
imp 21383 89
imp 575 21384
imp 21385 89
imp 585 21386
all 21387
= 747 244
imp 21389 89
all 21390
imp 21391 89
imp 21392 89
imp 242 21393
imp 21394 89
= 376 747
imp 21396 89
all 21397
imp 21398 89
imp 21399 89
imp 242 21400
imp 21401 89
imp 21395 21402
all 21403
all 21404
spec 668 127 2540
spec 21405 112 21406
spec 21388 17 21407
spec 21377 5 21408
mp 526 21409 2540
mp 21295 21368 21410
spec 21377 1 21408
mp 681 21412 2540
mp 21287 21411 21413
intro 21414
intro 21415
gen 21416
gen 21417
gen 21418
gen 21419
gen 21420
mp 688 21279 21421
intro 21422
mp 242 2540 2540
intro 21424
intro 21425
mp 250 2540 21426
intro 21427
dne 21428
mp 242 2540 21429
mp 248 2540 2540
intro 21431
intro 21432
mp 250 2540 21433
intro 21434
dne 21435
spec 21290 1 2540
* 485 5
+ 21438 17
= 21439 1
subst 3231 127 244 2540 4719
= 21439 42
= 527 518
spec 66 238 2540
spec 21443 1 21444
refl 376
law 21446
subst 21442 375 243 21445 21447
subst 21440 244 127 21441 21448
mp 377 21437 21449
intro 21450
mp 21292 2540 21451
intro 21452
gen 21453
mp 247 21436 21454
intro 21455
dne 21456
mp 380 21430 21457
intro 21458
intro 21459
gen 21460
gen 21461
gen 21462
gen 21463
mp 669 21423 21464
intro 21465
imp 630 89
all 21467
+ 625 17
= 626 21469
= 5619 15280
imp 21471 5415
spec 17687 17 17688
spec 21472 625 21473
+ 17843 127
= 21475 1
* 620 1
+ 21477 112
+ 17843 112
= 21478 21479
spec 7560 1 7561
= 722 620
imp 21482 89
all 21483
imp 21484 89
= 619 846
imp 21486 89
all 21487
imp 21488 89
+ 1100 112
= 21490 569
+ 21477 127
= 21492 569
imp 21493 204
imp 21491 21494
imp 21489 21495
= 1611 2614
imp 21497 89
all 21498
imp 21499 89
+ 1612 127
= 21501 576
* 846 1
+ 21503 252
= 21504 576
imp 21505 204
imp 21502 21506
imp 21500 21507
all 21508
= 1499 1436
imp 21510 89
all 21511
imp 21512 89
+ 6615 252
= 21514 747
* 2614 1
+ 21516 17
= 21517 747
imp 21518 204
imp 21515 21519
imp 21513 21520
all 21521
all 21522
= 619 1500
imp 21524 89
all 21525
imp 21526 89
+ 7384 112
= 21528 780
* 1436 1
+ 21530 17
= 21531 780
imp 21532 204
imp 21529 21533
imp 21527 21534
all 21535
all 21536
all 21537
all 17618
spec 638 252 2540
spec 21539 127 21540
spec 21538 17 21541
spec 21523 112 21542
spec 21509 1 21543
spec 21496 5 21544
mp 21485 21545 2540
mp 630 21546 2540
mp 627 21547 2540
mp 108 21481 21548
= 1611 846
imp 21550 89
all 21551
imp 21552 89
= 21475 569
= 21478 569
imp 21555 337
imp 21554 21556
imp 21553 21557
= 1499 2614
imp 21559 89
all 21560
imp 21561 89
+ 1612 252
= 21563 576
+ 21503 127
= 21565 576
imp 21566 204
imp 21564 21567
imp 21562 21568
all 21569
= 2615 1436
imp 21571 89
all 21572
imp 21573 89
+ 6615 569
= 21575 747
imp 21576 21519
imp 21574 21577
all 21578
all 21579
spec 21538 112 21541
spec 21580 17 21581
spec 21570 5 21582
spec 21558 1 21583
mp 624 21584 2540
mp 627 21585 2540
mp 630 21586 2540
mp 204 21549 21587
subst 961 5 1 21588 6501
subst 1770 1 5 21589 7108
refl 21469
law 21591
subst 21480 5 1 21590 21592
= 1 21490
refl 629
law 21595
subst 21594 629 252 2540 21596
subst 3651 629 21469 21593 21597
subst 21476 252 21469 21598 2540
mp 21470 21474 21599
mp 5395 2540 21600
intro 21601
gen 21602
mp 21468 2540 21603
intro 21604
dne 21605
mp 37 2540 21606
intro 21607
gen 21608
mp 647 2540 21609
intro 21610
dne 21611
intro 21612
mp 655 2540 2540
intro 21614
intro 21615
mp 657 2540 21616
intro 21617
dne 21618
mp 655 21613 21619
intro 21620
mp 360 2540 2540
intro 21622
intro 21623
mp 657 2540 21624
intro 21625
dne 21626
mp 360 21621 21627
intro 21628
mp 658 21629 2540
intro 21630
mp 648 2540 2540
intro 21632
intro 21633
mp 650 2540 21634
intro 21635
dne 21636
mp 648 21631 21637
intro 21638
intro 18951
intro 21640
mp 650 2540 21641
intro 21642
dne 21643
mp 643 21639 21644
intro 21645
mp 651 21646 2540
intro 21647
intro 21648
gen 21649
gen 21650
gen 21651
gen 21652
mp 664 21466 21653
intro 21654
s 21475
+ 21656 1
= 21657 21475
imp 21658 89
all 21659
imp 21660 89
spec 181 626 2540
+ 21490 1
= 21663 21475
imp 21664 89
all 21665
imp 21666 89
= 21657 21490
imp 21668 89
all 21669
imp 21670 89
+ 18192 252
s 21672
+ 21673 1
+ 16442 127
= 21674 21675
imp 21676 89
all 21677
imp 21678 89
+ 21675 1
= 21680 5
imp 21681 89
all 21682
imp 21683 89
= 21674 5
imp 21685 89
all 21686
imp 21687 89
imp 21684 21688
imp 21679 21689
* 2614 127
+ 21691 569
s 21692
+ 21693 1
= 21694 17
imp 21695 89
all 21696
imp 21697 89
= 21694 5
imp 21699 89
all 21700
imp 21701 89
imp 108 21702
imp 21698 21703
all 21704
s 626
spec 125 21706 2540
spec 21705 629 21707
spec 21690 626 21708
+ 17843 620
+ 21710 1
= 21711 21490
imp 21712 89
all 21713
imp 21714 89
= 21657 21710
imp 21716 89
all 21717
imp 21718 89
+ 18192 846
= 21674 21720
imp 21721 89
all 21722
imp 21723 89
+ 21720 1
= 21725 5
imp 21726 89
all 21727
imp 21728 89
imp 21729 21688
imp 21724 21730
+ 625 618
spec 21705 21732 21707
spec 21731 629 21733
+ 17843 618
+ 21735 1
= 21736 21710
imp 21737 89
all 21738
imp 21739 89
= 21657 21735
imp 21741 89
all 21742
imp 21743 89
+ 18192 620
= 21674 21745
imp 21746 89
all 21747
imp 21748 89
+ 21745 1
= 21750 5
imp 21751 89
all 21752
imp 21753 89
imp 21754 21688
imp 21749 21755
+ 625 356
spec 21705 21757 21707
spec 21756 21732 21758
= 21706 21757
= 21656 1
imp 21761 21688
spec 110 21706 2540
spec 21762 21757 21763
= 1 21735
addS 625 112
law 21766
refl 21757
law 21768
subst 21765 21757 21706 21767 21769
mp 21760 21764 21770
mp 21744 21759 21771
+ 17843 1
= 21773 17843
imp 21774 89
all 21775
imp 21776 89
+ 18192 1
= 21778 18192
imp 21779 89
all 21780
imp 21781 89
+ 18192 5
= 21750 21783
imp 21784 89
all 21785
imp 21786 89
imp 5565 21787
imp 21782 21788
+ 21691 1
= 21790 21691
imp 21791 89
all 21792
imp 21793 89
+ 21691 17
+ 21795 1
+ 21691 5
= 21796 21797
imp 21798 89
all 21799
imp 21800 89
imp 108 21801
imp 21794 21802
all 21803
+ 19797 1
= 21805 112
imp 21806 89
all 21807
imp 21808 89
+ 19797 17
+ 21810 1
= 21811 135
imp 21812 89
all 21813
imp 21814 89
imp 108 21815
imp 21809 21816
all 21817
all 21818
spec 144 625 2540
spec 21819 625 21820
spec 21804 356 21821
spec 21789 618 21822
spec 92 625 2540
mp 21777 21823 21824
mp 624 21825 2540
mp 21740 21772 21826
mp 21719 21734 21827
+ 1100 1
= 21829 21490
imp 21830 89
all 21831
imp 21832 89
= 21711 1100
imp 21834 89
all 21835
imp 21836 89
= 21725 16442
imp 21838 89
all 21839
imp 21840 89
= 16443 5
imp 21842 89
all 21843
imp 21844 89
imp 21845 21729
imp 21841 21846
+ 21691 2614
+ 21848 1
= 21849 17
imp 21850 89
all 21851
imp 21852 89
= 21849 5
imp 21854 89
all 21855
imp 21856 89
imp 108 21857
imp 21853 21858
all 21859
spec 125 21732 2540
spec 21860 628 21861
spec 21847 629 21862
* 620 168
+ 21864 1
= 21865 1100
imp 21866 89
all 21867
imp 21868 89
= 21711 21864
imp 21870 89
all 21871
imp 21872 89
* 846 356
= 21725 21874
imp 21875 89
all 21876
imp 21877 89
+ 21874 1
= 21879 5
imp 21880 89
all 21881
imp 21882 89
imp 21883 21729
imp 21878 21884
* 618 6
spec 21860 21886 21861
spec 21885 628 21887
= 21732 21886
= 21710 1
imp 21890 21729
spec 110 21732 2540
spec 21891 21886 21892
= 1 21864
mulS 618 5
law 21895
refl 21886
law 21897
subst 21894 21886 21732 21896 21898
mp 21889 21893 21899
mp 21873 21888 21900
= 21879 1612
imp 21902 89
all 21903
imp 21904 89
imp 5351 21905
imp 18191 21906
= 2615 2614
imp 21908 89
all 21909
imp 21910 89
= 16452 6615
imp 21912 89
all 21913
imp 21914 89
imp 108 21915
imp 21911 21916
all 21917
= 1437 112
imp 21919 89
all 21920
imp 21921 89
* 1436 17
+ 21923 1
= 21924 148
imp 21925 89
all 21926
imp 21927 89
imp 108 21928
imp 21922 21929
all 21930
all 21931
spec 157 618 2540
spec 21932 618 21933
spec 21918 6 21934
spec 21907 1 21935
mp 7755 21936 18225
mp 186 21937 2540
mp 21869 21901 21938
mp 21837 21863 21939
= 629 629
spec 21831 17 2540
mp 21941 21942 21596
intro 21943
mp 21833 21940 21944
mp 21715 21828 21945
mp 21671 21709 21946
= 629 626
= 21490 1
imp 21949 21684
spec 110 629 2540
spec 21950 626 21951
= 1 21475
refl 626
law 21954
subst 21953 626 252 2540 21955
subst 21949 252 626 21956 2540
mp 21948 21952 21957
mp 21667 21947 21958
mp 21661 21662 21959
intro 21960
mp 186 21961 9105
intro 21962
dne 21963
intro 21964
intro 21965
intro 21966
gen 21967
gen 21968
gen 21969
gen 21970
gen 21971
gen 21972
mp 639 21655 21973
intro 21974
imp 1770 89
spec 210 1 2540
spec 209 5 21977
imp 345 337
spec 206 5 2540
spec 21979 1 21980
mp 200 21981 2540
mp 204 21978 21982
imp 1165 121
spec 110 5 2540
spec 21984 1 21985
subst 1770 1 5 2540 7108
mp 104 21986 21987
mp 108 2540 21988
intro 21989
mp 21976 21983 21990
intro 21991
gen 21992
gen 21993
mp 617 21975 21994
intro 21995
+ 5 243
= 21997 127
spec 8331 243 2540
* 5 485
+ 17 22000
= 22001 1
spec 16719 243 16720
subst 22002 244 127 21441 22003
mp 21998 21999 22004
intro 22005
mp 8333 2540 22006
intro 22007
gen 22008
mp 247 21436 22009
intro 22010
dne 22011
intro 22012
gen 22013
gen 22014
gen 22015
gen 22016
mp 614 21996 22017
intro 22018
s 17642
* 22020 1
* 20738 17
s 22022
= 22021 22023
imp 22024 89
all 22025
imp 22026 89
imp 914 22027
all 22028
imp 22029 89
all 22030
imp 204 425
imp 302 22032
all 22033
* 6 569
s 22035
* 22036 1
* 19411 17
s 22038
= 22037 22039
imp 22040 89
all 22041
imp 22042 89
imp 480 22043
all 22044
imp 22045 89
all 22046
imp 22047 89
imp 22034 22048
imp 417 22049
spec 499 17 2540
spec 22050 5 22051
mp 550 22052 2540
mp 557 22053 2540
+ 20743 112
= 5 22055
imp 22056 89
all 22057
imp 22058 89
imp 22059 89
imp 21299 22060
imp 22061 89
imp 756 20406
imp 740 22063
all 22064
all 22065
imp 22066 89
imp 22062 22067
imp 22068 89
imp 22069 89
all 22070
imp 22071 89
s 21438
* 484 252
+ 22074 17
* 22073 22075
+ 252 22076
= 22077 519
imp 22078 89
all 22079
imp 22080 89
imp 22081 89
imp 517 22082
imp 22083 89
* 20769 112
s 22085
* 20768 576
+ 22087 127
* 22086 22088
+ 576 22089
= 22090 578
imp 22091 89
all 22092
imp 22093 89
imp 22094 89
imp 575 22095
imp 22096 89
imp 585 22097
imp 568 22098
all 22099
all 22100
imp 22101 89
imp 22084 22102
imp 22103 89
s 375
* 237 127
+ 22106 5
* 22105 22107
+ 127 22108
spec 22070 22109 2540
= 25 484
imp 22111 89
all 22112
imp 22113 89
imp 121 6589
spec 175 5 2540
spec 22115 237 22116
= 128 484
imp 22118 89
all 22119
imp 22120 89
= 25 127
imp 22122 89
all 22123
imp 22124 89
imp 5688 121
imp 8048 22126
spec 8711 112 8712
spec 22127 237 22128
mp 22125 22129 2540
+ 5582 1
= 22131 484
imp 22132 89
all 22133
imp 22134 89
= 128 5582
imp 22136 89
all 22137
imp 22138 89
= 2266 5593
imp 22140 89
all 22141
imp 22142 89
= 6116 5
imp 22144 89
all 22145
imp 22146 89
imp 22147 5688
imp 22143 22148
= 8096 17
imp 22150 89
all 22151
imp 22152 89
imp 108 8100
imp 22153 22154
all 22155
spec 125 112 2540
spec 22156 5606 22157
spec 22149 237 22158
= 112 5606
imp 2996 5688
spec 110 112 2540
spec 22161 5606 22162
= 1 5582
refl 5606
law 22165
subst 22164 5606 112 5643 22166
mp 22160 22163 22167
mp 22139 22159 22168
= 6116 625
imp 22170 89
all 22171
imp 22172 89
imp 5688 22173
imp 17528 22174
= 289 620
imp 22176 89
all 22177
imp 22178 89
= 6233 1100
imp 22180 89
all 22181
imp 22182 89
imp 108 22183
imp 22179 22184
all 22185
= 6233 148
imp 22187 89
all 22188
imp 22189 89
imp 108 22190
imp 550 22191
all 22192
all 22193
spec 157 51 2540
spec 22194 168 22195
spec 22186 112 22196
spec 22175 112 22197
spec 293 17 2540
mp 10668 22198 22199
mp 5684 22200 5741
mp 22135 22169 22201
mp 22121 22130 22202
mp 22114 22117 22203
mp 517 2540 22204
* 1 22107
+ 22206 127
* 22207 238
+ 22208 5
= 22109 22209
spec 22079 22207 2540
s 527
* 22212 22075
+ 252 22213
* 1 22075
+ 22215 252
* 22216 485
+ 22217 17
= 22214 22218
s 21300
* 20737 569
+ 22221 5
* 22220 22222
+ 569 22223
* 1 22222
+ 22225 569
* 22226 20738
+ 22227 5
= 22224 22228
all 22229
s 21323
* 20768 17
+ 22232 5
* 22231 22233
+ 17 22234
* 1 22233
+ 22236 17
* 22237 20769
+ 22238 5
= 22235 22239
all 22240
all 22241
spec 512 237 2540
spec 22242 127 22243
spec 22230 5 22244
spec 22219 1 22245
mp 22210 22211 22246
intro 22247
mp 22081 22205 22248
intro 22249
mp 22084 2540 22250
= 21378 22089
imp 22252 89
all 22253
imp 22254 89
* 19954 1
= 22256 5
imp 22257 89
all 22258
imp 22259 89
+ 747 5
= 22261 19991
imp 22262 89
all 22263
imp 22264 89
imp 22265 89
imp 19990 22266
imp 22267 89
imp 22260 22268
imp 19998 22269
+ 22221 112
* 22023 22271
= 169 20000
imp 22273 89
all 22274
imp 22275 89
+ 20005 17
= 780 22277
imp 22278 89
all 22279
imp 22280 89
imp 22281 89
imp 22276 22282
imp 22283 89
* 20000 1
= 22285 5
imp 22286 89
all 22287
imp 22288 89
+ 780 5
= 22290 22277
imp 22291 89
all 22292
imp 22293 89
imp 22294 89
imp 22276 22295
imp 22296 89
imp 22289 22297
imp 22284 22298
all 22299
= 169 20511
imp 22301 89
all 22302
imp 22303 89
+ 20516 17
= 1438 22305
imp 22306 89
all 22307
imp 22308 89
imp 22309 89
imp 22304 22310
imp 22311 89
* 20511 1
= 22313 5
imp 22314 89
all 22315
imp 22316 89
+ 1438 5
= 22318 22305
imp 22319 89
all 22320
imp 22321 89
imp 22322 89
imp 22304 22323
imp 22324 89
imp 22317 22325
imp 22312 22326
all 22327
all 22328
= 1491 519
imp 22330 89
all 22331
imp 22332 89
imp 22333 89
imp 517 22334
imp 22335 89
+ 1491 5
= 22337 519
imp 22338 89
all 22339
imp 22340 89
imp 22341 89
imp 517 22342
imp 22343 89
imp 531 22344
imp 22336 22345
all 22346
all 22347
all 22348
spec 545 569 2540
spec 22349 252 22350
spec 22329 5 22351
spec 22300 1 22352
spec 22270 22272 22353
mp 585 22354 2540
= 21378 22086
imp 22356 89
all 22357
imp 22358 89
* 846 576
s 22360
* 22361 127
s 22362
= 22256 22363
imp 22364 89
all 22365
imp 22366 89
* 22363 5
= 22256 22368
imp 22369 89
all 22370
imp 22371 89
imp 22367 22372
= 22285 17
imp 22374 89
all 22375
imp 22376 89
= 22285 69
imp 22378 89
all 22379
imp 22380 89
imp 22377 22381
all 22382
spec 322 22020 2540
spec 22383 22023 22384
spec 22373 22271 22385
* 6 576
s 22387
* 22388 1
= 22389 22363
imp 22390 89
all 22391
imp 22392 89
imp 6797 22393
spec 22394 5 2540
mp 568 22395 2540
mp 22359 22386 22396
mp 22255 22355 22397
intro 22398
intro 22399
gen 22400
gen 22401
mp 22101 22251 22402
intro 22403
mp 22104 22110 22404
intro 22405
mp 22072 2540 22406
intro 22407
gen 22408
mp 22031 22054 22409
intro 22410
dne 22411
intro 22412
intro 22413
intro 22414
gen 22415
gen 22416
gen 22417
gen 22418
mp 609 22019 22419
intro 22420
mp 517 2540 2540
intro 22422
intro 22423
mp 525 2540 22424
intro 22425
dne 22426
mp 517 2540 22427
mp 523 2540 2540
intro 22429
intro 22430
mp 525 2540 22431
intro 22432
dne 22433
+ 569 17
= 22435 22055
imp 22436 89
all 22437
imp 22438 89
= 21300 17
imp 22440 89
all 22441
+ 576 112
+ 20774 127
= 22443 22444
imp 22445 89
all 22446
imp 22447 89
* 8 20738
+ 22449 112
= 22435 22450
spec 22446 8 2540
* 18 20769
+ 22453 127
= 15280 22454
* 5 20738
+ 22456 112
subst 4820 569 22457 2540 13103
* 17 20769
+ 22459 127
+ 22460 1
= 22461 22454
* 20769 5
= 1 22463
refl 21300
law 22465
subst 22464 21300 17 2540 22466
subst 942 17 21300 22467 3185
+ 22460 22463
= 22469 1
* 1 17010
* 5 17010
+ 253 112
+ 22472 22473
+ 5 22474
+ 9280 22475
+ 22471 22476
+ 1 22477
= 1 22454
= 22454 1
+ 22472 253
+ 5 22481
+ 9280 22482
+ 22471 22483
+ 1 22484
+ 22485 112
* 5 17017
* 17 17017
+ 22488 15750
+ 17 22489
+ 1006 22490
+ 22487 22491
+ 5 22492
+ 22493 127
= 22494 1
+ 22484 112
+ 1 22496
+ 22492 127
+ 5 22498
= 22499 8
= 22498 1
+ 22483 112
+ 22471 22502
+ 22491 127
+ 22487 22504
+ 22487 1
= 22505 22506
= 22504 1
+ 22482 112
+ 9280 22509
+ 22490 127
+ 1006 22511
= 22512 9263
= 22511 1
+ 22481 112
+ 5 22515
+ 22489 127
+ 17 22517
= 22518 25
+ 22489 1
+ 15750 1
+ 22488 22521
= 22520 22522
* 112 17135
+ 22524 5
+ 22525 1
+ 22524 8
= 22526 22527
all 22528
spec 23 22472 2540
spec 22529 253 22530
spec 22523 112 22531
refl 22516
law 22533
subst 22519 22515 22474 22532 22534
+ 22490 1
+ 17 22520
= 22536 22537
+ 112 8
= 159 22539
all 22540
spec 23 5 2540
spec 22541 22481 22542
spec 22538 112 22543
subst 22514 22516 22475 22535 22544
refl 22510
law 22546
subst 22513 22509 22475 22545 22547
+ 22491 1
+ 1006 22536
= 22549 22550
spec 16768 22482 16769
spec 22551 112 22552
subst 22508 22510 22476 22548 22553
refl 22503
law 22555
subst 22507 22502 22476 22554 22556
+ 22492 1
+ 22487 22549
= 22558 22559
* 17 17135
+ 22561 5
+ 22562 1
+ 22561 8
= 22563 22564
all 22565
spec 23 22471 2540
spec 22566 22483 22567
spec 22560 112 22568
subst 22501 22503 22477 22557 22569
refl 22497
law 22571
subst 22500 22496 22477 22570 22572
+ 22493 1
+ 5 22558
= 22574 22575
spec 22 22484 5173
spec 22576 112 22577
subst 22495 22497 22478 22573 22578
= 22454 5619
= 22453 1
+ 17010 252
+ 51 22582
* 13 22583
+ 5 17
+ 17017 569
+ 51 22586
* 22585 22587
= 22588 1
+ 22471 9280
+ 1 22590
+ 22591 22482
+ 22487 1006
+ 5 22593
+ 22594 22490
= 22595 1
+ 22590 22482
+ 1 22597
+ 22593 22490
+ 5 22599
= 22600 8
+ 22593 1
+ 22487 9263
= 22602 22603
spec 22566 9280 22567
spec 22604 22482 22605
refl 22598
law 22607
subst 22601 22597 22484 22606 22608
+ 22594 1
+ 5 22602
= 22610 22611
spec 22 22590 5173
spec 22612 22482 22613
subst 22596 22598 22485 22609 22614
* 1 22583
* 5 22583
+ 22616 22617
* 5 22587
* 17 22587
+ 22619 22620
= 22621 1
+ 22591 22617
+ 22594 22620
= 22624 22610
= 22620 1
* 5 51
* 5 22582
+ 22627 22628
* 17 22586
+ 7611 22630
= 22631 1
+ 5 22628
+ 17 22630
= 22634 25
+ 17017 1
* 17 22636
+ 22488 70
= 22637 22638
* 112 8
+ 148 311
= 22640 22641
all 22642
spec 74 5 2540
spec 22643 17010 22644
spec 22639 252 22645
refl 22633
law 22647
subst 22635 22628 22481 22646 22648
+ 1 22630
= 22631 22650
refl 22629
law 22652
subst 22651 22627 5 14991 22653
subst 22632 22633 22482 22649 22654
* 17 289
+ 7611 70
= 22656 22657
spec 22643 51 22644
spec 22658 22582 22659
subst 22626 22629 22482 22655 22660
refl 22623
law 22662
subst 22625 22617 22482 22661 22663
+ 1 22620
= 22621 22665
= 22619 1
* 1 22582
+ 52 22668
* 5 22586
+ 22627 22670
= 22671 1
+ 1 22668
+ 5 22670
= 22674 8
* 5 22636
+ 22487 59
= 22676 22677
spec 74 1 2540
spec 73 17010 22679
spec 22678 252 22680
refl 22673
law 22682
subst 22675 22668 22590 22681 22683
+ 1 22670
= 22671 22685
spec 53 1 2540
refl 22669
law 22688
subst 22686 52 1 22687 22689
subst 22672 22673 22591 22684 22690
* 5 289
+ 22627 59
= 22692 22693
spec 73 51 22679
spec 22694 22582 22695
subst 22667 22669 22591 22691 22696
refl 22618
law 22698
subst 22666 22616 22591 22697 22699
subst 22622 22623 22592 22664 22700
* 22585 1
+ 59 70
= 22702 22703
spec 80 1 2540
spec 79 5 22705
spec 22704 22583 22706
subst 22589 22618 22592 22701 22707
subst 22589 22592 22485 22615 22708
* 13 20738
* 22585 20769
= 22711 22702
= 20769 1
+ 22582 51
+ 22586 51
= 22715 1
+ 51 252
+ 17010 22717
+ 17017 289
+ 51 22636
= 22719 22720
+ 17135 8
+ 17135 1
+ 5 22723
= 22722 22724
all 22725
spec 34 17010 2540
spec 22726 51 22727
spec 22721 252 22728
+ 17010 15320
+ 569 51
+ 17017 22731
= 22732 22636
spec 16911 51 16912
refl 22730
law 22735
subst 22733 15320 22717 22734 22736
+ 22586 1
+ 17017 8096
= 22738 22739
+ 17135 5
+ 22741 1
= 22742 22722
all 22743
spec 23 17010 2540
spec 22744 252 22745
spec 22740 51 22746
subst 22716 22730 22718 22737 22747
subst 22716 22718 22583 22729 22748
s 22582
= 1 22715
+ 22582 0
s 22752
+ 22586 0
s 22754
= 22755 193
add0 22582
law 22757
refl 22753
law 22759
subst 22756 22752 22582 22758 22760
addS 22582 0
law 22762
subst 22716 22753 22750 22761 22763
refl 22714
law 22765
subst 22751 22714 22750 22764 22766
= 20769 193
= 20768 1
* 15307 252
* 22717 569
= 22771 1
+ 252 17010
spec 16911 17010 16912
+ 5593 17010
+ 5664 17017
+ 1 17017
= 22776 22777
refl 22775
law 22779
subst 22778 5593 252 6456 22780
* 22717 1
+ 55 9728
= 22782 22783
spec 4754 127 4755
spec 22784 252 22785
subst 22772 22775 22773 22781 22786
subst 22772 22773 22582 22774 22787
= 20768 15055
= 620 1
= 1 15320
= 15320 1
= 14917 193
refl 5629
law 22794
subst 22793 5628 127 6488 22795
addS 127 0
law 22797
subst 22792 5629 618 22796 22798
refl 5623
law 22800
subst 22791 5623 618 22799 22801
subst 22790 5623 15307 15323 22802
refl 20737
law 22804
subst 22789 618 15307 22803 22805
subst 22769 22770 22582 22788 22806
refl 20738
law 22808
subst 22768 20737 22582 22807 22809
subst 22713 22750 22714 22767 22810
subst 22713 22714 22583 22749 22811
refl 22710
law 22813
subst 22712 20738 22583 22812 22814
= 22453 20774
spec 16719 1 16720
refl 22449
law 22818
subst 22816 8 13 22817 22819
subst 22581 22710 22584 22815 22820
subst 22581 22584 22485 22709 22821
refl 22450
law 22823
subst 22580 22449 22485 22822 22824
subst 22480 22486 22478 22579 22825
subst 22479 22450 22478 22826 22824
+ 22475 22591
+ 15750 127
+ 22488 22829
+ 17 22830
+ 22831 22594
= 22832 1
+ 9280 22474
+ 22471 22834
+ 1 22835
+ 5 22836
+ 1006 22830
+ 22487 22838
+ 5 22839
+ 17 22840
= 22841 1
+ 5 22835
+ 1 22843
+ 17 22839
+ 5 22845
= 22846 8
= 22845 1
+ 5 22834
+ 22471 22849
+ 17 22838
+ 22487 22851
= 22852 22506
+ 17 9263
= 22854 16763
+ 5 113
= 22539 22856
all 22857
spec 34 5 2540
spec 22858 9280 22859
spec 22855 22474 22860
refl 22850
law 22862
subst 22853 22849 22476 22861 22863
+ 17 22506
+ 22487 25
= 22865 22866
spec 22858 22471 22859
spec 22867 22834 22868
subst 22848 22850 22477 22864 22869
refl 22844
law 22871
subst 22847 22843 22477 22870 22872
spec 22858 1 22859
spec 32 22835 22874
subst 22842 22844 22478 22873 22875
+ 22474 22591
+ 5 22877
+ 22830 22594
+ 17 22879
= 22880 25
= 22879 1
+ 9280 22473
+ 22471 22883
+ 1 22884
+ 22472 22885
+ 1006 22829
+ 22487 22887
+ 5 22888
+ 22488 22889
= 22890 1
+ 22472 22884
+ 1 22892
+ 22488 22888
+ 5 22894
= 22895 8
= 22894 1
+ 22472 22883
+ 22471 22898
+ 22488 22887
+ 22487 22900
= 22901 22506
+ 22488 9263
+ 22488 1
+ 1006 22904
= 22903 22905
+ 22524 1
+ 5 22907
= 22527 22908
all 22909
spec 34 22472 2540
spec 22910 9280 22911
spec 22906 22473 22912
refl 22899
law 22914
subst 22902 22898 22834 22913 22915
+ 22488 22506
+ 22487 22904
= 22917 22918
spec 22910 22471 22911
spec 22919 22883 22920
subst 22897 22899 22835 22916 22921
refl 22893
law 22923
subst 22896 22892 22835 22922 22924
+ 22488 8
+ 5 22904
= 22926 22927
spec 22910 1 22911
spec 22928 22884 22929
subst 22891 22893 22836 22925 22930
+ 22473 22591
+ 22472 22932
+ 22829 22594
+ 22488 22934
= 22935 22904
= 22934 1
+ 9280 112
+ 22471 22938
+ 1 22939
+ 253 22940
+ 1006 127
+ 22487 22942
+ 5 22943
+ 15750 22944
= 22945 1
+ 253 22939
+ 1 22947
+ 15750 22943
+ 5 22949
= 22950 8
= 22949 1
+ 253 22938
+ 22471 22953
+ 15750 22942
+ 22487 22955
= 22956 22506
+ 15750 9263
+ 1006 22521
= 22958 22959
+ 10951 8
+ 10951 1
+ 5 22962
= 22961 22963
all 22964
spec 34 253 2540
spec 22965 9280 22966
spec 22960 112 22967
refl 22954
law 22969
subst 22957 22953 22883 22968 22970
+ 15750 22506
+ 22487 22521
= 22972 22973
spec 22965 22471 22966
spec 22974 22938 22975
subst 22952 22954 22884 22971 22976
refl 22948
law 22978
subst 22951 22947 22884 22977 22979
+ 15750 8
+ 5 22521
= 22981 22982
spec 22965 1 22966
spec 22983 22939 22984
subst 22946 22948 22885 22980 22985
+ 112 22591
+ 253 22987
+ 127 22594
+ 15750 22989
= 22990 22521
= 22989 1
+ 112 22590
+ 1 22993
+ 127 22593
+ 5 22995
= 22996 8
= 22995 1
+ 112 9280
+ 22471 22999
+ 127 1006
+ 22487 23001
= 23002 22506
spec 5620 9280 5621
refl 23000
law 23005
subst 23003 22999 22938 23004 23006
+ 127 22506
+ 22487 128
= 23008 23009
+ 252 8
+ 5 2266
= 23011 23012
all 23013
spec 34 112 2540
spec 23014 22471 23015
spec 23010 9280 23016
subst 22998 23000 22939 23007 23017
refl 22994
law 23019
subst 22997 22993 22939 23018 23020
spec 23014 1 23015
spec 15314 22590 23022
subst 22992 22994 22940 23021 23023
refl 22988
law 23025
subst 22991 22987 22940 23024 23026
+ 22829 1
+ 15750 128
= 23028 23029
+ 10951 5
+ 23031 1
= 23032 22961
all 23033
spec 23 253 2540
spec 23034 112 23035
spec 23030 22591 23036
subst 22937 22988 22941 23027 23037
subst 22937 22941 22885 22986 23038
refl 22933
law 23040
subst 22936 22932 22885 23039 23041
+ 22830 1
+ 22488 23028
= 23043 23044
spec 22529 22473 22530
spec 23045 22591 23046
subst 22882 22933 22886 23042 23047
subst 22882 22886 22836 22931 23048
refl 22878
law 23050
subst 22881 22877 22836 23049 23051
+ 22831 1
+ 17 23043
= 23053 23054
spec 22541 22474 22542
spec 23055 22591 23056
subst 22833 22878 22837 23052 23057
subst 22833 22837 22478 22876 23058
+ 22475 21300
+ 22831 22463
= 23061 23053
= 22463 1
* 22583 1
* 22587 5
= 23065 1
* 22582 1
+ 55 23067
* 22586 5
+ 218 23069
= 23070 1
+ 1 23067
+ 5 23069
= 23073 8
= 23069 1
* 17010 1
+ 23076 9728
* 17017 5
+ 23078 14716
= 23079 1
+ 22471 9728
+ 22487 14716
= 23082 22506
refl 23081
law 23084
subst 23083 9728 9280 16745 23085
= 23079 16924
= 23078 1
* 127 9280
* 252 1006
= 23090 1
* 15188 252
* 253 1
* 5 9728
= 23093 23094
spec 85 127 15184
spec 23095 252 23096
* 7265 252
* 7980 569
= 23099 15055
spec 17116 1 17117
refl 23098
law 23102
subst 23100 7265 15188 23101 23103
= 1 23099
spec 17180 1 17181
spec 15201 252 23106
subst 23105 23098 23089 23107 23103
subst 23091 23098 23092 23104 23108
subst 23091 23092 22471 23097 23109
* 127 9728
* 252 14716
= 23112 9728
refl 23111
law 23114
subst 23113 9728 9280 16745 23115
spec 17195 1 17196
subst 23088 23111 23089 23116 23117
subst 23088 23089 22471 23110 23118
refl 23077
law 23120
subst 23087 23076 22471 23119 23121
subst 23080 23081 22590 23086 23122
* 22586 1
+ 17193 16742
= 23124 23125
* 22741 1
* 17135 1
+ 23128 59
= 23127 23129
all 23130
spec 80 17010 2540
spec 23131 252 23132
spec 23126 1 23133
subst 23075 23077 22590 23123 23134
refl 23072
law 23136
subst 23074 23067 22590 23135 23137
+ 1 23069
= 23070 23139
refl 23068
law 23141
subst 23140 55 1 5184 23142
subst 23071 23072 22591 23138 23143
* 22587 1
+ 55 23124
= 23145 23146
spec 4754 22582 4755
spec 23147 1 23148
subst 23066 23068 22591 23144 23149
= 22463 64
subst 23151 20738 22583 22812 22466
subst 23063 23064 22591 23150 23152
refl 23060
law 23154
subst 23062 21300 22591 23153 23155
+ 1 22463
= 22469 23157
= 22460 1
= 22460 5619
= 22459 1
= 22459 70
refl 22456
law 23163
subst 23162 20738 22583 22812 23164
subst 23161 22617 22482 22661 23165
refl 22457
law 23167
subst 23160 22456 22482 23166 23168
subst 23159 22509 22475 22545 23169
+ 22457 21300
refl 23171
law 23172
subst 23158 22457 22475 23170 23173
subst 22470 23060 22828 23156 23174
subst 22470 22828 22478 23059 23175
subst 22470 22478 22450 22827 23176
subst 22462 21300 17 22468 23177
subst 22455 22457 569 22458 23178
mp 22451 22452 23179
intro 23180
mp 22448 2540 23181
intro 23182
gen 23183
mp 22442 2540 23184
intro 23185
dne 23186
mp 22439 2540 23187
intro 23188
gen 23189
mp 522 22434 23190
intro 23191
dne 23192
mp 536 22428 23193
intro 23194
intro 23195
intro 23196
gen 23197
gen 23198
gen 23199
gen 23200
gen 23201
mp 546 22421 23202
intro 23203
* 723 1149
+ 112 23205
= 23206 1
* 1 1943
* 1 14230
* 112 112
* 17 23210
* 1 23211
+ 17 14230
+ 5 23213
+ 23212 23214
+ 23209 23215
+ 23208 23216
+ 64 23217
* 5 1149
+ 23219 112
* 23220 618
+ 23221 17
= 1 23222
= 23222 1
+ 23212 23213
+ 23209 23225
+ 23208 23226
+ 64 23227
+ 23228 5
* 5 16252
* 5 11599
* 127 127
* 112 23232
* 5 23233
+ 112 11599
+ 23234 23235
+ 23231 23236
+ 23230 23237
+ 2161 23238
+ 23239 17
= 23240 1
+ 23227 5
+ 64 23242
+ 23238 17
+ 2161 23244
= 23245 18466
= 23244 1
+ 23226 5
+ 23208 23248
+ 23237 17
+ 23230 23250
+ 23230 1
= 23251 23252
= 23250 1
+ 23225 5
+ 23209 23255
+ 23236 17
+ 23231 23257
+ 23231 1
= 23258 23259
= 23257 1
+ 23213 5
+ 23212 23262
+ 23235 17
+ 23234 23264
+ 23234 1
= 23265 23266
= 23264 1
+ 5 14230
+ 17 23269
+ 112 25
+ 17 113
= 23271 23272
spec 15315 5 15316
spec 23273 14230 23274
+ 14230 5
+ 17 23276
+ 11599 17
+ 112 23278
= 23279 113
+ 1 11599
= 14244 23281
spec 15 14230 2540
spec 23282 5 23283
refl 23277
law 23285
subst 23280 23276 23269 23284 23286
+ 23235 1
+ 112 14244
= 23288 23289
spec 15333 14230 15334
spec 23290 5 23291
subst 23268 23277 23270 23287 23292
subst 23268 23270 23214 23275 23293
refl 23263
law 23295
subst 23267 23262 23214 23294 23296
+ 23236 1
+ 23234 23288
= 23298 23299
* 252 252
* 127 23301
* 17 23302
+ 23303 5
+ 23304 1
+ 23303 8
= 23305 23306
all 23307
spec 23 23212 2540
spec 23308 23213 23309
spec 23300 5 23310
subst 23261 23263 23215 23297 23311
refl 23256
law 23313
subst 23260 23255 23215 23312 23314
+ 23237 1
+ 23231 23298
= 23316 23317
+ 17022 1
+ 17011 8
= 23319 23320
all 23321
spec 23 23209 2540
spec 23322 23225 23323
spec 23318 5 23324
subst 23254 23256 23216 23315 23325
refl 23249
law 23327
subst 23253 23248 23216 23326 23328
+ 23238 1
+ 23230 23316
= 23330 23331
* 17 854
+ 23333 5
+ 23334 1
+ 23333 8
= 23335 23336
all 23337
spec 23 23208 2540
spec 23338 23226 23339
spec 23332 5 23340
subst 23247 23249 23217 23329 23341
refl 23243
law 23343
subst 23246 23242 23217 23342 23344
+ 23239 1
+ 2161 23330
= 23346 23347
+ 23276 1
+ 14230 8
= 23349 23350
all 23351
spec 23 64 2540
spec 23352 23227 23353
spec 23348 5 23354
subst 23241 23243 23218 23345 23355
= 23222 42
= 23221 1
+ 23209 17
+ 64 23359
* 23360 5615
+ 23231 112
+ 2161 23362
* 23363 15307
= 23364 1
+ 64 23208
+ 23366 23226
+ 2161 23230
+ 23368 1
+ 2161 23252
= 23369 23370
spec 23352 23208 23353
spec 23371 23226 23372
* 64 5615
* 23359 5615
+ 23374 23375
* 2161 15307
* 23362 15307
+ 23377 23378
= 23379 1
+ 23366 23375
+ 23368 23378
= 23382 23369
= 23378 1
+ 23209 23212
+ 23385 23213
+ 23231 23234
+ 23387 1
+ 23231 23266
= 23388 23389
spec 23322 23212 23323
spec 23390 23213 23391
* 23209 5615
* 17 5615
+ 23393 23394
* 23231 15307
* 112 15307
+ 23396 23397
= 23398 1
+ 23385 23394
+ 23387 23397
= 23401 23388
= 23397 1
+ 7611 14230
+ 7613 11599
= 23405 23281
refl 23404
law 23407
subst 23406 7611 17 7619 23408
spec 7631 112 7637
subst 23403 23404 23213 23409 23410
refl 23400
law 23412
subst 23402 23394 23213 23411 23413
+ 1 23397
= 23398 23415
= 23396 1
* 23209 51
* 23209 112
+ 23418 23419
* 23231 51
* 23231 127
+ 23421 23422
= 23423 1
+ 23209 23419
+ 23231 23422
= 23426 23259
= 23422 1
* 14230 112
* 1 23429
* 11599 127
* 5 23431
= 23432 59
* 11599 1
* 112 7265
= 23434 23435
spec 17067 112 17068
spec 23436 112 23437
refl 23430
law 23439
subst 23433 23429 23211 23438 23440
* 23231 1
* 5 23434
= 23442 23443
spec 85 14230 15184
spec 23444 112 23445
subst 23428 23430 23212 23441 23446
refl 23425
law 23448
subst 23427 23419 23212 23447 23449
+ 1 23422
= 23423 23451
spec 53 23209 2540
refl 23420
law 23454
subst 23452 23418 23209 23453 23455
subst 23424 23425 23385 23450 23456
* 23231 289
+ 23421 23442
= 23458 23459
* 17011 8
* 17011 5
* 17011 1
+ 23462 23463
= 23461 23464
all 23465
spec 74 23209 2540
spec 23466 51 23467
spec 23460 112 23468
subst 23417 23420 23385 23457 23469
refl 23395
law 23471
subst 23416 23393 23385 23470 23472
subst 23399 23400 23386 23414 23473
* 23362 1
+ 23442 311
= 23475 23476
* 17022 1
+ 23463 59
= 23478 23479
all 23480
spec 80 23209 2540
spec 23481 17 23482
spec 23477 5615 23483
subst 23384 23395 23386 23474 23484
subst 23384 23386 23226 23392 23485
refl 23381
law 23487
subst 23383 23375 23226 23486 23488
+ 1 23378
= 23379 23490
= 23377 1
* 64 51
* 64 112
+ 23493 23494
* 2161 51
* 2161 127
+ 23496 23497
= 23498 1
+ 64 23494
+ 2161 23497
= 23501 18466
* 2161 1
* 5 70
= 23503 23504
spec 85 5 15184
spec 23505 112 23506
refl 23500
law 23508
subst 23502 23494 23208 23507 23509
+ 1 23497
= 23498 23511
spec 53 64 2540
refl 23495
law 23514
subst 23512 23493 64 23513 23515
subst 23499 23500 23366 23510 23516
* 2161 289
+ 23496 23503
= 23518 23519
* 14230 8
* 14230 5
* 14230 1
+ 23522 23523
= 23521 23524
all 23525
spec 74 64 2540
spec 23526 51 23527
spec 23520 112 23528
subst 23492 23495 23366 23517 23529
refl 23376
law 23531
subst 23491 23374 23366 23530 23532
subst 23380 23381 23367 23489 23533
* 23363 1
+ 23503 23475
= 23535 23536
* 23276 1
+ 23523 59
= 23538 23539
all 23540
spec 80 64 2540
spec 23541 23359 23542
spec 23537 5615 23543
subst 23365 23376 23367 23534 23544
subst 23365 23367 23228 23373 23545
* 23360 356
* 23363 618
= 23548 23535
refl 23547
law 23550
subst 23549 356 5615 5650 23551
* 1 618
= 23221 23553
= 23220 1
+ 64 23209
+ 23556 17
+ 2161 23231
+ 23558 1
+ 2161 23259
= 23559 23560
spec 23352 23209 23353
spec 23561 17 23562
= 23220 15280
= 23219 1
* 1 23269
* 5 25
+ 2161 59
= 23567 23568
spec 73 5 22679
spec 23569 14230 23570
= 23219 59
= 1149 1
= 1149 42
spec 15189 17 15190
refl 502
law 23576
subst 23574 406 14230 23575 23577
subst 23573 23276 23269 23284 23578
refl 505
law 23580
subst 23572 502 23269 23579 23581
subst 23565 23566 23556 23571 23582
refl 506
law 23584
subst 23564 505 23556 23583 23585
subst 23555 23557 23360 23563 23586
refl 507
law 23588
subst 23554 506 23360 23587 23589
subst 23358 23547 23361 23552 23590
subst 23358 23361 23228 23546 23591
refl 508
law 23593
subst 23357 507 23228 23592 23594
subst 23224 23229 23218 23356 23595
subst 23223 508 23218 23596 23594
+ 23212 23269
+ 23209 23598
+ 23208 23599
+ 64 23600
+ 17 23601
+ 17 11599
+ 23234 23603
+ 23231 23604
+ 23230 23605
+ 2161 23606
+ 112 23607
= 23608 1
+ 17 23600
+ 64 23610
+ 112 23606
+ 2161 23612
= 23613 18466
= 23612 1
+ 17 23599
+ 23208 23616
+ 112 23605
+ 23230 23618
= 23619 23252
= 23618 1
+ 17 23598
+ 23209 23622
+ 112 23604
+ 23231 23624
= 23625 23259
= 23624 1
+ 23212 23270
+ 112 23603
+ 23234 23629
= 23630 23266
refl 23628
law 23632
subst 23631 23270 23214 23275 23633
+ 112 23266
+ 23234 113
= 23635 23636
spec 15315 23212 15316
spec 23637 23269 23638
subst 23627 23628 23215 23634 23639
refl 23623
law 23641
subst 23626 23622 23215 23640 23642
+ 112 23259
+ 23231 113
= 23644 23645
spec 15315 23209 15316
spec 23646 23598 23647
subst 23621 23623 23216 23643 23648
refl 23617
law 23650
subst 23620 23616 23216 23649 23651
+ 112 23252
+ 23230 113
= 23653 23654
spec 15315 23208 15316
spec 23655 23599 23656
subst 23615 23617 23217 23652 23657
refl 23611
law 23659
subst 23614 23610 23217 23658 23660
+ 112 18466
+ 2161 113
= 23662 23663
spec 15315 64 15316
spec 23664 23600 23665
subst 23609 23611 23218 23661 23666
= 23206 113
= 23205 1
+ 1 1127
+ 51 23670
* 23671 23269
+ 5 1991
+ 51 23673
* 23674 23603
= 23675 1
+ 23208 23385
+ 64 23677
+ 23269 23678
+ 23230 23387
+ 2161 23680
+ 23603 23681
= 23682 1
+ 23212 14230
+ 23209 23684
+ 23208 23685
+ 64 23686
+ 5 23687
+ 23234 11599
+ 23231 23689
+ 23230 23690
+ 2161 23691
+ 17 23692
= 23693 1
+ 5 23686
+ 64 23695
+ 17 23691
+ 2161 23697
= 23698 18466
= 23697 1
+ 5 23685
+ 23208 23701
+ 17 23690
+ 23230 23703
= 23704 23252
= 23703 1
+ 5 23684
+ 23209 23707
+ 17 23689
+ 23231 23709
= 23710 23259
+ 17 23266
+ 23234 25
= 23712 23713
spec 22858 23212 22859
spec 23714 14230 23715
refl 23708
law 23717
subst 23711 23707 23598 23716 23718
+ 17 23259
+ 23231 25
= 23720 23721
spec 22858 23209 22859
spec 23722 23684 23723
subst 23706 23708 23599 23719 23724
refl 23702
law 23726
subst 23705 23701 23599 23725 23727
+ 17 23252
+ 23230 25
= 23729 23730
spec 22858 23208 22859
spec 23731 23685 23732
subst 23700 23702 23600 23728 23733
refl 23696
law 23735
subst 23699 23695 23600 23734 23736
+ 17 18466
+ 2161 25
= 23738 23739
spec 22858 64 22859
spec 23740 23686 23741
subst 23694 23696 23601 23737 23742
+ 14230 23678
+ 5 23744
+ 11599 23681
+ 17 23746
= 23747 25
= 23746 1
+ 14230 23677
+ 64 23750
+ 11599 23680
+ 2161 23752
= 23753 18466
= 23752 1
+ 14230 23385
+ 23208 23756
+ 11599 23387
+ 23230 23758
= 23759 23252
= 23758 1
+ 14230 23212
+ 23209 23762
+ 11599 23234
+ 23231 23764
= 23765 23259
spec 23282 23212 23283
refl 23763
law 23768
subst 23766 23762 23684 23767 23769
+ 11599 23259
+ 23231 14244
= 23771 23772
+ 17010 8
+ 17010 1
+ 5 23775
= 23774 23776
all 23777
spec 34 14230 2540
spec 23778 23209 23779
spec 23773 23212 23780
subst 23761 23763 23685 23770 23781
refl 23757
law 23783
subst 23760 23756 23685 23782 23784
+ 11599 23252
+ 23230 14244
= 23786 23787
spec 23778 23208 23779
spec 23788 23385 23789
subst 23755 23757 23686 23785 23790
refl 23751
law 23792
subst 23754 23750 23686 23791 23793
+ 11599 18466
+ 2161 14244
= 23795 23796
spec 23778 64 23779
spec 23797 23677 23798
subst 23749 23751 23687 23794 23799
refl 23745
law 23801
subst 23748 23744 23687 23800 23802
+ 23603 1
+ 17 14244
= 23804 23805
spec 22541 14230 22542
spec 23806 23678 23807
subst 23683 23745 23688 23803 23808
subst 23683 23688 23601 23743 23809
* 51 23269
* 23670 23269
+ 23811 23812
* 51 23603
* 23673 23603
+ 23814 23815
= 23816 1
+ 23269 23812
+ 23603 23815
= 23819 23804
= 23815 1
+ 23208 23212
+ 23556 23822
+ 23230 23234
+ 23558 23824
= 23825 1
+ 23209 23822
+ 64 23827
+ 23231 23824
+ 2161 23829
= 23830 18466
+ 23231 23252
+ 23230 23259
= 23832 23833
+ 17011 1
+ 5 23835
= 23320 23836
all 23837
spec 34 23209 2540
spec 23838 23208 23839
spec 23834 23212 23840
refl 23828
law 23842
subst 23831 23827 23677 23841 23843
spec 23561 23822 23562
subst 23826 23828 23678 23844 23845
* 1127 23269
+ 23566 23847
* 5 23603
* 1991 23603
+ 23849 23850
= 23851 1
+ 23556 23847
+ 23558 23850
= 23854 23559
= 23850 1
* 1127 5
* 1127 14230
+ 23857 23858
* 1991 17
* 1991 11599
+ 23860 23861
= 23862 1
+ 23208 23858
+ 23230 23861
= 23865 23252
= 23861 1
* 112 14230
* 1 23868
* 127 11599
* 5 23870
= 23871 59
= 23870 1
* 406 112
* 1148 127
= 23875 15188
refl 23874
law 23877
subst 23876 406 14230 23575 23878
= 1 23875
* 1148 1
* 127 311
= 23881 23882
spec 15202 17 15203
spec 23883 112 23884
subst 23880 23874 23868 23885 23878
subst 23873 23874 23429 23879 23886
subst 23873 23429 23211 23438 23887
refl 23869
law 23889
subst 23872 23868 23211 23888 23890
spec 15183 14230 15185
subst 23867 23869 23212 23891 23892
refl 23864
law 23894
subst 23866 23858 23212 23893 23895
+ 1 23861
= 23862 23897
= 23860 1
* 1 148
* 5 146
= 23901 59
refl 23900
law 23903
subst 23902 148 1943 16259 23904
spec 15183 5 15185
subst 23899 23900 23208 23905 23906
refl 23859
law 23908
subst 23898 23857 23208 23907 23909
subst 23863 23864 23822 23896 23910
* 1991 25
+ 23860 15181
= 23912 23913
* 10850 8
* 10850 5
* 10850 1
+ 23916 23917
= 23915 23918
all 23919
spec 74 1127 2540
spec 23920 5 23921
spec 23914 14230 23922
subst 23856 23859 23822 23911 23923
refl 23853
law 23925
subst 23855 23847 23822 23924 23926
+ 1 23850
= 23851 23928
refl 23848
law 23930
subst 23929 23566 23556 23571 23931
subst 23852 23853 23823 23927 23932
* 23673 1
+ 59 15181
= 23934 23935
spec 79 1127 22705
spec 23936 23269 23937
subst 23821 23848 23823 23933 23938
subst 23821 23823 23678 23846 23939
refl 23818
law 23941
subst 23820 23812 23678 23940 23942
+ 1 23815
= 23816 23944
= 23814 1
* 51 14230
+ 218 23947
* 51 11599
+ 4731 23949
= 23950 1
+ 5 23947
+ 17 23949
= 23953 25
spec 56 14230 2540
refl 23952
law 23956
subst 23954 23947 14230 23955 23957
+ 1 23949
= 23950 23959
refl 23948
law 23961
subst 23960 218 5 4737 23962
subst 23951 23952 23269 23958 23963
* 51 25
+ 4731 55
= 23965 23966
* 51 8
+ 218 55
= 23968 23969
all 23970
spec 74 51 2540
spec 23971 5 23972
spec 23967 14230 23973
subst 23946 23948 23269 23964 23974
refl 23813
law 23976
subst 23945 23811 23269 23975 23977
subst 23817 23818 23679 23943 23978
* 23674 1
+ 55 23934
= 23980 23981
spec 4754 23670 4755
spec 23982 23269 23983
subst 23676 23813 23679 23979 23984
subst 23676 23679 23601 23810 23985
* 23671 502
* 23674 1149
= 23988 23980
refl 23987
law 23990
subst 23989 502 23269 23579 23991
* 1 1149
= 23205 23993
= 723 1
+ 23670 51
+ 23673 51
= 23997 1
+ 51 1127
+ 1 23999
spec 5156 1127 5158
+ 1127 51
+ 1 24002
+ 1991 51
+ 5 24004
= 24005 8
+ 1 1991
= 10845 24007
spec 15 1127 2540
spec 24008 51 24009
refl 24003
law 24011
subst 24006 24002 23999 24010 24012
+ 23673 1
+ 5 10845
= 24014 24015
spec 22 1127 5173
spec 24016 51 24017
subst 23998 24003 24000 24013 24018
subst 23998 24000 23671 24001 24019
s 23670
= 1 23997
+ 23670 0
s 24023
+ 23673 0
s 24025
= 24026 193
add0 23670
law 24028
refl 24024
law 24030
subst 24027 24023 23670 24029 24031
addS 23670 0
law 24033
subst 23998 24024 24021 24032 24034
refl 23996
law 24036
subst 24022 23996 24021 24035 24037
= 723 193
= 625 1
* 5615 1
* 15307 5
= 24042 1
+ 55 311
+ 218 1158
= 24045 1
+ 1 311
+ 5 1158
= 24048 8
refl 24047
law 24050
subst 24049 311 1127 15191 24051
+ 1 1158
= 24045 24053
refl 24044
law 24055
subst 24054 55 1 5184 24056
subst 24046 24047 23670 24052 24057
spec 16414 1 16415
subst 24043 24044 23670 24058 24059
= 625 64
refl 361
law 24062
subst 24061 356 5615 5650 24063
subst 24040 24041 23670 24060 24064
refl 501
law 24066
subst 24039 361 23670 24065 24067
subst 23995 24021 23996 24038 24068
subst 23995 23996 23671 24020 24069
refl 503
law 24071
subst 23994 501 23671 24070 24072
subst 23669 23987 23672 23992 24073
subst 23669 23672 23601 23986 24074
refl 504
law 24076
subst 23668 503 23601 24075 24077
subst 23207 23602 23218 23667 24078
subst 23207 23218 508 23597 24079
gen 24080
gen 24081
gen 24082
gen 24083
mp 513 23204 24084
intro 24085
imp 480 22027
all 24087
imp 24088 89
all 24089
imp 24090 89
imp 204 24091
all 24092
spec 24092 1 2540
mp 92 24094 11327
intro 24095
imp 360 22027
all 24097
imp 24098 89
all 24099
imp 24100 89
imp 436 24101
imp 24092 24102
all 24103
imp 5341 491
all 24105
imp 24106 89
all 24107
imp 24108 89
imp 97 24109
ind 24092
s 17577
* 24112 1
* 238 0
s 24114
= 24113 24115
imp 24116 89
all 24117
imp 24118 89
imp 5341 24119
all 24120
spec 24107 0 2540
mp 24121 24122 5364
intro 24123
intro 24124
mp 24110 24111 24125
spec 21259 5 21260
mp 102 24127 21262
mp 436 24128 2540
mp 204 2540 24129
* 20769 17
s 24131
= 22037 24132
imp 24133 89
all 24134
imp 24135 89
imp 18920 24136
all 24137
imp 24138 89
all 24139
imp 24140 89
* 441 5
= 24142 22220
imp 24143 89
all 24144
imp 24145 89
imp 24146 89
all 24147
* 571 5
= 24149 22231
imp 24150 89
all 24151
imp 24152 89
imp 24153 89
all 24154
imp 24155 89
imp 914 24156
imp 5684 24157
imp 20767 24158
imp 2252 24159
imp 7436 20813
imp 302 24161
all 24162
* 742 5
s 22256
= 24164 24165
imp 24166 89
all 24167
imp 24168 89
imp 24169 89
all 24170
imp 24171 89
imp 436 24172
imp 8333 24173
imp 24163 24174
imp 1473 24175
all 24176
= 59 747
imp 24178 89
all 24179
imp 24180 89
imp 421 24181
imp 302 24182
all 24183
* 775 5
* 20074 1
s 24186
= 24185 24187
imp 24188 89
all 24189
imp 24190 89
imp 24191 89
all 24192
imp 24193 89
imp 436 24194
imp 432 24195
imp 24184 24196
imp 2756 24197
all 24198
all 24199
spec 457 112 2540
spec 24200 17 24201
spec 24177 17 24202
spec 24160 5 24203
mp 417 24204 2540
mp 428 24205 2540
mp 8979 24206 9007
mp 797 24207 2540
* 22361 17
s 24209
= 22389 24210
imp 24211 89
all 24212
imp 24213 89
imp 18935 24214
all 24215
imp 24216 89
all 24217
imp 24218 89
= 7 846
imp 24220 89
all 24221
imp 24222 89
* 21012 1
* 21043 17
s 24225
= 24224 24226
imp 24227 89
all 24228
imp 24229 89
imp 24223 24230
all 24231
imp 24232 89
all 24233
imp 24234 89
* 127 24210
+ 24236 17
* 22361 24237
s 24238
= 22389 24239
imp 24240 89
all 24241
imp 24242 89
imp 18935 24243
all 24244
* 17 22220
+ 24246 1
spec 24233 24247 2540
* 775 1
= 24249 5
imp 24250 89
all 24251
imp 24252 89
s 22463
* 22086 24254
* 112 24254
+ 24256 5
* 20769 24257
s 24258
= 1 24239
* 22361 1
s 24261
* 127 24262
+ 24263 1
* 22361 24264
s 24265
* 22363 24262
= 24266 24267
* 21043 1
s 24269
* 5 24270
+ 24271 1
* 21043 24272
s 24273
* 21043 5
s 24275
* 24276 24270
= 24274 24277
all 24278
spec 468 20769 2540
spec 24279 112 24280
spec 24268 5 24281
refl 24259
law 24283
subst 24260 24259 24255 24282 24284
imp 2995 89
* 22363 24210
= 22389 24287
imp 24288 89
all 24289
imp 24290 89
* 21043 252
s 24292
= 24249 24293
imp 24294 89
all 24295
imp 24296 89
* 24293 5
= 24249 24298
imp 24299 89
all 24300
imp 24301 89
imp 24297 24302
= 22313 17
imp 24304 89
all 24305
imp 24306 89
= 22313 69
imp 24308 89
all 24309
imp 24310 89
imp 24307 24311
all 24312
* 193 569
s 24314
spec 322 24315 2540
spec 24313 22086 24316
spec 24303 24254 24317
= 24224 24293
imp 24319 89
all 24320
imp 24321 89
imp 6797 24322
spec 24323 1 2540
spec 209 127 21977
spec 325 1 2540
spec 324 127 24326
mp 18935 24327 2540
mp 2318 24325 24328
mp 24286 24329 2540
mp 1157 24324 24330
mp 22393 24318 24331
mp 24291 2540 24332
intro 24333
* 21043 112
s 24335
* 24293 24336
= 24224 24337
imp 24338 89
all 24339
imp 24340 89
subst 1770 1 127 2540 7108
* 846 747
s 24343
* 24344 1
= 24345 5
imp 24346 89
all 24347
imp 24348 89
* 24254 22086
= 1 24287
* 22363 1
* 1 22363
= 24352 24353
spec 66 22086 2540
spec 24354 24254 24355
refl 24255
law 24357
subst 24351 24255 24350 24356 24358
* 20044 1
= 24360 24210
imp 24361 89
all 24362
imp 24363 89
= 24345 24336
imp 24365 89
all 24366
imp 24367 89
* 24336 5
= 24345 24369
imp 24370 89
all 24371
imp 24372 89
imp 24368 24373
* 2614 780
s 24375
* 24376 1
= 24377 17
imp 24378 89
all 24379
imp 24380 89
= 24377 69
imp 24382 89
all 24383
imp 24384 89
imp 24381 24385
all 24386
spec 322 20015 2540
spec 24387 24254 24388
spec 24374 22086 24389
* 20015 17
= 24391 24254
spec 24362 17 2540
mp 24392 24393 2540
intro 24394
mp 24364 24390 24395
subst 24349 24350 24255 24359 24396
subst 24341 127 1 24342 24397
mp 24291 2540 24398
intro 24399
mp 24286 24334 24400
intro 24401
dne 24402
subst 24253 24255 24259 24285 24403
intro 24404
gen 24405
mp 24245 24248 24406
intro 24407
mp 24235 2540 24408
intro 24409
gen 24410
mp 24145 2540 24411
intro 24412
dne 24413
mp 24219 2540 24414
intro 24415
gen 24416
mp 24148 24208 24417
intro 24418
dne 24419
mp 24141 2540 24420
intro 24421
gen 24422
mp 24090 24130 24423
intro 24424
dne 24425
intro 24426
intro 24427
gen 24428
mp 24104 24126 24429
mp 24093 24096 24430
intro 24431
intro 24432
gen 24433
gen 24434
mp 500 24086 24435
intro 24436
* 17 16214
+ 24438 5
* 112 24439
s 24440
= 24441 1
* 17 17
* 5 24443
* 1 24444
+ 4759 2161
+ 24445 24446
+ 51 24447
s 406
* 24449 16214
= 1 24450
= 24450 1
+ 51 2161
+ 51 4759
* 24453 24454
+ 51 14230
* 24456 16248
= 24457 1
+ 24445 2161
+ 24454 24459
* 5 23211
+ 24461 14230
+ 16248 24462
= 24463 1
+ 4759 24459
+ 51 24465
+ 1943 24462
+ 51 24467
= 24468 289
+ 24461 1
+ 1943 24470
+ 1943 1
+ 24461 24472
= 24471 24473
+ 16252 8
+ 5 16253
= 24475 24476
all 24477
spec 34 4759 2540
spec 24478 24445 24479
spec 24474 2161 24480
refl 24466
law 24482
subst 24469 24465 24447 24481 24483
+ 16248 1
+ 51 24472
= 24485 24486
+ 4750 1
= 24488 5155
all 24489
spec 23 51 2540
spec 24490 4759 24491
spec 24487 24459 24492
subst 24464 24466 24448 24484 24493
* 51 24454
* 2161 24454
+ 24495 24496
* 51 16248
* 14230 16248
+ 24498 24499
= 24500 1
+ 24454 24496
+ 16248 24499
= 24503 24485
= 24499 1
+ 2161 24445
spec 18468 24445 18469
* 2161 4759
+ 23496 24508
* 14230 51
* 14230 1943
+ 24510 24511
= 24512 1
+ 2161 24508
+ 14230 24511
= 24515 14231
= 24511 1
* 1 24443
* 5 24518
* 5 23210
* 17 24520
= 24521 1
* 64 24443
spec 23505 24443 23506
* 59 24443
* 69 23210
* 1 23210
= 24526 24527
spec 66 5 2540
spec 11437 1 24529
refl 24525
law 24531
subst 24528 59 64 24530 24532
= 1 24526
* 148 1
* 112 59
= 24535 24536
all 24537
spec 86 5 2540
spec 24538 1 24539
spec 84 24443 24540
subst 24534 24525 24519 24541 24532
subst 24522 24525 24523 24533 24542
subst 24522 24523 24445 24524 24543
* 17 4759
* 5 24545
* 112 1943
* 17 24547
= 24548 70
= 24547 1
* 4759 17
* 1943 1
* 5 311
= 24552 24553
spec 85 17 15184
spec 24554 17 24555
* 70 17
* 148 112
= 24558 1127
refl 24557
law 24560
subst 24559 70 4759 11441 24561
= 1 24558
spec 17067 1 17068
spec 24537 17 24564
subst 24563 24557 24545 24565 24561
subst 24550 24557 24551 24562 24566
subst 24550 24551 24518 24556 24567
refl 24546
law 24569
subst 24549 24545 24518 24568 24570
* 17 311
= 23523 24572
spec 24538 17 24539
spec 24573 4759 24574
subst 24517 24546 24519 24571 24575
subst 24517 24519 24445 24544 24576
refl 24514
law 24578
subst 24516 24508 24445 24577 24579
+ 1 24511
= 24512 24581
spec 53 2161 2540
refl 24509
law 24584
subst 24582 23496 2161 24583 24585
subst 24513 24514 24506 24580 24586
* 14230 289
+ 24510 23523
= 24588 24589
* 11599 8
* 11599 5
+ 24592 23434
= 24591 24593
all 24594
spec 74 2161 2540
spec 24595 51 24596
spec 24590 4759 24597
subst 24505 24509 24506 24587 24598
subst 24505 24506 24459 24507 24599
refl 24502
law 24601
subst 24504 24496 24459 24600 24602
+ 1 24499
= 24500 24604
= 24498 1
* 51 51
* 51 4759
+ 24607 24608
* 51 1943
+ 24607 24610
= 24611 1
+ 51 24608
+ 51 24610
= 24614 289
spec 56 4759 2540
refl 24613
law 24617
subst 24615 24608 4759 24616 24618
+ 1 24610
= 24611 24620
spec 56 51 2540
refl 24609
law 24623
subst 24621 24607 51 24622 24624
subst 24612 24613 24454 24619 24625
* 51 289
+ 24607 55
= 24627 24628
spec 23971 51 23972
spec 24629 4759 24630
subst 24606 24609 24454 24626 24631
refl 24497
law 24633
subst 24605 24495 24454 24632 24634
subst 24501 24502 24460 24603 24635
* 24456 1
+ 55 23523
= 24637 24638
spec 4754 2161 4755
spec 24639 24454 24640
subst 24458 24497 24460 24636 24641
subst 24458 24460 24448 24494 24642
* 24453 459
* 24456 16214
= 24645 24637
= 16214 1
+ 4759 51
+ 1 1943
= 24472 24649
spec 15 4759 2540
spec 24650 51 24651
s 4759
= 1 16251
= 16251 1
+ 4759 0
s 24656
= 16270 193
add0 4759
law 24659
refl 24657
law 24661
subst 24658 24656 4759 24660 24662
addS 4759 0
law 24664
subst 24655 24657 24653 24663 24665
refl 24648
law 24667
subst 24654 24648 24653 24666 24668
= 16214 193
refl 459
law 24671
subst 24670 70 4759 11441 24672
subst 24647 24653 24648 24669 24673
subst 24647 24648 24454 24652 24674
refl 24644
law 24676
subst 24646 459 24454 24675 24677
* 1 16214
= 24450 24679
= 24449 1
+ 2161 51
spec 18468 51 18469
s 2161
+ 14230 51
= 1 24685
= 24685 1
+ 2161 0
s 24688
+ 14230 0
s 24690
= 24691 193
add0 2161
law 24693
refl 24689
law 24695
subst 24692 24688 2161 24694 24696
addS 2161 0
law 24698
subst 24687 24689 24684 24697 24699
refl 24682
law 24701
subst 24686 24682 24684 24700 24702
= 24449 193
refl 464
law 24705
subst 24704 69 2161 18461 24706
subst 24681 24684 24682 24703 24707
subst 24681 24682 24453 24683 24708
refl 465
law 24710
subst 24680 464 24453 24709 24711
subst 24452 24644 24455 24678 24712
subst 24452 24455 24448 24643 24713
subst 24451 465 24448 24714 24711
+ 24447 51
+ 1943 14230
+ 24461 24717
+ 24718 51
= 24719 1
+ 51 24446
+ 24445 24721
+ 24461 289
+ 51 24470
= 24723 24724
* 17 23233
+ 24726 8
+ 24726 1
+ 5 24728
= 24727 24729
all 24730
spec 34 24445 2540
spec 24731 51 24732
spec 24725 24446 24733
+ 24446 51
+ 24445 24735
+ 24717 51
+ 24461 24737
= 24738 24470
= 24737 1
+ 4759 24453
+ 1943 289
= 24742 24486
spec 24478 51 24479
spec 24743 2161 24744
+ 4759 24682
+ 1943 24685
= 24747 24472
refl 24746
law 24749
subst 24748 24682 24453 24683 24750
+ 24717 1
+ 1943 14231
= 24752 24753
+ 16252 5
+ 24755 1
= 24756 24475
all 24757
spec 23 4759 2540
spec 24758 2161 24759
spec 24754 51 24760
subst 24740 24746 24741 24751 24761
subst 24740 24741 24721 24745 24762
refl 24736
law 24764
subst 24739 24735 24721 24763 24765
+ 24718 1
+ 24461 24752
= 24767 24768
+ 24726 5
+ 24770 1
= 24771 24727
all 24772
spec 23 24445 2540
spec 24773 24446 24774
spec 24769 51 24775
subst 24720 24736 24722 24766 24776
subst 24720 24722 24448 24734 24777
s 24447
= 1 24719
+ 24447 0
s 24781
+ 24718 0
s 24783
= 24784 193
add0 24447
law 24786
refl 24782
law 24788
subst 24785 24781 24447 24787 24789
addS 24447 0
law 24791
subst 24720 24782 24779 24790 24792
refl 24716
law 24794
subst 24780 24716 24779 24793 24795
= 24441 193
= 24440 1
* 1 2161
+ 24799 5
+ 1 24800
* 17 24801
* 5 14230
+ 24803 17
+ 5 24804
* 112 24805
= 24806 1
* 17 24800
+ 70 24808
* 112 24804
+ 148 24810
= 24811 1
+ 4759 24808
+ 1943 24810
= 24814 24472
= 24810 1
* 17 24799
+ 24817 69
* 112 24803
+ 24819 406
= 24820 1
+ 24445 69
+ 24461 406
= 24823 24470
refl 24822
law 24825
subst 24824 69 2161 18461 24826
= 24820 18570
= 24819 1
* 17 2161
* 1 24830
* 5 23868
= 24832 59
= 23868 1
* 2161 17
spec 24573 17 24574
* 69 17
= 23874 1127
refl 24837
law 24839
subst 24838 69 2161 18461 24840
= 1 23874
* 406 1
* 112 70
= 24843 24844
spec 17067 5 17068
spec 24845 17 24846
subst 24842 24837 24830 24847 24840
subst 24834 24837 24835 24841 24848
subst 24834 24835 24444 24836 24849
refl 24831
law 24851
subst 24833 24830 24444 24850 24852
* 4759 2161
spec 24554 2161 24555
* 70 2161
* 148 14230
= 24857 23209
refl 24856
law 24859
subst 24858 70 4759 11441 24860
= 1 24857
spec 24537 2161 24564
subst 24862 24856 24817 24863 24860
subst 24829 24856 24854 24861 24864
subst 24829 24854 24831 24855 24865
subst 24829 24831 24445 24853 24866
refl 24818
law 24868
subst 24828 24817 24445 24867 24869
subst 24821 24822 24459 24827 24870
+ 24803 1
* 112 24872
+ 24819 311
= 24873 24874
spec 7635 24799 7636
spec 24875 5 24876
subst 24816 24818 24459 24871 24877
refl 24813
law 24879
subst 24815 24808 24459 24878 24880
+ 1 24810
= 24811 24882
refl 24809
law 24884
subst 24883 70 4759 11441 24885
subst 24812 24813 24465 24881 24886
spec 7635 1 7636
spec 22642 24800 24888
subst 24807 24809 24465 24887 24889
subst 24807 24465 24447 24481 24890
= 24440 311
= 24439 1
+ 24800 1
+ 24804 5
= 24895 1
+ 24799 13
+ 24803 8
+ 5 24872
= 24898 24899
* 17 11599
+ 24901 8
+ 24901 1
+ 5 24903
= 24902 24904
all 24905
spec 34 24799 2540
spec 24906 1 24907
spec 24900 5 24908
+ 24799 8
+ 24803 18
= 24911 24872
refl 24910
law 24913
subst 24912 8 13 22817 24914
+ 24804 1
+ 24803 25
= 24916 24917
+ 24901 5
+ 24919 1
= 24920 24902
all 24921
spec 23 24799 2540
spec 24922 5 24923
spec 24918 1 24924
subst 24896 24910 24897 24915 24925
subst 24896 24897 24801 24909 24926
= 24439 13
= 24438 1
* 5 24454
* 17 16248
= 24931 1
+ 5 24799
spec 16719 24799 16720
* 5 4759
+ 22627 24935
* 17 1943
+ 7611 24937
= 24938 1
+ 5 24935
+ 17 24937
= 24941 25
= 24937 1
* 64 17
spec 23505 17 23506
* 59 17
* 69 112
= 24947 1127
refl 24946
law 24949
subst 24948 59 64 24530 24950
= 1 24947
spec 84 17 24540
subst 24952 24946 24935 24953 24950
subst 24943 24946 24944 24951 24954
subst 24943 24944 24799 24945 24955
refl 24940
law 24957
subst 24942 24935 24799 24956 24958
+ 1 24937
= 24938 24960
refl 24936
law 24962
subst 24961 22627 5 14991 24963
subst 24939 24940 24933 24959 24964
spec 22658 4759 22659
subst 24932 24936 24933 24965 24966
subst 24932 24933 24800 24934 24967
= 24438 70
refl 460
law 24970
subst 24969 459 24454 24675 24971
subst 24929 24930 24800 24968 24972
refl 461
law 24974
subst 24928 460 24800 24973 24975
subst 24893 24894 24801 24927 24976
refl 462
law 24978
subst 24892 461 24801 24977 24979
subst 24798 24802 24447 24891 24980
refl 463
law 24982
subst 24797 462 24447 24981 24983
subst 24442 24779 24716 24796 24984
subst 24442 24716 24448 24778 24985
subst 24442 24448 465 24715 24986
gen 24987
gen 24988
gen 24989
mp 469 24437 24990
intro 24991
* 19411 5
* 20015 1
s 24994
= 24993 24995
imp 24996 89
all 24997
imp 24998 89
imp 24999 89
all 25000
imp 25001 89
= 58 252
imp 25003 89
all 25004
spec 20766 193 2540
spec 293 1 2540
mp 293 25006 25007
imp 692 186
imp 7264 25009
spec 5354 17 5355
spec 25010 112 25011
+ 193 5
= 25013 17
spec 478 5 2540
+ 6 17
= 25016 1
+ 51 13
+ 168 5
= 1 25019
= 25019 1
+ 15252 5
= 25022 1
+ 51 18
= 25024 289
refl 5155
law 25026
subst 25025 8 13 22817 25027
+ 15252 1
+ 51 25
= 25029 25030
spec 24490 5 24491
spec 25031 1 25032
subst 25023 5155 25018 25028 25033
= 25019 13
refl 7
law 25036
subst 25035 6 4750 16736 25037
subst 25021 24488 25018 25034 25038
subst 25020 7 25018 25039 25037
+ 289 5
spec 24490 1 24491
spec 24489 5 25042
= 25016 42
refl 25013
law 25045
subst 25044 193 289 11382 25046
subst 25017 25041 25018 25043 25047
subst 25017 25018 7 25040 25048
subst 25017 7 17 2540 25049
mp 25014 25015 25050
intro 25051
mp 480 25012 25052
mp 8250 25053 2540
mp 914 25008 25054
* 20903 5
s 24360
= 25056 25057
imp 25058 89
all 25059
imp 25060 89
imp 25061 89
all 25062
imp 25063 89
* 19411 1
* 19410 19410
* 19410 25066
s 25067
= 25065 25068
imp 25069 89
all 25070
= 289 19410
imp 25072 89
all 25073
imp 25074 89
spec 404 437 2540
= 289 625
imp 25077 89
all 25078
imp 25079 89
imp 302 25080
imp 17528 25081
spec 309 168 2540
spec 25082 252 25083
mp 10668 25084 22199
mp 1473 25085 2540
mp 25075 25076 25086
* 620 747
s 25088
* 25089 5
s 24345
= 25090 25091
imp 25092 89
all 25093
imp 25094 89
imp 25095 89
all 25096
imp 25097 89
* 618 20902
* 16177 25099
+ 25100 5
* 20903 25101
= 25102 25057
imp 25103 89
all 25104
imp 25105 89
* 356 19410
* 8569 25107
+ 25108 1
spec 25096 25109 2540
* 19411 25109
* 20015 25108
s 25112
= 25111 25113
spec 25104 25108 2540
= 25102 1
* 19411 25108
+ 25117 25065
* 20903 25100
+ 25119 25056
= 25120 1
+ 25117 25068
* 20902 20902
* 20902 25123
s 25124
+ 25119 25125
= 25126 1
* 570 25108
s 25128
+ 25117 25129
* 19953 25100
s 25131
+ 25119 25132
= 25133 1
+ 19411 570
* 25135 25108
s 25136
+ 20903 19953
* 25138 25100
s 25139
* 1 25100
s 25141
= 25140 25142
= 1 20044
= 20044 1
+ 356 168
* 25146 569
s 25147
+ 618 356
* 25149 576
s 25150
= 25151 1
+ 19410 570
s 25153
= 1 25138
+ 20903 1
+ 20902 1
s 25157
= 25156 25158
spec 11 19410 2540
spec 25159 570 25160
refl 25135
law 25162
subst 25155 25135 25154 25161 25163
= 25151 193
* 25149 1
+ 628 361
= 25166 25167
+ 620 5
* 25169 1
+ 21477 59
= 25170 25171
all 25172
spec 80 356 2540
spec 25173 168 25174
spec 25168 569 25175
refl 25148
law 25177
subst 25165 25147 25153 25176 25178
subst 25152 25154 25135 25164 25179
s 15078
= 20044 25181
+ 356 17
s 25183
= 1 25149
addS 356 17
law 25186
refl 25146
law 25188
subst 25185 25146 25184 25187 25189
= 620 193
+ 618 112
= 1 25192
refl 25183
law 25194
subst 25193 25183 127 2540 25195
refl 618
law 25197
subst 25191 127 25183 25196 25198
subst 22790 25184 25146 25190 25199
refl 20015
law 25201
subst 25182 618 25146 25200 25202
subst 25145 25148 25135 25180 25203
subst 25144 20015 25135 25204 25202
refl 25137
law 25206
subst 25143 25135 20015 25205 25207
+ 25117 25128
s 25209
+ 25119 25131
s 25211
= 25212 193
= 1 25139
* 25138 1
* 20903 1
* 19953 1
+ 25216 25217
= 25215 25218
+ 25089 5
* 25220 1
* 25089 1
+ 25222 59
= 25221 25223
all 25224
spec 80 19411 2540
spec 25225 570 25226
spec 25219 25108 25227
refl 25136
law 25229
subst 25214 25136 25209 25228 25230
refl 25210
law 25232
subst 25213 25209 25136 25231 25233
addS 25117 25128
law 25235
subst 25134 25210 25137 25234 25236
subst 25134 25137 25113 25208 25237
+ 25119 193
= 25126 25239
= 1 25131
= 25131 1
* 168 8569
* 569 25107
* 25243 25244
* 576 25099
* 1 25246
= 25247 25124
* 356 16177
= 1 25249
= 25249 1
* 356 17589
* 356 17
* 618 25253
= 25254 628
refl 25252
law 25256
subst 25255 17589 569 2540 25257
+ 24803 1943
+ 2161 25259
+ 5 25260
= 1 25254
= 25254 1
+ 5 2161
* 5615 25264
* 15307 23213
= 25266 1
+ 25264 25259
+ 23213 1
+ 17 14231
= 25269 25270
spec 22541 2161 22542
spec 25271 25259 25272
* 51 25264
* 112 25264
+ 25274 25275
* 51 23213
* 127 23213
+ 25277 25278
= 25279 1
+ 25264 25275
+ 23213 25278
= 25282 25269
= 25278 1
+ 1943 24803
spec 16255 24803 16256
* 112 2161
+ 148 25287
* 127 14230
+ 146 25289
= 25290 1
+ 1943 25287
+ 16252 25289
= 25293 16253
= 25289 1
* 5 406
* 17 1148
= 25297 70
refl 25296
law 25299
subst 25298 406 14230 23575 25300
* 1943 17
* 16252 1
* 17 7265
= 25303 25304
spec 24538 112 24539
spec 25305 17 25306
* 148 17
* 146 112
= 25309 1127
refl 25308
law 25311
subst 25310 148 1943 16259 25312
= 1 25309
* 146 1
* 127 70
= 25315 25316
spec 15202 5 15203
spec 25317 17 25318
subst 25314 25308 25287 25319 25312
subst 25295 25308 25302 25313 25320
subst 25295 25302 25296 25307 25321
subst 25295 25296 24803 25301 25322
refl 25292
law 25324
subst 25294 25287 24803 25323 25325
+ 1 25289
= 25290 25327
refl 25288
law 25329
subst 25328 148 1943 16259 25330
subst 25291 25292 25285 25326 25331
* 127 25
+ 146 7265
= 25333 25334
* 252 8
+ 7980 9728
= 25336 25337
all 25338
spec 74 112 2540
spec 25339 5 25340
spec 25335 2161 25341
subst 25284 25288 25285 25332 25342
subst 25284 25285 25259 25286 25343
refl 25281
law 25345
subst 25283 25275 25259 25344 25346
+ 1 25278
= 25279 25348
= 25277 1
* 51 2161
+ 218 25351
+ 4731 23947
= 25353 1
+ 5 25351
+ 17 23947
= 25356 25
spec 56 2161 2540
refl 25355
law 25359
subst 25357 25351 2161 25358 25360
+ 1 23947
= 25353 25362
refl 25352
law 25364
subst 25363 218 5 4737 25365
subst 25354 25355 25264 25361 25366
spec 23967 2161 23973
subst 25350 25352 25264 25367 25368
refl 25276
law 25370
subst 25349 25274 25264 25369 25371
subst 25280 25281 25268 25347 25372
spec 16414 25264 16415
subst 25267 25276 25268 25373 25374
subst 25267 25268 25261 25273 25375
* 5615 17589
* 15307 25253
= 25378 16412
= 25253 1
* 15252 5
* 5615 17
= 25382 1
+ 218 69
+ 4731 406
= 25385 1
+ 5 69
+ 17 406
= 25388 25
refl 25387
law 25390
subst 25389 69 2161 18461 25391
= 25385 18570
refl 25384
law 25394
subst 25393 218 5 4737 25395
subst 25386 25387 25264 25392 25396
= 24041 24044
spec 4754 17 4755
spec 25398 5 25399
subst 25383 25384 25264 25397 25400
= 25253 4759
refl 17589
law 25403
subst 25402 168 15252 15297 25404
subst 25380 25381 25264 25401 25405
refl 25377
law 25407
subst 25379 17589 25264 25406 25408
* 1 25253
= 25254 25410
subst 25411 356 5615 5650 25257
subst 25263 25377 25265 25409 25412
subst 25263 25265 25261 25376 25413
subst 25262 25252 25261 25414 25257
* 15252 16391
+ 17 16252
* 5615 25417
= 25418 1
+ 2161 24803
+ 16391 25420
+ 14230 24901
+ 25417 25422
= 25423 1
+ 1943 25420
+ 5 25425
+ 16252 25422
+ 17 25427
= 25428 25
= 25427 1
+ 2161 25285
+ 16252 24901
+ 14230 25432
= 25433 14231
refl 25431
law 25435
subst 25434 25285 25259 25286 25436
+ 16252 14231
+ 14230 16253
= 25438 25439
+ 854 8
+ 5 17110
= 25441 25442
all 25443
spec 34 1943 2540
spec 25444 2161 25445
spec 25440 24803 25446
subst 25430 25431 25260 25437 25447
refl 25426
law 25449
subst 25429 25425 25260 25448 25450
+ 25417 1
+ 17 16253
= 25452 25453
spec 22541 1943 22542
spec 25454 25420 25455
subst 25424 25426 25261 25451 25456
* 51 16391
* 17 16391
+ 25458 25459
* 51 25417
* 112 25417
+ 25461 25462
= 25463 1
+ 16391 25459
+ 25417 25462
= 25466 25452
= 25462 1
+ 69 24937
* 112 16252
+ 406 25470
= 25471 1
+ 2161 24937
+ 14230 25470
= 25474 14231
= 25470 1
* 2161 112
spec 24573 112 24574
* 406 127
= 25479 15188
refl 24947
law 25481
subst 25480 69 2161 18461 25482
= 1 25479
spec 24845 112 24846
subst 25484 24947 24937 25485 25482
subst 25476 24947 25477 25483 25486
subst 25476 25477 24803 25478 25487
refl 25473
law 25489
subst 25475 24937 24803 25488 25490
+ 1 25470
= 25471 25492
refl 25469
law 25494
subst 25493 69 2161 18461 25495
subst 25472 25473 25420 25491 25496
* 112 25
+ 406 311
= 25498 25499
spec 7635 5 7636
spec 25500 1943 25501
subst 25468 25469 25420 25497 25502
refl 25465
law 25504
subst 25467 25459 25420 25503 25505
+ 1 25462
= 25463 25507
= 25461 1
+ 218 24610
* 51 16252
+ 4731 25511
= 25512 1
+ 5 24610
+ 17 25511
= 25515 25
spec 56 1943 2540
refl 25514
law 25518
subst 25516 24610 1943 25517 25519
+ 1 25511
= 25512 25521
refl 25510
law 25523
subst 25522 218 5 4737 25524
subst 25513 25514 16391 25520 25525
spec 23967 1943 23973
subst 25509 25510 16391 25526 25527
refl 25460
law 25529
subst 25508 25458 16391 25528 25530
subst 25464 25465 25421 25506 25531
spec 25398 16391 25399
subst 25419 25460 25421 25532 25533
subst 25419 25421 25261 25457 25534
* 15252 8569
* 5615 16177
= 25537 24041
refl 25536
law 25539
subst 25538 8569 16391 16422 25540
* 1 16177
= 25249 25542
refl 25243
law 25544
subst 25543 168 15252 15297 25545
subst 25251 25536 25416 25541 25546
subst 25251 25416 25261 25535 25547
subst 25251 25261 25252 25415 25548
subst 25251 25252 19410 25258 25549
subst 25250 25243 19410 25550 25545
* 20902 1
= 25552 25124
= 1 25246
= 25246 1
* 569 356
* 25556 19410
* 576 618
* 25558 20902
* 1 20902
= 25559 25560
= 16935 15078
spec 66 569 2540
spec 25562 356 25563
refl 25557
law 25565
subst 25561 25556 19410 25564 25566
= 1 25559
* 25558 1
* 576 628
= 25569 25570
* 2784 1
* 747 59
= 25572 25573
all 25574
spec 86 569 2540
spec 25575 356 25576
spec 25571 19410 25577
subst 25568 25557 25244 25578 25566
subst 25555 25557 25066 25567 25579
refl 25244
law 25581
subst 25554 25244 25066 25580 25582
refl 25067
law 25584
subst 25553 25066 25244 25583 25585
subst 25248 19410 25243 25551 25586
* 16177 1
* 19953 25588
* 25249 16935
= 25589 25590
* 19999 59
* 747 1
* 625 25593
= 25592 25594
all 25595
* 17843 59
* 1100 70
= 25597 25598
all 25599
all 25600
spec 412 168 2540
spec 25601 569 25602
spec 25596 8569 25603
spec 25591 25107 25604
subst 25242 25245 25067 25587 25605
refl 25128
law 25607
subst 25241 25128 25067 25606 25608
refl 25122
law 25610
subst 25240 25067 25128 25609 25611
subst 25127 25130 25113 25238 25612
+ 25119 1
= 25120 25614
refl 25118
law 25616
subst 25615 25065 25068 2540 25617
subst 25121 25122 25113 25613 25618
+ 25100 1
* 20903 25620
+ 25119 25216
= 25621 25622
* 25089 8
+ 25090 25222
= 25624 25625
all 25626
spec 74 19411 2540
spec 25627 25108 25628
spec 25623 1 25629
subst 25116 25118 25113 25619 25630
mp 25114 25115 25631
intro 25632
mp 25106 25110 25633
intro 25634
mp 25098 2540 25635
intro 25636
gen 25637
mp 25071 25087 25638
intro 25639
dne 25640
mp 25064 2540 25641
intro 25642
gen 25643
mp 25005 25055 25644
intro 25645
dne 25646
mp 25002 2540 25647
intro 25648
gen 25649
mp 435 2540 25650
intro 25651
dne 25652
intro 25653
intro 25654
intro 25655
intro 25656
gen 25657
gen 25658
gen 25659
gen 25660
mp 458 24992 25661
intro 25662
* 1148 69
= 25664 1
* 112 83
* 112 69
* 127 25667
= 25668 1
* 112 23504
* 146 148
= 1 25671
spec 25317 70 25318
refl 408
law 25674
subst 25672 408 25670 25673 25675
= 25668 7265
= 25667 1
* 17 148
= 1 25679
= 25679 1
= 25679 70
refl 23504
law 25683
subst 25682 70 4759 11441 25684
subst 25681 24935 24799 24956 25685
subst 25680 23504 24799 25686 25684
* 17 64
= 25287 1
* 1 69
= 25296 59
refl 25690
law 25692
subst 25691 69 2161 18461 25693
* 4759 5
spec 24554 5 24555
* 70 5
= 25308 4759
refl 25697
law 25699
subst 25698 70 4759 11441 25700
= 1 25308
spec 24537 5 24564
subst 25702 25697 25688 25703 25700
subst 25689 25697 25695 25701 25704
subst 25689 25695 25690 25696 25705
subst 25689 25690 24799 25694 25706
= 25667 311
refl 83
law 25709
subst 25708 59 64 24530 25710
subst 25678 25688 24799 25707 25711
subst 25678 24799 23504 25687 25712
refl 25666
law 25714
subst 25677 83 23504 25713 25715
subst 25669 25670 408 25676 25716
spec 23883 59 23884
subst 25665 25666 408 25717 25718
gen 25719
gen 25720
gen 25721
gen 25722
mp 413 25663 25723
intro 25724
* 17 24443
s 25726
= 17592 25727
imp 25728 89
all 25729
imp 25730 89
s 59
* 6 25732
= 25733 399
spec 25729 25732 2540
s 64
* 193 25736
* 1 1
* 1 25738
s 25739
= 25737 25740
* 6 5
s 25742
* 10534 25743
= 25744 1
+ 25738 25739
+ 25738 25746
+ 25738 25747
+ 1 25748
+ 1 25749
+ 1 25750
+ 51 25751
+ 51 25752
* 193 193
* 193 25754
s 25755
* 6 6
* 6 25757
s 25758
= 1 25759
= 25759 1
+ 25752 51
+ 397 398
+ 397 25763
+ 397 25764
+ 5 25765
+ 5 25766
+ 5 25767
+ 51 25768
+ 25769 51
= 25770 1
+ 25751 51
+ 51 25772
+ 25768 51
+ 51 25774
= 25775 289
= 25774 1
+ 51 25750
+ 1 25778
spec 5156 25750 5158
+ 25750 51
+ 1 25781
+ 25767 51
+ 5 25783
= 25784 8
= 25783 1
+ 51 25749
+ 1 25787
spec 5156 25749 5158
+ 25749 51
+ 1 25790
+ 25766 51
+ 5 25792
= 25793 8
= 25792 1
+ 51 25748
+ 1 25796
spec 5156 25748 5158
+ 25748 51
+ 1 25799
+ 25765 51
+ 5 25801
= 25802 8
= 25801 1
+ 51 25747
+ 25738 25805
+ 397 289
+ 397 1
+ 51 25808
= 25807 25809
+ 24443 8
+ 24443 1
+ 5 25812
= 25811 25813
all 25814
spec 34 25738 2540
spec 25815 51 25816
spec 25810 25747 25817
+ 25747 51
+ 25738 25819
+ 25764 51
+ 397 25821
= 25822 25808
= 25821 1
+ 51 25746
+ 25738 25825
spec 25810 25746 25817
+ 25746 51
+ 25738 25828
+ 25763 51
+ 397 25830
= 25831 25808
= 25830 1
+ 51 25739
+ 25738 25834
spec 25810 25739 25817
+ 25739 51
+ 25738 25837
+ 398 51
+ 397 25839
= 25840 25808
+ 398 1
+ 1 398
= 25842 25843
spec 15 25739 2540
spec 25844 51 25845
refl 25838
law 25847
subst 25841 25837 25834 25846 25848
+ 25763 1
+ 397 25842
= 25850 25851
+ 24443 5
+ 25853 1
= 25854 25811
all 25855
spec 23 25738 2540
spec 25856 25739 25857
spec 25852 51 25858
subst 25833 25838 25835 25849 25859
subst 25833 25835 25825 25836 25860
refl 25829
law 25862
subst 25832 25828 25825 25861 25863
+ 25764 1
+ 397 25850
= 25865 25866
spec 25856 25746 25857
spec 25867 51 25868
subst 25824 25829 25826 25864 25869
subst 25824 25826 25805 25827 25870
refl 25820
law 25872
subst 25823 25819 25805 25871 25873
+ 25765 1
+ 397 25865
= 25875 25876
spec 25856 25747 25857
spec 25877 51 25878
subst 25804 25820 25806 25874 25879
subst 25804 25806 25796 25818 25880
refl 25800
law 25882
subst 25803 25799 25796 25881 25883
+ 25766 1
+ 5 25875
= 25885 25886
spec 22 25748 5173
spec 25887 51 25888
subst 25795 25800 25797 25884 25889
subst 25795 25797 25787 25798 25890
refl 25791
law 25892
subst 25794 25790 25787 25891 25893
+ 25767 1
+ 5 25885
= 25895 25896
spec 22 25749 5173
spec 25897 51 25898
subst 25786 25791 25788 25894 25899
subst 25786 25788 25778 25789 25900
refl 25782
law 25902
subst 25785 25781 25778 25901 25903
+ 25768 1
+ 5 25895
= 25905 25906
spec 22 25750 5173
spec 25907 51 25908
subst 25777 25782 25779 25904 25909
subst 25777 25779 25752 25780 25910
refl 25773
law 25912
subst 25776 25772 25752 25911 25913
+ 25769 1
+ 51 25905
= 25915 25916
spec 24490 25751 24491
spec 25917 51 25918
subst 25771 25773 25753 25914 25919
s 25752
= 1 25770
+ 25752 0
s 25923
+ 25769 0
s 25925
= 25926 193
add0 25752
law 25928
refl 25924
law 25930
subst 25927 25923 25752 25929 25931
addS 25752 0
law 25933
subst 25771 25924 25921 25932 25934
refl 25762
law 25936
subst 25922 25762 25921 25935 25937
= 25759 193
= 25758 1
+ 1 25738
+ 1 25941
+ 51 25942
* 289 25943
+ 5 397
+ 5 25945
+ 51 25946
* 4750 25947
= 25948 1
+ 1 25747
+ 25943 25950
+ 5 25764
+ 25947 25952
= 25953 1
+ 25942 25950
+ 51 25955
+ 25946 25952
+ 51 25957
= 25958 289
= 25957 1
+ 25941 25950
+ 1 25961
+ 25945 25952
+ 5 25963
= 25964 8
= 25963 1
+ 25738 25950
+ 1 25967
+ 397 25952
+ 5 25969
= 25970 8
+ 397 8
+ 5 25808
= 25972 25973
spec 25815 1 25816
spec 25974 25747 25975
refl 25968
law 25977
subst 25971 25967 25749 25976 25978
+ 25945 1
= 25980 25973
spec 22 25738 5173
spec 25981 25950 25982
subst 25966 25968 25750 25979 25983
refl 25962
law 25985
subst 25965 25961 25750 25984 25986
+ 25946 1
+ 5 25980
= 25988 25989
spec 22 25941 5173
spec 25990 25950 25991
subst 25960 25962 25751 25987 25992
refl 25956
law 25994
subst 25959 25955 25751 25993 25995
+ 25947 1
+ 51 25988
= 25997 25998
spec 24490 25942 24491
spec 25999 25950 26000
subst 25954 25956 25752 25996 26001
* 51 25943
* 1 25943
+ 26003 26004
* 51 25947
* 5 25947
+ 26006 26007
= 26008 1
+ 25943 26004
+ 25947 26007
= 26011 25997
= 26007 1
* 1 25942
+ 52 26014
* 5 25946
+ 22627 26016
= 26017 1
+ 1 26014
+ 5 26016
= 26020 8
= 26016 1
* 1 25941
+ 25738 26023
* 5 25945
+ 397 26025
= 26026 25808
* 5 8
+ 397 59
= 26028 26029
spec 73 1 22679
spec 26030 25738 26031
refl 26024
law 26033
subst 26027 26023 25746 26032 26034
spec 26030 25941 26031
subst 26022 26024 25747 26035 26036
refl 26019
law 26038
subst 26021 26014 25747 26037 26039
+ 1 26016
= 26017 26041
refl 26015
law 26043
subst 26042 52 1 22687 26044
subst 26018 26019 25950 26040 26045
spec 22694 25942 22695
subst 26013 26015 25950 26046 26047
refl 26010
law 26049
subst 26012 26004 25950 26048 26050
+ 1 26007
= 26008 26052
= 26006 1
* 51 25942
+ 24607 26055
* 51 25946
+ 24607 26057
= 26058 1
+ 51 26055
+ 51 26057
= 26061 289
= 26057 1
* 51 25941
+ 55 26064
* 51 25945
+ 218 26066
= 26067 1
+ 1 26064
+ 5 26066
= 26070 8
= 26066 1
* 51 25738
+ 55 26073
* 51 397
+ 218 26075
= 26076 1
+ 1 26073
+ 5 26075
= 26079 8
spec 56 25738 2540
refl 26078
law 26082
subst 26080 26073 25738 26081 26083
+ 1 26075
= 26076 26085
refl 26074
law 26087
subst 26086 55 1 5184 26088
subst 26077 26078 25941 26084 26089
spec 23971 1 23972
spec 23970 25738 26091
subst 26072 26074 25941 26090 26092
refl 26069
law 26094
subst 26071 26064 25941 26093 26095
+ 1 26066
= 26067 26097
refl 26065
law 26099
subst 26098 55 1 5184 26100
subst 26068 26069 25942 26096 26101
spec 23970 25941 26091
subst 26063 26065 25942 26102 26103
refl 26060
law 26105
subst 26062 26055 25942 26104 26106
+ 1 26057
= 26058 26108
refl 26056
law 26110
subst 26109 24607 51 24622 26111
subst 26059 26060 25943 26107 26112
spec 24629 25942 24630
subst 26054 26056 25943 26113 26114
refl 26005
law 26116
subst 26053 26003 25943 26115 26117
subst 26009 26010 25951 26051 26118
spec 4754 1 4755
spec 4753 25943 26120
subst 25949 26005 25951 26119 26121
subst 25949 25951 25752 26002 26122
* 289 25754
* 4750 25757
= 26125 4751
= 25757 1
* 289 289
* 4750 4750
= 26129 1
+ 289 25941
spec 24489 25941 25042
* 1 289
+ 24627 26133
* 51 4750
* 5 4750
+ 26135 26136
= 26137 1
+ 289 26133
+ 4750 26136
= 26140 24488
= 26136 1
+ 52 25738
+ 22627 397
+ 1 397
= 26144 26145
refl 26143
law 26147
subst 26146 52 1 22687 26148
spec 22694 1 22695
subst 26142 26143 25941 26149 26150
refl 26139
law 26152
subst 26141 26133 25941 26151 26153
+ 1 26136
= 26137 26155
= 26135 1
+ 24607 218
= 26158 1
+ 51 55
+ 51 218
= 26161 289
refl 26160
law 26163
subst 26162 55 1 5184 26164
= 26158 5188
refl 24628
law 26167
subst 26166 24607 51 24622 26168
subst 26159 26160 289 26165 26169
spec 24629 1 24630
subst 26157 24628 289 26170 26171
refl 26134
law 26173
subst 26156 24627 289 26172 26174
subst 26138 26139 26131 26154 26175
spec 4753 289 26120
subst 26130 26134 26131 26176 26177
subst 26130 26131 25943 26132 26178
* 289 193
* 4750 6
= 26181 4751
refl 26180
law 26183
subst 26182 193 289 11382 26184
* 1 6
= 25757 26186
refl 25754
law 26188
subst 26187 193 289 11382 26189
subst 26127 26180 26128 26185 26190
subst 26127 26128 25943 26179 26191
refl 26124
law 26193
subst 26126 25754 25943 26192 26194
* 1 25757
= 25758 26196
refl 25755
law 26198
subst 26197 193 289 11382 26199
subst 25940 26124 25944 26195 26200
subst 25940 25944 25752 26123 26201
refl 25756
law 26203
subst 25939 25755 25752 26202 26204
subst 25761 25921 25762 25938 26205
subst 25761 25762 25753 25920 26206
subst 25760 25756 25753 26207 26204
+ 51 289
+ 51 25941
* 26209 26210
+ 51 4750
+ 51 25945
* 26212 26213
= 26214 1
+ 1 25950
+ 51 26216
+ 26210 26217
+ 5 25952
+ 51 26219
+ 26213 26220
= 26221 1
+ 25941 26217
+ 51 26223
+ 25945 26220
+ 51 26225
= 26226 289
= 26225 1
+ 25738 26217
+ 1 26229
+ 397 26220
+ 5 26231
= 26232 8
= 26231 1
+ 25738 26216
+ 51 26235
+ 397 26219
+ 51 26237
= 26238 289
= 26237 1
spec 25974 25950 25975
subst 26240 25968 25750 25979 26241
refl 26236
law 26243
subst 26239 26235 25750 26242 26244
spec 25810 26216 25817
subst 26234 26236 25778 26245 26246
refl 26230
law 26248
subst 26233 26229 25778 26247 26249
spec 25981 26217 25982
subst 26228 26230 25779 26250 26251
subst 26228 25779 25752 25780 26252
refl 26224
law 26254
subst 26227 26223 25752 26253 26255
+ 26213 1
+ 51 25980
= 26257 26258
spec 24490 25941 24491
spec 26259 26217 26260
subst 26222 26224 25753 26256 26261
* 51 26210
* 289 26210
+ 26263 26264
* 51 26213
* 4750 26213
+ 26266 26267
= 26268 1
+ 26210 26264
+ 26213 26267
= 26271 26257
= 26267 1
+ 1 25746
+ 26210 26274
+ 5 25763
+ 26213 26276
= 26277 1
+ 25941 26274
+ 51 26279
+ 25945 26276
+ 51 26281
= 26282 289
= 26281 1
+ 25738 26274
+ 1 26285
+ 397 26276
+ 5 26287
= 26288 8
spec 25974 25746 25975
refl 26286
law 26291
subst 26289 26285 25950 26290 26292
spec 25981 26274 25982
subst 26284 26286 26216 26293 26294
refl 26280
law 26296
subst 26283 26279 26216 26295 26297
spec 26259 26274 26260
subst 26278 26280 26217 26298 26299
* 1 26210
+ 26263 26301
* 5 26213
+ 26266 26303
= 26304 1
+ 26210 26301
+ 26213 26303
= 26307 26257
= 26303 1
+ 52 26023
+ 22627 26025
= 26311 1
+ 1 26023
+ 5 26025
= 26314 8
refl 26313
law 26316
subst 26315 26023 25746 26032 26317
+ 1 26025
= 26311 26319
refl 26310
law 26321
subst 26320 52 1 22687 26322
subst 26312 26313 26274 26318 26323
spec 22694 25941 22695
subst 26309 26310 26274 26324 26325
refl 26306
law 26327
subst 26308 26301 26274 26326 26328
+ 1 26303
= 26304 26330
= 26266 1
+ 24607 26064
+ 24607 26066
= 26334 1
+ 51 26064
+ 51 26066
= 26337 289
refl 26336
law 26339
subst 26338 26064 25941 26093 26340
= 26334 26097
refl 26333
law 26343
subst 26342 24607 51 24622 26344
subst 26335 26336 26210 26341 26345
spec 24629 25941 24630
subst 26332 26333 26210 26346 26347
refl 26302
law 26349
subst 26331 26263 26210 26348 26350
subst 26305 26306 26275 26329 26351
spec 4753 26210 26120
subst 26273 26302 26275 26352 26353
subst 26273 26275 26217 26300 26354
refl 26270
law 26356
subst 26272 26264 26217 26355 26357
+ 1 26267
= 26268 26359
refl 26265
law 26361
subst 26360 26263 26210 26348 26362
subst 26269 26270 26218 26358 26363
* 26212 1
+ 55 4751
= 26365 26366
spec 4754 289 4755
spec 26367 26210 26368
subst 26215 26265 26218 26364 26369
subst 26215 26218 25753 26262 26370
* 193 1
s 26372
* 26209 26373
* 26212 25743
= 26375 26365
= 25743 1
+ 25941 51
+ 25945 51
= 26379 1
+ 51 25738
+ 1 26381
spec 5156 25738 5158
+ 25738 51
+ 1 26384
+ 397 51
+ 5 26386
= 26387 8
= 25808 26145
spec 15 25738 2540
spec 26389 51 26390
refl 26385
law 26392
subst 26388 26384 26381 26391 26393
spec 25981 51 25982
subst 26380 26385 26382 26394 26395
subst 26380 26382 26210 26383 26396
s 25941
= 1 26379
+ 25941 0
s 26400
+ 25945 0
s 26402
= 26403 193
add0 25941
law 26405
refl 26401
law 26407
subst 26404 26400 25941 26406 26408
addS 25941 0
law 26410
subst 26380 26401 26398 26409 26411
refl 26378
law 26413
subst 26399 26378 26398 26412 26414
= 25743 193
= 25742 1
* 289 1
* 4750 5
= 26419 1
+ 55 25738
+ 218 397
= 26422 26145
refl 26421
law 26424
subst 26423 55 1 5184 26425
spec 4753 1 26120
subst 26420 26421 25941 26426 26427
= 25742 64
refl 26372
law 26430
subst 26429 193 289 11382 26431
subst 26417 26418 25941 26428 26432
refl 26373
law 26434
subst 26416 26372 25941 26433 26435
subst 26377 26398 26378 26415 26436
subst 26377 26378 26210 26397 26437
refl 26374
law 26439
subst 26376 26373 26210 26438 26440
* 1 25743
= 25744 26442
s 193
= 10534 1
+ 289 51
+ 4750 51
= 26447 1
+ 51 5160
+ 51 5162
= 26450 289
refl 26449
law 26452
subst 26451 5160 289 5166 26453
spec 24489 51 25042
subst 26448 26449 26209 26454 26455
s 289
= 1 26447
+ 289 0
s 26459
+ 4750 0
s 26461
= 26462 193
add0 289
law 26464
refl 26460
law 26466
subst 26463 26459 289 26465 26467
addS 289 0
law 26469
subst 26448 26460 26457 26468 26470
refl 26446
law 26472
subst 26458 26446 26457 26471 26473
= 10534 193
refl 26444
law 26476
subst 26475 193 289 11382 26477
subst 26445 26457 26446 26474 26478
subst 26445 26446 26209 26456 26479
* 26444 26373
refl 26481
law 26482
subst 26443 26444 26209 26480 26483
subst 25745 26374 26211 26441 26484
subst 25745 26211 25753 26371 26485
subst 25745 25753 25756 26208 26486
subst 25741 193 5 10383 26487
mp 25734 25735 26488
intro 26489
mp 25731 2540 26490
intro 26491
gen 26492
mp 196 18898 26493
intro 26494
dne 26495
intro 26496
gen 26497
mp 405 25725 26498
intro 26499
mp 192 10325 18775
intro 26501
gen 26502
mp 396 26500 26503
intro 26504
imp 383 89
all 26506
= 21280 17
imp 26508 89
all 26509
imp 26510 89
imp 26511 89
imp 673 26512
imp 26513 89
imp 26514 89
all 26515
imp 26516 89
* 193 5
spec 373 26518 2540
spec 26517 17 26519
imp 681 89
all 26521
imp 26522 89
spec 26521 1 2540
imp 21287 681
* 438 1
+ 26526 5
= 26527 569
imp 26528 89
all 26529
imp 26530 89
imp 26531 89
imp 19143 26532
imp 26533 89
imp 26534 19152
all 26535
= 376 576
imp 26537 89
all 26538
imp 26539 89
imp 26540 89
imp 242 26541
imp 26542 89
= 576 244
imp 26544 89
all 26545
imp 26546 89
imp 26547 89
imp 242 26548
imp 26549 89
imp 26543 26550
all 26551
all 26552
spec 387 112 2540
spec 26553 17 26554
spec 26536 5 26555
spec 26525 1 26556
mp 383 26557 2540
mp 251 26524 26558
intro 26559
mp 26523 2540 26560
intro 26561
gen 26562
mp 26507 26520 26563
intro 26564
dne 26565
gen 26566
gen 26567
gen 26568
mp 394 26505 26569
intro 26570
mp 382 2540 21426
intro 26572
dne 26573
mp 242 2540 26574
mp 380 2540 2540
intro 26576
intro 26577
mp 382 2540 26578
intro 26579
dne 26580
spec 521 1 2540
= 1 21439
subst 26583 376 127 2540 21447
subst 8163 376 244 21448 26584
mp 245 26582 26585
intro 26586
mp 523 2540 26587
intro 26588
gen 26589
mp 379 26581 26590
intro 26591
dne 26592
mp 248 26575 26593
intro 26594
intro 26595
gen 26596
gen 26597
gen 26598
gen 26599
mp 388 26571 26600
intro 26601
= 362 168
imp 26603 89
all 26604
imp 26605 89
imp 26606 89
imp 360 26607
imp 26608 89
imp 26609 89
all 26610
imp 26611 89
imp 372 26612
all 26613
= 18905 0
imp 26615 89
all 26616
imp 26617 89
imp 26618 89
imp 5327 26619
imp 26620 89
imp 26621 89
all 26622
imp 26623 89
ind 372
+ 58 0
= 26626 0
imp 26627 89
all 26628
imp 26629 89
imp 26630 89
imp 293 26631
imp 26632 89
spec 26622 0 2540
mp 293 2540 25007
* 193 0
+ 26636 0
= 26637 0
spec 26628 0 2540
* 6 0
+ 26640 0
= 26641 1
mul0 193
law 26643
add0 26636
law 26645
subst 26642 26636 0 26644 26646
mp 26638 26639 26647
intro 26648
mp 26630 26635 26649
intro 26650
mp 26633 26634 26651
intro 26652
mp 26624 26625 26653
+ 628 5
= 26655 356
imp 26656 89
all 26657
imp 26658 89
imp 26659 89
imp 18920 26660
imp 26661 89
imp 26662 89
all 26663
imp 26664 89
mp 366 2540 2540
intro 26666
intro 26667
mp 368 2540 26668
intro 26669
dne 26670
+ 21477 5
= 26672 618
imp 26673 89
all 26674
imp 26675 89
imp 26676 89
imp 18935 26677
imp 26678 89
imp 26679 89
all 26680
imp 26681 89
= 6 356
imp 26683 89
= 19354 618
imp 26685 89
all 26686
imp 26687 89
+ 628 168
= 26689 356
imp 26690 89
all 26691
imp 26692 89
imp 26693 89
imp 26688 26694
imp 26695 89
spec 26680 6 2540
imp 16718 89
= 2119 5
imp 26699 89
all 26700
imp 26701 89
imp 26698 26702
imp 5351 26703
spec 210 6 2540
spec 26704 356 26705
mp 20639 26706 2540
mp 26684 26707 2540
mp 26688 2540 26708
+ 361 6
= 26710 168
spec 26691 1 2540
+ 625 168
= 26713 1
s 362
s 21469
= 26716 193
refl 26715
law 26718
subst 26717 362 17 2540 26719
addS 361 5
law 26721
subst 26714 26715 168 26720 26722
mp 26711 26712 26723
intro 26724
mp 26693 26709 26725
intro 26726
mp 26696 26697 26727
intro 26728
mp 26682 2540 26729
intro 26730
+ 628 0
= 26732 356
imp 26733 89
all 26734
imp 26735 89
imp 26736 89
imp 17528 26737
imp 26738 89
spec 26680 0 2540
spec 293 112 2540
mp 17528 2540 26741
* 356 193
+ 26743 0
= 26744 168
spec 26734 193 2540
+ 21886 0
= 26747 1
+ 361 356
= 21732 1
+ 64 1
+ 64 168
= 26751 26752
= 1 618
= 1 168
refl 6
law 26756
subst 26755 6 356 2540 26757
subst 26754 356 6 26758 18478
+ 58 6
refl 26760
law 26761
subst 26753 6 356 26759 26762
subst 26750 26710 168 26723 26763
mulS 356 1
law 26765
add0 26743
law 26767
subst 26748 26743 26749 26766 26768
subst 26748 26749 168 26764 26769
mp 26745 26746 26770
intro 26771
mp 26736 26742 26772
intro 26773
mp 26739 26740 26774
intro 26775
mp 26682 2540 26776
intro 26777
mp 26684 26731 26778
intro 26779
dne 26780
mp 26682 2540 26781
intro 26782
gen 26783
mp 365 26671 26784
intro 26785
dne 26786
intro 26787
mp 368 2540 21624
intro 26789
dne 26790
mp 360 26788 26791
mp 26665 2540 26792
intro 26793
gen 26794
mp 371 2540 26795
intro 26796
dne 26797
intro 26798
gen 26799
mp 26614 26654 26800
gen 26801
mp 374 26602 26802
intro 26803
imp 2117 341
imp 302 26805
all 26806
imp 26807 345
imp 26808 89
imp 26809 89
imp 302 26810
imp 26811 89
imp 26812 89
all 26813
imp 26814 89
imp 353 26815
all 26816
imp 2160 341
imp 302 26818
all 26819
imp 26820 200
imp 26821 89
imp 26822 89
imp 302 26823
imp 26824 89
imp 26825 89
all 26826
imp 26827 89
ind 353
= 59 168
imp 26830 89
all 26831
imp 26832 89
imp 2160 26833
imp 302 26834
all 26835
imp 102 89
imp 26836 26837
imp 26838 89
imp 26839 89
imp 293 26840
imp 26841 89
spec 26826 193 2540
spec 8875 0 9228
mp 302 26844 2540
mp 2160 26845 2540
mp 2156 10510 26846
intro 26847
dne 26848
intro 26849
intro 26850
gen 26851
mp 26836 2540 26852
mp 102 26853 21262
intro 26854
mp 26839 26635 26855
intro 26856
mp 26842 26843 26857
intro 26858
mp 26828 26829 26859
imp 10674 341
imp 302 26861
all 26862
imp 26863 10410
imp 26864 89
imp 26865 89
imp 302 26866
imp 26867 89
imp 26868 89
all 26869
imp 26870 89
* 5 168
= 289 26872
imp 26873 89
all 26874
imp 26875 89
* 17 356
= 59 26877
imp 26878 89
all 26879
imp 26880 89
imp 2117 26881
imp 302 26882
all 26883
= 113 26872
imp 26885 89
all 26886
imp 26887 89
imp 26888 89
imp 26884 26889
imp 26890 89
imp 26891 89
imp 26876 26892
imp 26893 89
spec 26869 26186 2540
spec 308 6 17806
mp 302 26896 2540
mp 2113 26897 10708
mp 26876 2540 26898
imp 26755 89
= 70 112
imp 26901 89
all 26902
imp 26903 89
= 70 148
imp 26905 89
all 26906
imp 26907 89
imp 26904 26908
spec 322 1 2540
spec 321 5 26910
spec 26909 168 26911
imp 421 473
imp 302 26913
spec 26914 1 2540
mp 302 26915 2540
spec 324 17 24326
spec 209 168 21977
mp 2117 26918 2540
mp 26900 26919 2540
mp 360 26917 26920
mp 337 26916 26921
mp 341 26912 26922
mp 26881 2540 26923
intro 26924
= 64 26872
spec 26879 5 2540
= 4759 26877
subst 1770 1 168 2540 7108
* 1 356
= 361 26930
spec 66 168 2540
spec 26931 5 26932
subst 26928 168 1 26929 26933
mp 26926 26927 26934
intro 26935
mp 26881 2540 26936
intro 26937
mp 26900 26925 26938
intro 26939
dne 26940
intro 26941
intro 26942
gen 26943
mp 26884 2540 26944
= 8 26872
imp 26946 89
all 26947
imp 26948 89
spec 8109 1 8110
spec 8710 26186 26950
mp 121 26951 2540
spec 332 1 2540
spec 331 6 26953
mp 2113 26954 10708
mp 26949 26952 26955
mp 26888 26945 26956
intro 26957
mp 26891 26899 26958
intro 26959
mp 26894 26895 26960
intro 26961
intro 26962
mp 121 2540 2540
intro 26964
intro 26965
mp 346 2540 26966
intro 26967
dne 26968
mp 121 26963 26969
intro 26970
mp 344 2540 2540
intro 26972
intro 26973
mp 346 2540 26974
intro 26975
dne 26976
mp 344 26971 26977
intro 26978
mp 347 2540 2540
intro 26980
intro 26981
mp 349 2540 26982
intro 26983
dne 26984
mp 347 26979 26985
intro 26986
mp 349 2540 20600
intro 26988
dne 26989
mp 302 26987 26990
intro 26991
mp 350 26992 2540
mp 26871 2540 26993
intro 26994
gen 26995
mp 352 2540 26996
intro 26997
dne 26998
intro 26999
gen 27000
mp 26817 26860 27001
gen 27002
mp 355 26804 27003
intro 27004
+ 7611 1
= 27006 69
imp 27007 89
all 27008
imp 27009 89
= 25 7611
imp 27011 89
all 27012
imp 27013 89
= 113 7613
imp 27015 89
all 27016
imp 27017 89
= 8027 5
imp 27019 89
all 27020
imp 27021 89
imp 27022 121
imp 27018 27023
spec 8711 22627 8712
spec 27024 59 27025
= 5 22627
spec 21984 22627 21985
= 1 7611
refl 22627
law 27030
subst 27029 22627 5 14991 27031
mp 27027 27028 27032
mp 27014 27026 27033
= 8027 148
imp 27035 89
all 27036
imp 27037 89
imp 302 27038
imp 8979 27039
all 8985
= 7413 148
imp 27042 89
all 27043
imp 27044 89
imp 108 27045
imp 17568 27046
all 27047
all 27048
spec 157 5 2540
spec 27049 5 27050
spec 27041 51 27051
spec 27040 1 27052
mp 20631 27053 20633
mp 302 27054 2540
mp 27010 27034 27055
intro 27056
gen 27057
gen 27058
mp 333 27005 27059
intro 27060
+ 15279 1
= 27062 5162
imp 27063 89
all 27064
imp 27065 89
= 15331 18
imp 27067 89
all 27068
imp 27069 89
imp 27070 8708
all 27071
spec 166 5 2540
spec 27072 1 27073
spec 164 51 27074
= 169 5162
imp 27076 89
all 27077
imp 27078 89
= 27062 168
imp 27080 89
all 27081
imp 27082 89
+ 5618 1
= 27084 356
imp 27085 89
all 27086
imp 27087 89
= 27084 5
imp 27089 89
all 27090
imp 27091 89
imp 5351 27092
imp 27088 27093
+ 5623 1
= 27095 17
imp 27096 89
all 27097
imp 27098 89
= 27095 5
imp 27100 89
all 27101
imp 27102 89
imp 108 27103
imp 27099 27104
all 27105
spec 125 5162 2540
spec 27106 6 27107
spec 27094 5160 27108
= 5162 6
imp 16723 27092
spec 110 5162 2540
spec 27111 6 27112
subst 26755 6 4750 16736 26757
subst 16723 4750 6 27114 16721
mp 27110 27113 27115
mp 27083 27109 27116
= 7 5162
imp 27118 89
all 27119
imp 27120 89
imp 186 5351
imp 17576 27122
spec 18038 193 18039
spec 27123 5160 27124
mp 173 27125 2540
= 193 5160
spec 11353 5160 11354
subst 11358 5160 289 5166 11373
subst 11352 289 5160 27129 11382
mp 27127 27128 27130
mp 27121 27126 27131
mp 27079 27117 27132
mp 27066 27075 27133
intro 27134
gen 27135
gen 27136
mp 326 27061 27137
intro 27138
= 7265 406
imp 27140 89
all 27141
imp 27142 89
* 112 64
= 27144 69
spec 27141 64 2540
* 127 2161
= 27147 1
* 311 5
* 1158 17
= 27150 4759
refl 27149
law 27152
subst 27151 311 17 2540 27153
= 1 27150
spec 15198 5 15204
subst 27155 27149 27144 27156 27153
subst 27148 27149 69 27154 27157
mp 27145 27146 27158
intro 27159
mp 27143 2540 27160
intro 27161
gen 27162
mp 314 2540 27163
intro 27164
dne 27165
intro 27166
gen 27167
gen 27168
gen 27169
mp 323 27139 27170
intro 27171
+ 24607 1
= 27173 69
imp 27174 89
all 27175
imp 27176 89
= 289 24607
imp 27178 89
all 27179
imp 27180 89
= 27173 5
imp 27182 89
all 27183
imp 27184 89
imp 27185 302
imp 27181 27186
spec 8876 24607 8877
spec 27187 59 27188
= 51 24607
= 51 1
imp 27191 302
spec 110 51 2540
spec 27192 24607 27193
= 1 24607
refl 24607
law 27196
subst 27195 24607 51 24622 27197
mp 27190 27194 27198
mp 27181 27189 27199
= 27173 148
imp 27201 89
all 27202
imp 27203 89
imp 302 27204
imp 550 27205
= 6233 1158
imp 27207 89
all 27208
imp 27209 89
imp 108 27210
imp 417 27211
all 27212
spec 22194 5 22195
spec 27213 51 27214
spec 27206 1 27215
mp 298 27216 2540
mp 302 27217 2540
mp 27177 27200 27218
intro 27219
intro 27220
gen 27221
gen 27222
mp 310 27172 27223
intro 27224
gen 18797
mp 294 27225 27226
intro 27227
= 51 225
imp 27229 89
all 27230
imp 27231 89
imp 27232 89
imp 223 27233
imp 27234 89
= 51 244
imp 27236 89
all 27237
imp 27238 89
imp 27239 89
imp 242 27240
imp 27241 89
s 1991
+ 27243 1
= 27244 258
imp 27245 89
all 27246
imp 27247 89
+ 263 1991
= 51 27249
imp 27250 89
all 27251
imp 27252 89
imp 27253 89
imp 27248 27254
imp 27255 89
imp 27242 27256
imp 236 27257
all 27258
all 27259
imp 27235 89
imp 27260 27261
imp 27262 89
imp 27263 89
imp 27235 27264
imp 27265 89
imp 27266 89
all 27267
imp 27268 89
spec 285 51 2540
s 24607
= 217 27271
imp 27272 89
all 27273
imp 27274 89
* 1 27271
+ 27276 51
= 51 27277
imp 27278 89
all 27279
imp 27280 89
imp 27281 89
imp 27275 27282
imp 27283 89
* 168 51
s 27285
= 7 27286
imp 27287 89
all 27288
imp 27289 89
* 1 27286
+ 27291 5
= 51 27292
imp 27293 89
all 27294
imp 27295 89
imp 27296 89
imp 27290 27297
imp 27298 89
+ 16265 1
* 256 51
s 27301
= 27300 27302
imp 27303 89
all 27304
imp 27305 89
* 1 27302
+ 27307 1943
= 51 27308
imp 27309 89
all 27310
imp 27311 89
imp 27312 89
imp 27306 27313
imp 27314 89
imp 27299 27315
imp 236 27316
all 27317
all 27318
imp 27284 89
imp 27319 27320
imp 27321 89
imp 27322 89
imp 27284 27323
imp 27324 89
spec 27267 51 2540
+ 216 0
= 27327 27271
spec 27273 0 2540
= 27327 1
= 1 27271
= 27271 1
= 27271 193
refl 27271
law 27334
subst 27333 24607 51 24622 27335
subst 27332 216 4726 4776 27336
subst 27331 27271 4726 27337 27335
+ 4726 0
add0 4726
law 27340
= 27327 4508
refl 27327
law 27343
subst 27342 216 4726 4776 27344
subst 27330 27339 4726 27341 27345
subst 27330 4726 27271 27338 27346
mp 27328 27329 27347
intro 27348
mp 27275 2540 27349
* 0 27271
+ 27351 51
= 51 27352
spec 27279 0 2540
= 1 27352
= 27352 1
= 27352 5160
= 27351 1
* 0 4726
spec 49 4726 2540
= 27351 48
refl 27351
law 27362
subst 27361 27271 4726 27337 27363
subst 27358 27359 0 27360 27364
refl 27352
law 27366
subst 27357 27351 0 27365 27367
subst 27356 10299 51 10300 27368
subst 27355 27352 51 27369 27367
mp 27353 27354 27370
intro 27371
mp 27281 27350 27372
intro 27373
mp 27284 2540 27374
mp 27319 2540 20695
mp 27284 27376 27374
intro 27377
mp 27322 27375 27378
intro 27379
mp 27325 27326 27380
intro 27381
mp 27269 27270 27382
intro 27383
gen 27384
mp 288 27228 27385
intro 27386
spec 18038 1 18039
spec 5353 5 27388
spec 19627 1 19628
mp 108 27390 2540
mp 187 27391 2540
mp 186 27389 27392
mp 204 27393 2540
mp 20676 20677 27394
intro 27395
dne 27396
intro 27397
intro 27398
gen 27399
gen 27400
mp 215 27387 27401
intro 27402
spec 981 1 2540
+ 618 5
= 27405 1
= 1 133
refl 135
law 27408
subst 27407 135 17 2540 27409
subst 942 17 135 27410 3185
= 27405 128
+ 51 15280
+ 112 193
+ 127 6
= 1 27415
= 27415 1
+ 127 4750
= 27418 1
+ 51 15330
= 27420 289
spec 5620 1 5621
refl 15310
law 27423
subst 27421 113 15280 27422 27424
+ 127 289
+ 51 128
= 27426 27427
spec 23014 51 23015
spec 27428 1 27429
subst 27419 15310 27413 27425 27430
= 27415 128
refl 27414
law 27433
subst 27432 193 289 11382 27434
subst 27417 15309 27413 27431 27435
subst 27416 27414 27413 27436 27434
+ 5615 1
+ 15307 5
= 27439 1
+ 15307 1
= 27441 27427
spec 24490 112 24491
spec 27442 1 27443
subst 27440 15310 27413 27425 27444
= 27405 13
refl 722
law 27447
subst 27446 356 5615 5650 27448
subst 27406 27438 27413 27445 27449
subst 27406 27413 27414 27437 27450
subst 27412 193 5 10383 27451
subst 27406 135 17 27411 27452
mp 2340 27404 27453
intro 27454
mp 983 2540 27455
intro 27456
gen 27457
mp 196 10326 27458
intro 27459
dne 27460
mp 2343 2540 27461
intro 27462
= 112 113
subst 27464 0 1 9702 15029
subst 1788 25 5 2540 27465
mp 37 2540 27466
intro 27467
dne 27468
mp 2343 2540 27469
intro 27470
mp 192 27463 27471
intro 27472
dne 27473
mp 2343 2540 27474
intro 27475
gen 27476
mp 107 2540 27477
intro 27478
dne 27479
intro 27480
intro 27481
gen 27482
gen 27483
mp 211 27403 27484
intro 27485
= 8 168
imp 27487 89
all 27488
imp 27489 89
imp 2019 27490
all 27491
imp 206 27492
all 27493
imp 97 89
imp 27495 2160
all 27496
ind 206
mp 97 2540 4625
intro 27499
dne 27500
intro 27501
gen 27502
mp 27497 27498 27503
= 25 356
imp 27505 89
all 27506
imp 27507 89
spec 175 1 2540
spec 174 17 27509
imp 10410 421
spec 27511 1 2540
imp 692 17552
spec 175 17 2540
spec 27513 1 27514
mp 121 27515 2540
subst 2347 193 5 10383 27516
mp 2343 2540 27517
intro 27518
mp 345 27512 27519
mp 337 27510 27520
subst 10674 193 5 10383 27521
mp 27508 2540 27522
intro 27523
gen 27524
mp 196 10326 27525
intro 27526
dne 27527
mp 27490 2540 27528
intro 27529
spec 97 6 2540
subst 2117 0 1 9702 27531
mp 27490 2540 27532
intro 27533
mp 192 27530 27534
intro 27535
dne 27536
intro 27537
gen 27538
intro 27539
gen 27540
mp 27494 27504 27541
mp 207 27486 27542
intro 27543
= 193 0
imp 27545 89
= 6 193
imp 27547 89
all 27548
imp 27549 89
imp 27546 27550
imp 198 27551
all 27552
imp 1922 89
= 0 193
imp 27555 89
all 27556
imp 27557 89
imp 27554 27558
ind 198
mp 1922 2540 5735
intro 27561
dne 27562
intro 27563
mp 27559 27560 27564
= 193 193
spec 27548 1 2540
refl 193
law 27568
mp 27566 27567 27569
intro 27570
intro 27571
intro 27572
gen 27573
mp 27553 27565 27574
mp 199 27544 27575
intro 27576
mp 186 27389 2540
spec 110 1 2540
spec 109 5 27579
subst 961 5 1 2540 6501
mp 1770 27580 27581
mp 204 27578 27582
mp 20676 20677 27583
intro 27584
intro 27585
gen 27586
gen 27587
mp 190 27577 27588
intro 27589
nz 1
law 27591
+ 5 193
= 27593 11361
+ 1 6
= 27595 4508
imp 27596 2108
= 16740 13
= 168 5
imp 27598 27599
all 27600
spec 46 193 2540
spec 27601 0 27602
spec 27597 5 27603
+ 17 6
= 27605 1
= 1 15023
refl 11361
law 27608
subst 27607 11361 5 16726 27609
subst 25021 5 11361 27610 2540
+ 17 4750
= 27612 1
+ 17 289
= 27614 25030
spec 22858 51 22859
spec 27615 1 27616
subst 27613 5155 25018 25028 27617
= 27605 25
refl 27593
law 27620
subst 27619 193 289 11382 27621
subst 27606 5154 25018 27618 27622
subst 27606 25018 7 25040 27623
subst 27606 7 11361 27611 27624
mp 27594 27604 27625
mp 27545 27592 27626
mp 89 2540 27627
intro 27628
gen 27629
mp 179 2540 27630
intro 27631
dne 27632
intro 27633
gen 27634
mp 182 27590 27635
intro 27636
spec 17574 1 2540
= 18657 193
= 1 135
refl 25
law 27641
subst 27640 25 5 2540 27642
subst 961 5 25 27643 6501
= 18657 1
+ 51 42
s 25
= 1 18658
= 18658 1
+ 42 51
+ 5 112
+ 27651 51
= 27652 1
+ 1 15252
spec 5156 17 5158
+ 1 15279
+ 5 5618
= 27657 8
refl 27656
law 27659
subst 27658 15279 15252 15283 27660
+ 27651 1
= 27662 22856
spec 22 17 5173
spec 27663 51 27664
subst 27653 27656 27654 27661 27665
subst 27653 27654 27646 27655 27666
s 42
= 1 27652
+ 42 0
s 27670
+ 27651 0
s 27672
= 27673 193
add0 42
law 27675
refl 27671
law 27677
subst 27674 27670 42 27676 27678
addS 42 0
law 27680
subst 27653 27671 27668 27679 27681
refl 27650
law 27683
subst 27669 27650 27668 27682 27684
= 18658 193
spec 15281 1 15282
refl 27647
law 27688
subst 27686 25 42 27687 27689
subst 27649 27668 27650 27685 27690
subst 27649 27650 27646 27667 27691
subst 27648 27647 27646 27692 27689
+ 5615 5
= 27694 1
+ 51 135
= 27696 289
refl 25030
law 27698
subst 27697 25 42 27687 27699
= 27438 15310
spec 24490 17 24491
spec 27701 1 27702
subst 27695 25030 27646 27700 27703
= 18657 13
refl 169
law 27706
subst 27705 168 15252 15297 27707
subst 27645 25029 27646 27704 27708
subst 27645 27646 27647 27693 27709
subst 27639 25 5 27644 27710
mp 170 27638 27711
intro 27712
mp 17576 2540 27713
intro 27714
gen 27715
mp 107 2540 27716
intro 27717
dne 27718
intro 27719
gen 27720
gen 27721
mp 176 27637 27722
intro 27723
spec 130 1 2540
+ 113 5
= 27726 18
= 15331 113
= 15330 112
imp 27728 27729
= 20161 8
= 20160 5
imp 27731 27732
all 27733
spec 40 113 2540
spec 27734 17 27735
spec 27730 5 27736
+ 15330 17
= 27738 1
+ 1 27651
+ 133 5
= 1 27741
= 27741 1
+ 15247 5
= 27744 1
+ 5 15280
spec 32 112 22874
+ 17 15330
= 27748 25
refl 22856
law 27750
subst 27749 113 15280 27422 27751
+ 15247 1
+ 17 128
= 27753 27754
spec 22541 112 22542
spec 27755 1 27756
subst 27745 22856 27746 27752 27757
subst 27745 27746 27740 27747 27758
= 27741 13
spec 5620 5 5621
refl 159
law 27762
subst 27760 135 27651 27761 27763
subst 27743 27662 27740 27759 27764
subst 27742 159 27740 27765 27763
+ 15280 5
+ 5 127
+ 27768 17
= 27769 1
+ 1 135
+ 5 133
= 27772 8
refl 27771
law 27774
subst 27773 135 27651 27761 27775
+ 27768 1
= 27777 15313
spec 22 112 5173
spec 27778 5 27779
subst 27770 27771 27740 27776 27780
= 27738 42
refl 27726
law 27783
subst 27782 113 15280 27422 27784
subst 27739 27767 27740 27781 27785
subst 27739 27740 159 27766 27786
subst 27739 159 18 2540 27787
mp 27727 27737 27788
mp 114 27725 27789
intro 27790
mp 132 2540 27791
intro 27792
gen 27793
mp 162 2540 27794
intro 27795
dne 27796
intro 27797
gen 27798
gen 27799
gen 27800
mp 167 27724 27801
intro 27802
= 8961 146
imp 27804 89
all 27805
imp 27806 89
= 16348 1373
imp 27808 89
all 27809
imp 27810 89
+ 1943 7265
+ 1373 27812
= 27813 146
spec 27809 27812 2540
+ 16252 64
+ 14676 27816
= 27817 1127
= 1 22435
refl 532
law 27820
subst 27819 532 127 2540 27821
subst 3231 127 532 27822 4719
* 22435 5
+ 16252 27824
+ 14676 27825
* 22435 1
= 27826 27827
= 1 15330
refl 113
law 27830
subst 27829 113 17 2540 27831
subst 942 17 113 27832 3185
= 27826 1
+ 1943 854
+ 9280 27835
+ 64 27836
* 532 113
* 22435 15330
= 1 27839
= 27839 1
+ 5 252
* 27842 15280
+ 17 569
* 27844 27768
= 27845 1
+ 64 1943
+ 9280 854
+ 27847 27848
+ 2161 16252
+ 1006 19086
+ 27850 27851
= 27852 1
+ 1943 27848
+ 64 27854
+ 16252 27851
+ 2161 27856
= 27857 18466
+ 16252 9263
+ 1006 16253
= 27859 27860
spec 25444 9280 25445
spec 27861 854 27862
refl 27855
law 27864
subst 27858 27854 27836 27863 27865
+ 27850 1
+ 2161 16253
= 27867 27868
spec 23352 1943 23353
spec 27869 27848 27870
subst 27853 27855 27837 27866 27871
* 5 15280
* 252 15280
+ 27873 27874
* 17 27768
* 569 27768
+ 27876 27877
= 27878 1
+ 27847 27874
+ 27850 27877
= 27881 27867
= 27877 1
+ 9728 1373
+ 14716 14676
= 27885 1
+ 9280 1373
+ 1006 14676
= 27888 9263
spec 16743 112 16744
refl 27887
law 27891
subst 27889 1373 854 27890 27892
+ 1 14676
= 27885 27894
refl 27884
law 27896
subst 27895 9728 9280 16745 27897
subst 27886 27887 27848 27893 27898
spec 17104 112 17105
subst 27883 27884 27848 27899 27900
refl 27880
law 27902
subst 27882 27874 27848 27901 27903
+ 1 27877
= 27878 27905
= 27876 1
+ 59 1943
+ 69 16252
= 27909 16254
refl 27908
law 27911
subst 27910 59 64 24530 27912
spec 22643 1 22644
spec 72 112 27914
subst 27907 27908 27847 27913 27915
refl 27875
law 27917
subst 27906 27873 27847 27916 27918
subst 27879 27880 27849 27904 27919
* 27844 1
+ 70 16742
= 27921 27922
* 135 1
+ 311 59
= 27924 27925
all 27926
spec 80 5 2540
spec 27927 252 27928
spec 27923 15280 27929
subst 27846 27875 27849 27920 27930
subst 27846 27849 27837 27872 27931
* 27842 113
* 27844 15330
= 27934 27921
refl 27933
law 27936
subst 27935 113 15280 27422 27937
* 1 15330
= 27839 27939
spec 16911 5 16912
refl 27838
law 27942
subst 27940 532 27842 27941 27943
subst 27841 27933 27843 27938 27944
subst 27841 27843 27837 27932 27945
subst 27840 27838 27837 27946 27943
+ 9280 1943
+ 64 27948
+ 854 27949
+ 1006 16252
+ 2161 27951
+ 19086 27952
= 27953 1
+ 854 27948
+ 64 27955
+ 19086 27951
+ 2161 27957
= 27958 18466
= 27957 1
+ 854 1943
+ 9280 27961
+ 19086 16252
+ 1006 27963
= 27964 9263
+ 19086 1
+ 1 19086
= 27966 27967
spec 15 854 2540
spec 27968 1943 27969
refl 27962
law 27971
subst 27965 27961 27835 27970 27972
+ 19086 9263
+ 1006 27966
= 27974 27975
+ 19113 8
+ 19113 1
+ 5 27978
= 27977 27979
all 27980
spec 34 854 2540
spec 27981 9280 27982
spec 27976 1943 27983
subst 27960 27962 27836 27973 27984
refl 27956
law 27986
subst 27959 27955 27836 27985 27987
+ 19086 18466
+ 2161 27966
= 27989 27990
spec 27981 64 27982
spec 27991 27948 27992
subst 27954 27956 27837 27988 27993
* 532 1
+ 1943 27995
+ 854 27996
+ 19086 27825
= 27998 27966
= 27825 1
+ 64 9280
+ 1943 28001
+ 2161 1006
+ 16252 28003
= 28004 1
+ 1943 9280
+ 64 28006
+ 16252 1006
+ 2161 28008
= 28009 18466
spec 16255 9280 16256
refl 28007
law 28012
subst 28010 28006 27948 28011 28013
+ 16252 18466
= 28015 27868
spec 25444 64 25445
spec 28016 9280 28017
subst 28005 28007 27949 28014 28018
= 27825 16253
= 27824 1
* 27842 1
* 27844 5
= 28023 1
+ 59 9728
+ 69 14716
= 28026 1
+ 64 9728
+ 2161 14716
= 28029 18466
refl 28028
law 28031
subst 28030 9728 9280 16745 28032
= 28026 16924
refl 28025
law 28035
subst 28034 59 64 24530 28036
subst 28027 28028 28001 28033 28037
spec 27923 1 27929
subst 28024 28025 28001 28038 28039
= 27824 64
refl 27995
law 28042
subst 28041 532 27842 27941 28043
subst 28021 28022 28001 28040 28044
refl 27996
law 28046
subst 28020 27995 28001 28045 28047
subst 28000 28002 27949 28019 28048
refl 27997
law 28050
subst 27999 27996 27949 28049 28051
+ 1 27825
= 27826 28053
+ 1373 27996
refl 28055
law 28056
subst 28054 1373 854 27890 28057
subst 27834 27997 27950 28052 28058
subst 27834 27950 27837 27994 28059
subst 27834 27837 27838 27947 28060
subst 27828 113 17 27833 28061
subst 27818 532 127 27823 28062
mp 27814 27815 28063
intro 28064
mp 27811 2540 28065
intro 28066
gen 28067
mp 116 2540 28068
intro 28069
dne 28070
mp 27807 2540 28071
intro 28072
gen 28073
mp 131 2540 28074
intro 28075
dne 28076
intro 28077
intro 28078
gen 28079
gen 28080
gen 28081
gen 28082
mp 158 27803 28083
intro 28084
+ 15244 1
= 28086 133
imp 28087 89
all 28088
imp 28089 89
+ 1376 1
= 28091 15244
imp 28092 89
all 28093
imp 28094 89
+ 15244 8
= 28096 133
spec 28093 8 2540
+ 1376 18
= 28099 15280
+ 22435 1
= 28099 28101
= 28099 1
+ 5 15304
+ 1 28104
+ 532 113
+ 22435 15330
= 1 28107
= 28107 1
+ 27842 15280
+ 27844 27768
= 28111 1
+ 1 15304
+ 5 28113
spec 32 15304 22874
+ 252 15280
+ 5 28116
+ 569 27768
+ 17 28118
= 28119 25
= 28118 1
+ 1 15244
+ 5 1376
= 28123 8
spec 16911 112 16912
refl 28122
law 28126
subst 28124 15244 15304 28125 28127
+ 576 8
+ 5 2938
= 28129 28130
all 28131
spec 34 252 2540
spec 28132 1 28133
spec 15271 112 28134
subst 28121 28122 28113 28128 28135
refl 28117
law 28137
subst 28120 28116 28113 28136 28138
+ 27844 1
+ 17 8096
= 28140 28141
spec 22541 252 22542
spec 28142 15280 28143
subst 28112 28117 28114 28139 28144
subst 28112 28114 28105 28115 28145
+ 27842 113
+ 27844 15330
= 28148 28140
refl 28147
law 28150
subst 28149 113 15280 27422 28151
+ 1 15330
= 28107 28153
refl 28106
law 28155
subst 28154 532 27842 27941 28156
subst 28109 28147 28110 28152 28157
subst 28109 28110 28105 28146 28158
subst 28108 28106 28105 28159 28156
+ 15304 13
+ 127 569
+ 28162 22585
= 28163 1
+ 1 27842
+ 112 28165
+ 5 27844
+ 127 28167
= 28168 1
+ 112 27842
+ 1 28170
+ 127 27844
+ 5 28172
= 28173 8
+ 127 25
= 28175 27754
spec 23014 5 23015
spec 28176 252 28177
refl 28171
law 28179
subst 28174 28170 28104 28178 28180
spec 15314 27842 23022
subst 28169 28171 28105 28181 28182
+ 252 13
+ 112 28184
+ 569 22585
+ 127 28186
= 28187 128
= 28186 1
+ 1 532
+ 5 22435
= 28191 8
refl 28190
law 28193
subst 28192 532 27842 27941 28194
spec 15271 5 28134
subst 28189 28190 28165 28195 28196
refl 28185
law 28198
subst 28188 28184 28165 28197 28199
+ 28162 1
+ 127 8096
= 28201 28202
+ 532 1
= 28204 23011
all 28205
spec 23 112 2540
spec 28206 252 28207
spec 28203 13 28208
subst 28164 28185 28166 28200 28209
subst 28164 28166 28105 28183 28210
+ 15304 8
+ 28162 18
= 28213 28201
refl 28212
law 28215
subst 28214 8 13 22817 28216
+ 1 18
= 28099 28218
refl 28096
law 28220
subst 28219 15244 15304 28125 28221
subst 28103 28212 28161 28217 28222
subst 28103 28161 28105 28211 28223
subst 28103 28105 28106 28160 28224
subst 28102 113 17 27833 28225
subst 28100 532 127 27823 28226
mp 28097 28098 28227
intro 28228
mp 28095 2540 28229
intro 28230
gen 28231
mp 116 2540 28232
intro 28233
dne 28234
mp 28090 2540 28235
intro 28236
gen 28237
mp 131 2540 28238
intro 28239
dne 28240
intro 28241
intro 28242
gen 28243
gen 28244
gen 28245
gen 28246
mp 145 28085 28247
intro 28248
= 15312 17
spec 17566 8 2540
+ 252 18
= 28252 1
= 28252 13
= 1 20160
subst 28255 15330 112 2540 20286
subst 2995 112 15330 28256 3644
+ 1 27768
+ 20160 5
= 1 28259
= 28259 1
+ 20449 5
= 28262 1
+ 5 5619
spec 32 127 22874
+ 17 532
= 28266 25
spec 15260 1 15261
refl 15313
law 28269
subst 28267 128 5619 28268 28270
+ 20449 1
+ 17 2266
= 28272 28273
spec 22541 127 22542
spec 28274 1 28275
subst 28263 15313 28264 28271 28276
subst 28263 28264 28258 28265 28277
= 28259 13
spec 15260 5 15261
refl 15331
law 28281
subst 28279 15330 27768 28280 28282
subst 28261 27777 28258 28278 28283
subst 28260 15331 28258 28284 28282
+ 127 13
+ 252 22585
= 28287 1
+ 5 20160
= 28289 8
refl 28153
law 28291
subst 28290 15330 27768 28280 28292
spec 15272 1 15273
spec 23013 5 28294
subst 28288 28153 28258 28293 28295
= 28252 2266
refl 15312
law 28298
subst 28297 8 13 22817 28299
subst 28253 28286 28258 28296 28300
subst 28253 28258 15331 28285 28301
subst 28254 15330 112 28257 28302
subst 28253 113 17 27833 28303
mp 28250 28251 28304
intro 28305
mp 17568 2540 28306
intro 28307
gen 28308
mp 116 2540 28309
intro 28310
dne 28311
mp 8708 2540 28312
intro 28313
gen 28314
mp 116 2540 28315
intro 28316
dne 28317
intro 28318
intro 28319
gen 28320
gen 28321
gen 28322
mp 126 28249 28323
intro 28324
= 11361 1
spec 106 0 2540
= 15023 1
subst 28328 5 1 2540 16726
mp 28326 28327 28329
intro 28330
intro 28331
gen 28332
gen 28333
mp 111 28325 28334
intro 28335
= 5160 193
spec 100 51 2540
= 1 6
subst 28339 193 289 11382 27569
subst 11359 289 193 28340 5166
mp 28337 28338 28341
intro 28342
gen 28343
mp 103 28336 28344
intro 28345
spec 95 1 2540
mp 3 28347 17433
intro 28348
gen 28349
mp 98 28346 28350
intro 28351
= 4508 1
spec 90 0 2540
mp 28353 28354 11365
intro 28355
gen 28356
mp 93 28352 28357
intro 28358
* 69 193
* 5 193
* 17 28361
= 28360 28362
imp 84 28363
all 28364
* 59 0
* 5 10306
= 28366 28367
ind 84
* 69 0
= 28370 1
= 7143 70
= 1 7192
mul0 1
law 28374
refl 10306
law 28376
subst 28373 10306 0 28375 28377
refl 7192
law 28379
subst 28372 0 10306 28378 28380
= 1 7143
subst 28382 7192 0 7207 28380
subst 2531 7192 28367 28381 28383
mul0 59
law 28385
subst 28371 0 28367 28384 28386
mp 28368 28369 28387
* 406 6
= 28389 1
+ 82 69
* 406 5
+ 28392 406
= 28393 1
+ 83 69
+ 25667 406
= 28396 1
+ 59 5
* 17 28398
+ 69 17
* 112 28400
= 28401 311
= 1 996
mulS 5 1
law 28404
refl 28361
law 28406
subst 28403 28361 28398 28405 28407
refl 28399
law 28409
subst 28402 28398 28361 28408 28410
= 1 28401
* 112 894
+ 25667 311
= 28413 28414
spec 7635 59 7636
spec 28415 5 28416
subst 28412 28399 28395 28417 28410
subst 28397 28399 28362 28411 28418
= 28393 18570
refl 28391
law 28421
subst 28420 82 83 2540 28422
subst 28394 28395 28362 28419 28423
mulS 69 1
law 28425
subst 28390 28391 28362 28424 28426
intro 28427
gen 28428
mp 28365 28388 28429
gen 28430
gen 28431
mp 87 28359 28432
intro 28433
* 18532 5
= 28435 1
* 1 18
* 5 18532
= 28438 1
+ 4759 64
+ 1943 2161
= 28441 1
+ 70 64
+ 148 2161
= 28444 1191
spec 66 1 2540
spec 65 5 28446
refl 28443
law 28448
subst 28445 64 59 28447 28449
= 28441 18458
spec 65 17 28446
refl 28440
law 28453
subst 28451 4759 70 28452 28454
subst 28442 28443 77 28450 28455
* 5 113
+ 1943 59
= 28457 28458
spec 73 17 22679
spec 28459 5 28460
subst 28439 28440 77 28456 28461
* 18532 1
* 1 18532
= 28463 28464
spec 66 18 2540
spec 28465 1 28466
subst 28436 28437 77 28462 28467
gen 28468
gen 28469
gen 28470
mp 81 28434 28471
intro 28472
* 17 27593
* 17 193
+ 69 28475
= 28474 28476
imp 72 28477
all 28478
* 5 4508
+ 59 7192
= 28480 28481
ind 72
* 17 11361
= 28484 1
= 69 1
+ 59 0
+ 69 0
= 28488 894
refl 28487
law 28490
subst 28489 0 7192 28383 28491
= 1 28488
add0 59
law 28494
subst 28493 28487 59 28495 28491
subst 28486 28487 28481 28492 28496
= 28484 70
refl 28480
law 28499
subst 28498 4508 1 11365 28500
subst 28485 59 28481 28497 28501
mp 28482 28483 28502
* 112 27605
= 28504 1
* 17 9
s 18
* 112 28507
= 28508 1
+ 68 17
* 112 18
+ 28511 112
= 28512 1
+ 71 17
+ 406 148
+ 28515 112
= 28516 1
+ 70 17
+ 69 28518
+ 148 112
+ 406 28520
= 28521 915
* 112 6
= 1 28523
mulS 17 1
law 28525
refl 28475
law 28527
subst 28524 28475 28518 28526 28528
refl 28519
law 28530
subst 28522 28518 28475 28529 28531
+ 28515 1
+ 406 1191
= 28533 28534
+ 17280 1
+ 1148 8
= 28536 28537
all 28538
spec 23 69 2540
spec 28539 70 28540
spec 28535 17 28541
subst 28517 28519 28476 28532 28542
= 28512 15280
refl 28510
law 28545
subst 28544 68 71 2540 28546
subst 28513 28514 28476 28543 28547
mulS 17 8
law 28549
subst 28509 28510 28476 28548 28550
= 28504 311
addS 5 1
law 28553
refl 28474
law 28555
subst 28552 27593 9 28554 28556
subst 28505 28506 28476 28551 28557
intro 28558
gen 28559
mp 28479 28503 28560
gen 28561
gen 28562
mp 75 28473 28563
intro 28564
= 28361 26518
imp 65 28566
all 28567
= 10306 48
ind 65
= 7192 1
= 1 17436
spec 49 1 2540
refl 48
law 28574
subst 28572 48 0 28573 28575
subst 28571 0 48 28576 28375
mp 28569 28570 28577
= 996 1
= 28400 1
+ 64 5
* 6 17
= 1 28582
spec 62 1 2540
spec 61 5 28584
refl 26518
law 28586
subst 28583 26518 28581 28585 28587
= 28400 42
refl 28398
law 28590
subst 28589 59 64 2540 28591
subst 28580 28581 26518 28588 28592
subst 28579 28398 26518 28593 28405
intro 28594
gen 28595
mp 28568 28578 28596
gen 28597
mp 67 28565 28598
intro 28599
* 6 193
+ 28361 193
= 28601 28602
imp 61 28603
all 28604
+ 10306 0
= 26636 28606
ind 61
= 26640 1
= 1 7193
add0 10306
law 28611
refl 28606
law 28613
subst 28610 28606 10306 28612 28614
subst 2531 10306 28606 28615 28378
subst 28609 0 28606 28616 26644
mp 28607 28608 28617
* 168 6
= 28619 1
+ 17589 168
= 28621 1
+ 60 6
+ 69 5
+ 28624 168
= 28625 1
+ 60 5
s 28627
+ 28624 17
s 28629
= 28630 1
+ 28398 1
s 28632
+ 28400 5
s 28634
= 28635 1
+ 28398 193
+ 28400 6
= 28638 27595
refl 28637
law 28640
subst 28639 28398 28361 28408 28641
= 1 28638
addS 28398 1
law 28644
subst 28643 28637 28633 28645 28641
subst 28636 28637 28602 28642 28646
= 28630 193
+ 28624 1
+ 894 5
= 28649 28650
+ 502 1
+ 915 5
= 28652 28653
all 28654
spec 29 59 2540
spec 28655 1 28656
spec 28651 5 28657
refl 28628
law 28659
subst 28648 28627 28632 28658 28660
subst 28631 28633 28602 28647 28661
addS 60 5
law 28663
subst 28626 28628 28602 28662 28664
= 28621 16740
subst 28666 58 60 2540 26762
subst 28622 28623 28602 28665 28667
mulS 6 1
law 28669
subst 28620 26760 28602 28668 28670
intro 28671
gen 28672
mp 28605 28618 28673
gen 28674
mp 63 28600 28675
intro 28676
* 51 193
= 28678 193
imp 56 28679
all 28680
* 51 0
= 28682 0
ind 56
mul0 51
law 28685
mp 28683 28684 28686
* 51 6
= 28688 1
+ 55 51
+ 218 51
= 28691 1
+ 55 0
s 28693
+ 218 0
s 28695
= 28696 1
subst 11375 55 1 2540 11377
= 28696 193
add0 55
law 28700
refl 28694
law 28702
subst 28699 28693 55 28701 28703
subst 28697 11348 193 28698 28704
addS 55 0
law 28706
subst 28692 28694 193 28705 28707
mulS 51 1
law 28709
subst 28689 28690 193 28708 28710
intro 28711
gen 28712
mp 28681 28687 28713
mp 57 28677 28714
intro 28715
= 22627 1
+ 10306 1
+ 7192 5
= 28719 1
= 28719 13
refl 28718
law 28722
subst 28721 10306 0 28375 28723
subst 28720 2 1 17433 28724
mulS 1 0
law 28726
subst 28717 28718 1 28725 28727
gen 28728
mp 54 28716 28729
intro 28730
* 0 193
= 28732 0
imp 49 28733
all 28734
* 0 0
= 28736 0
ind 49
mul0 0
law 28739
mp 28737 28738 28740
* 0 6
= 28742 1
+ 48 0
+ 17436 0
= 28745 1
add0 48
law 28747
subst 28746 48 0 2540 28748
mulS 0 1
law 28750
subst 28743 28744 0 28749 28751
intro 28752
gen 28753
mp 28735 28741 28754
mp 50 28731 28755
intro 28756
= 113 25
imp 28758 5395
= 128 8
imp 28760 11677
all 28761
spec 40 17 2540
spec 28762 5 28763
spec 28759 1 28764
= 135 1
= 27651 1
spec 14 5 5165
subst 28767 13 8 28768 2540
subst 28766 42 8 28769 27687
mp 36 28765 28770
intro 28771
gen 28772
gen 28773
gen 28774
mp 47 28757 28775
intro 28776
+ 17 193
= 28778 27593
imp 28779 37
imp 38 28780
all 28781
= 11361 4508
imp 28783 104
ind 38
subst 28328 4508 1 11365 2540
subst 1165 11361 1 28786 27610
intro 28787
mp 28784 28785 28788
= 27647 9
inj 25 8
law 28791
+ 112 6
= 28793 1
subst 28794 27593 9 28554 2540
= 1 28793
addS 17 1
law 28797
refl 28778
law 28799
subst 28796 28778 27647 28798 28800
subst 27649 28778 9 28795 28801
mp 28790 28792 28802
mp 36 2540 28803
intro 28804
intro 28805
gen 28806
mp 28782 28789 28807
gen 28808
gen 28809
mp 41 28777 28810
intro 28811
+ 112 18
= 28813 1
+ 18532 5
= 28815 1
+ 22585 1
+ 17 112
+ 28818 1
= 28819 23272
spec 22541 17 22542
spec 28820 1 28821
= 28815 13
spec 15281 5 15282
refl 19
law 28825
subst 28823 18 22585 28824 28826
subst 28816 28817 31 28822 28827
= 1 28815
+ 18532 1
= 28830 23271
spec 15333 5 15334
spec 28831 1 28832
subst 28829 19 20 28833 28826
subst 28814 19 31 28828 28834
gen 28835
gen 28836
gen 28837
mp 35 28812 28838
intro 28839
+ 17 13
+ 135 17
= 1 28842
spec 15333 1 15334
spec 22540 5 28844
refl 26
law 28846
subst 28843 26 28841 28845 28847
= 28813 113
refl 20
law 28850
subst 28849 8 13 22817 28851
subst 28814 28841 26 28848 28852
subst 28816 20 26 28853 28833
gen 28854
gen 28855
gen 28856
mp 30 28840 28857
intro 28858
+ 18 193
+ 17 27593
= 28860 28861
imp 21 28862
all 28863
+ 8 0
+ 5 4508
= 28865 28866
ind 21
+ 18 0
= 28869 1
= 18 25
= 1 11361
refl 4508
law 28873
subst 28872 4508 1 11365 28874
refl 8
law 28876
subst 28871 1 4508 28875 28877
add0 8
law 28879
subst 28870 8 28866 28878 28880
mp 28867 28868 28881
+ 18532 6
= 28883 1
s 19
s 28815
= 28886 1
s 20
s 28813
= 28889 1
+ 17 9
+ 112 28507
= 28892 113
= 1 27605
subst 28894 27593 9 28554 27621
refl 28891
law 28896
subst 28893 9 27593 28895 28897
= 1 28892
addS 17 8
law 28900
subst 28899 28891 28888 28901 28897
subst 28890 28891 28861 28898 28902
= 28886 193
refl 28885
law 28905
subst 28904 19 20 2540 28906
subst 28887 28888 28861 28903 28907
addS 18 1
law 28909
subst 28884 28885 28861 28908 28910
intro 28911
gen 28912
mp 28864 28882 28913
gen 28914
gen 28915
mp 24 28859 28916
intro 28917
= 27593 25013
imp 14 28919
all 28920
= 4508 2
ind 14
+ 0 5
= 1 28924
refl 2
law 28926
subst 28925 2 1 17433 28927
subst 28326 1 2 28928 11365
mp 28922 28923 28929
= 28507 1
s 13
= 1 25016
spec 11 1 2540
spec 10 5 28934
subst 28933 25013 28932 28935 25046
= 28507 193
refl 9
law 28938
subst 28937 8 13 2540 28939
subst 28931 28932 25013 28936 28940
subst 27606 9 25013 28941 28554
intro 28942
gen 28943
mp 28921 28930 28944
gen 28945
mp 16 28918 28946
intro 28947
+ 6 193
s 27593
= 28949 28950
imp 10 28951
all 28952
+ 193 0
= 28954 11360
ind 10
+ 6 0
= 28957 1
subst 27547 1 4508 28875 27569
add0 193
law 28960
subst 28958 193 11360 28959 28961
mp 28955 28956 28962
+ 168 6
= 28964 1
s 7
s 25019
= 28967 1
s 9
s 28507
= 28970 193
refl 28969
law 28972
subst 28971 9 27593 28895 28973
= 28967 193
refl 28966
law 28976
subst 28975 7 9 2540 28977
subst 28968 28969 28950 28974 28978
addS 6 1
law 28980
subst 28965 28966 28950 28979 28981
intro 28982
gen 28983
mp 28953 28963 28984
gen 28985
mp 12 28948 28986
intro 28987
+ 0 193
= 28989 193
imp 3 28990
all 28991
= 7202 0
ind 3
mp 28993 28994 7204
+ 0 6
= 28996 1
s 2
s 28924
= 28999 193
refl 28998
law 29001
subst 29000 2 1 2540 29002
addS 0 1
law 29004
subst 28997 28998 193 29003 29005
intro 29006
gen 29007
mp 28992 28995 29008
mp 4 28988 29009"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 5
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 5
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 9
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 6
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 4
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 9
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 11
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 11
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 2
theorem result14 : part14.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part14.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 5 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 9 result8
    (link Peanis.Theory.pa target part8.rest 6 result9
    (link Peanis.Theory.pa target part9.rest 4 result10
    (link Peanis.Theory.pa target part10.rest 9 result11
    (link Peanis.Theory.pa target part11.rest 11 result12
    (link Peanis.Theory.pa target part12.rest 11 result13
    (link Peanis.Theory.pa target part13.rest 2 result14 bodyOk)))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * (Nat.succ (Nat.succ 0)))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ n2) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n3 = 0) → (n4 = 0)) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n3) → False)) → False) → ((∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n3) → False)) → False) → ((((n3 * n4) + n6) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n5 = n4)) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n6 : Nat, (((((Nat.succ (Nat.succ 0)) * n6) + n5) = n4) → False)) → False) → False)) → False)) → False)) → False) → (n5 = 0))))))) → ((∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * (Nat.succ (Nat.succ 0)))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ n2) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n3 = 0) → (n4 = 0)) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n3) → False)) → False) → ((∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n3) → False)) → False) → ((((n3 * n4) + n6) = n1) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n5 = n4)) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n6 : Nat, (((((Nat.succ (Nat.succ 0)) * n6) + n5) = n4) → False)) → False) → False)) → False)) → False)) → False) → (n5 = (Nat.succ 0)))))))) → ((∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ n2) + n4) = n3) → False)) → False) → (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n3) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ (n13 * (Nat.succ (Nat.succ 0)))) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n4) + n12) = (Nat.succ ((Nat.succ n3) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n3) * n11))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n4 = 0) → (n5 = 0)) → ((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = n4) → False)) → False) → ((∀ n10 : Nat, (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = n4) → False)) → False) → ((((n4 * n5) + n10) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n6 = n5)) → ((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n10 : Nat, (((((Nat.succ (Nat.succ 0)) * n10) + n6) = n5) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n3) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ (n13 * (Nat.succ (Nat.succ 0)))) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ n3) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n3) * n11))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n7 = 0) → (n8 = 0)) → ((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = n7) → False)) → False) → ((∀ n10 : Nat, (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = n7) → False)) → False) → ((((n7 * n8) + n10) = n1) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n9 = n8)) → ((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n10 : Nat, (((((Nat.succ (Nat.succ 0)) * n10) + n9) = n8) → False)) → False) → False)) → False)) → False)) → False) → (n6 = n9))))))))))))))) → ((∀ n3 : Nat, ((((Nat.succ n0) + n3) = n1) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n2)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * (Nat.succ (Nat.succ 0)))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ n2) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n3)))))))) → ((((n3 = 0) → (n4 = 0)) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n3)) → (∃ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n3)) ∧ (((n3 * n4) + n6) = n0))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n5 = n4)) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ (Nat.succ 0)))) → ((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n6 : Nat, ((((Nat.succ (Nat.succ 0)) * n6) + n5) = n4))))) → (n5 = 0))))))) → ((∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n2)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * (Nat.succ (Nat.succ 0)))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ n2) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n3)))))))) → ((((n3 = 0) → (n4 = 0)) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n3)) → (∃ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n3)) ∧ (((n3 * n4) + n6) = n1))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n5 = n4)) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ (Nat.succ 0)))) → ((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n6 : Nat, ((((Nat.succ (Nat.succ 0)) * n6) + n5) = n4))))) → (n5 = (Nat.succ 0)))))))) → ((∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n2) + n4) = n3)) → (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n3)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ (n13 * (Nat.succ (Nat.succ 0)))) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n4) + n12) = (Nat.succ ((Nat.succ n3) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n3) * n11))) + n4)))))))) → ((((n4 = 0) → (n5 = 0)) ∧ ((∃ n10 : Nat, (((Nat.succ 0) + n10) = n4)) → (∃ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n10) + n11) = n4)) ∧ (((n4 * n5) + n10) = n0))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n6 = n5)) ∧ ((∃ n10 : Nat, (((Nat.succ 0) + n10) = (Nat.succ (Nat.succ 0)))) → ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n10 : Nat, ((((Nat.succ (Nat.succ 0)) * n10) + n6) = n5))))) → ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n3)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ (n13 * (Nat.succ (Nat.succ 0)))) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ n3) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n3) * n11))) + n7)))))))) → ((((n7 = 0) → (n8 = 0)) ∧ ((∃ n10 : Nat, (((Nat.succ 0) + n10) = n7)) → (∃ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n10) + n11) = n7)) ∧ (((n7 * n8) + n10) = n1))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n9 = n8)) ∧ ((∃ n10 : Nat, (((Nat.succ 0) + n10) = (Nat.succ (Nat.succ 0)))) → ((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n10 : Nat, ((((Nat.succ (Nat.succ 0)) * n10) + n9) = n8))))) → (n6 = n9))))))))))))))) → (∃ n3 : Nat, (((Nat.succ n0) + n3) = n1)))))))) :=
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
