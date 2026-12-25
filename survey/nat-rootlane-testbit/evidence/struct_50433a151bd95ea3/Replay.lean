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
bot
imp 2 3
s 1
s 5
v n0
+ 6 7
= 8 5
imp 9 3
all 10
imp 11 3
= 7 1
imp 12 13
v n2
= 15 1
imp 16 13
= 8 6
imp 18 3
all 19
imp 20 3
+ 5 7
v n3
= 22 23
imp 24 3
all 25
imp 26 3
* 5 0
s 28
= 8 29
imp 30 3
all 31
imp 32 3
* 7 29
+ 34 5
= 15 35
imp 36 3
all 37
imp 38 3
imp 39 3
imp 33 40
imp 41 3
s 15
+ 43 7
v n6
= 44 45
imp 46 3
all 47
imp 48 3
s 0
+ 50 7
* 43 23
s 52
= 51 53
imp 54 3
all 55
imp 56 3
v n4
* 7 53
+ 59 0
= 58 60
imp 61 3
all 62
imp 63 3
imp 64 3
imp 57 65
imp 66 3
* 0 6
s 68
+ 69 7
s 43
* 71 23
s 72
= 70 73
imp 74 3
all 75
imp 76 3
* 7 73
+ 78 68
= 58 79
imp 80 3
all 81
imp 82 3
imp 83 3
imp 77 84
imp 85 3
imp 67 86
imp 49 87
all 88
all 89
s 23
+ 91 7
s 58
* 93 0
s 94
= 92 95
imp 96 3
all 97
imp 98 3
* 7 95
+ 100 23
= 15 101
imp 102 3
all 103
imp 104 3
imp 105 3
imp 99 106
imp 107 3
imp 108 3
imp 90 109
imp 110 3
imp 111 3
imp 42 112
imp 113 3
imp 114 3
all 115
imp 116 3
imp 117 3
all 118
imp 119 3
+ 0 7
= 121 58
imp 122 3
all 123
imp 124 3
+ 93 7
= 126 68
imp 127 3
all 128
imp 129 3
imp 130 3
imp 125 131
imp 132 3
imp 133 3
imp 120 134
imp 135 3
imp 136 3
all 137
imp 138 3
imp 27 139
imp 21 140
imp 141 3
imp 17 142
imp 143 3
imp 144 3
imp 14 145
imp 146 3
= 7 0
imp 147 148
all 149
v n8
= 44 151
imp 152 3
all 153
imp 154 3
imp 155 87
all 156
all 157
v n5
s 159
+ 160 7
s 45
* 162 0
s 163
= 161 164
imp 165 3
all 166
imp 167 3
* 7 164
+ 169 159
= 15 170
imp 171 3
all 172
imp 173 3
imp 174 3
imp 168 175
imp 176 3
imp 177 3
imp 158 178
imp 179 3
imp 180 3
imp 42 181
imp 182 3
imp 183 3
all 184
imp 185 3
imp 186 3
all 187
imp 188 3
imp 16 2
= 51 58
imp 191 3
all 192
imp 193 3
* 23 15
+ 195 7
= 196 159
imp 197 3
imp 194 198
imp 199 3
imp 200 3
all 201
imp 202 3
imp 27 203
imp 204 3
imp 190 205
imp 206 3
= 6 1
imp 208 148
= 22 6
imp 210 3
all 211
imp 212 3
= 51 6
imp 214 3
all 215
imp 216 3
* 6 7
+ 218 0
= 219 15
imp 220 3
all 221
imp 222 3
imp 223 3
imp 217 224
imp 225 3
imp 213 226
imp 227 3
imp 209 228
imp 229 3
= 7 5
imp 230 231
imp 207 232
imp 189 233
all 234
all 235
all 236
= 44 0
imp 238 3
all 239
imp 240 3
= 196 45
imp 242 3
imp 194 243
imp 244 3
imp 245 3
all 246
imp 247 3
imp 27 248
imp 249 3
imp 190 250
imp 251 3
imp 230 13
imp 252 253
imp 189 254
all 255
all 256
all 257
imp 241 258
all 259
imp 260 3
imp 237 261
imp 262 3
imp 150 263
imp 4 264
all 265
all 266"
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
+ 51 1
= 216 5
imp 217 89
all 218
imp 219 89
imp 220 197
all 221
= 7 17
imp 223 89
all 224
imp 225 89
imp 200 226
all 227
all 228
s 127
+ 230 1
v n5
s 232
= 231 233
imp 234 89
all 235
imp 236 89
* 230 5
+ 238 112
= 239 232
* 230 1
+ 241 17
= 242 232
imp 243 204
imp 240 244
imp 237 245
all 246
all 247
all 248
all 249
all 250
all 251
s 112
+ 253 1
= 254 232
imp 255 89
all 256
imp 257 89
* 127 112
+ 259 17
= 260 232
imp 261 89
imp 258 262
imp 263 89
= 7 232
imp 265 89
all 266
imp 267 89
* 127 5
+ 269 1
= 270 232
imp 271 89
imp 268 272
imp 273 89
= 112 5
= 17 1
imp 276 89
imp 275 277
imp 278 89
imp 274 279
imp 264 280
all 281
all 282
all 283
all 284
all 285
all 286
= 17 0
= 5 112
imp 288 289
= 216 112
imp 291 89
all 292
imp 293 89
= 169 112
imp 295 89
all 296
imp 297 89
* 112 1
+ 299 17
= 300 127
imp 301 89
all 302
imp 303 89
imp 304 89
imp 298 305
imp 306 89
imp 294 307
imp 308 89
imp 290 309
imp 310 89
= 1 112
imp 288 312
= 7 112
imp 314 89
all 315
imp 316 89
+ 299 5
= 318 127
imp 319 89
all 320
imp 321 89
imp 322 89
imp 317 323
imp 324 89
imp 294 325
imp 326 89
imp 313 327
imp 328 89
imp 329 104
imp 311 330
all 331
all 332
all 333
all 334
+ 69 1
= 336 112
imp 337 89
imp 317 338
imp 339 89
imp 340 329
all 341
all 342
all 343
all 344
s 51
= 346 0
= 1 51
imp 347 348
= 216 346
imp 350 89
all 351
imp 352 89
= 7 346
imp 354 89
all 355
imp 356 89
* 346 1
+ 358 5
= 359 51
imp 360 89
all 361
imp 362 89
imp 363 89
imp 357 364
imp 365 89
imp 353 366
imp 367 89
imp 349 368
imp 369 89
imp 370 348
all 371
imp 186 89
imp 373 204
all 374
all 375
+ 346 1
= 377 112
imp 378 89
all 379
imp 380 89
= 216 17
imp 382 89
all 383
imp 384 89
= 113 51
imp 386 89
all 387
imp 388 89
imp 389 191
= 5 0
imp 391 191
* 51 5
s 393
= 377 394
imp 395 89
all 396
imp 397 89
* 1 394
+ 399 51
= 17 400
imp 401 89
all 402
imp 403 89
imp 404 89
imp 398 405
imp 406 89
v n6
= 169 408
imp 409 89
all 410
imp 411 89
* 168 112
s 413
= 7 414
imp 415 89
all 416
imp 417 89
* 1 414
+ 419 5
= 127 420
imp 421 89
all 422
imp 423 89
imp 424 89
imp 418 425
imp 426 89
v n8
* 5 428
s 429
+ 430 1
s 168
* 432 112
s 433
= 431 434
imp 435 89
all 436
imp 437 89
* 1 434
+ 439 429
= 127 440
imp 441 89
all 442
imp 443 89
imp 444 89
imp 438 445
imp 446 89
imp 427 447
imp 412 448
all 449
all 450
s 238
= 254 452
imp 453 89
all 454
imp 455 89
* 1 452
+ 457 112
= 17 458
imp 459 89
all 460
imp 461 89
imp 462 89
imp 456 463
imp 464 89
imp 465 89
imp 451 466
imp 467 89
imp 468 89
imp 407 469
imp 470 89
imp 471 89
all 472
imp 473 89
imp 474 89
all 475
imp 476 89
= 8 112
imp 478 89
all 479
imp 480 89
* 5 127
= 254 482
imp 483 89
all 484
imp 485 89
imp 486 89
imp 481 487
imp 488 89
imp 489 89
imp 477 490
imp 491 89
imp 492 89
all 493
imp 494 89
imp 385 495
imp 381 496
imp 497 89
imp 392 498
imp 499 89
imp 500 89
imp 390 501
imp 502 89
imp 503 495
imp 385 504
imp 381 505
all 506
all 507
all 508
= 25 69
imp 510 89
all 511
imp 512 89
imp 220 513
all 514
all 515
= 70 5
imp 517 89
all 518
imp 519 89
imp 192 108
imp 520 521
all 522
all 523
= 169 0
imp 525 89
all 526
imp 527 89
* 5 232
s 529
+ 530 1
= 531 434
imp 532 89
all 533
imp 534 89
+ 439 529
= 127 536
imp 537 89
all 538
imp 539 89
imp 540 89
imp 535 541
imp 542 89
imp 427 543
imp 528 544
all 545
all 546
imp 407 89
imp 547 548
imp 549 89
imp 550 89
imp 407 551
imp 552 89
imp 553 89
all 554
imp 555 89
imp 556 89
all 557
imp 558 89
all 559
= 216 6
imp 561 89
all 562
imp 563 89
all 564
= 216 69
imp 566 89
all 567
imp 568 89
imp 220 569
imp 385 570
all 571
all 572
= 299 17
imp 574 89
all 575
imp 576 89
= 299 69
imp 578 89
all 579
imp 580 89
imp 577 581
all 582
all 583
all 584
imp 173 108
all 586
all 587
= 59 17
imp 589 89
all 590
imp 591 89
imp 481 592
imp 220 593
all 594
imp 121 89
imp 595 596
imp 597 89
imp 598 89
imp 220 599
imp 600 89
imp 601 89
all 602
imp 603 89
all 604
all 605
= 7 253
imp 607 89
all 608
imp 609 89
* 253 1
+ 611 5
= 612 17
imp 613 89
all 614
imp 615 89
imp 616 89
imp 610 617
imp 618 89
imp 619 89
all 620
imp 621 89
all 622
all 623
* 414 1
+ 625 5
= 626 127
imp 627 89
all 628
imp 629 89
imp 630 89
imp 418 631
imp 632 89
imp 633 427
all 634
all 635
all 636
all 637
imp 427 89
all 639
imp 640 89
all 641
all 642
all 643
* 5 5
* 5 645
s 646
= 58 647
imp 648 89
all 649
imp 650 89
imp 220 651
all 652
* 112 17
* 654 59
* 148 70
= 655 656
all 657
all 658
all 659
all 660
= 216 127
imp 662 89
all 663
imp 664 89
= 8 127
imp 666 89
all 667
imp 668 89
= 59 232
imp 670 89
all 671
imp 672 89
imp 669 673
imp 220 674
all 675
= 25 112
imp 677 89
all 678
imp 679 89
* 168 232
s 681
* 682 5
* 253 232
s 684
* 685 1
s 686
= 683 687
imp 688 89
all 689
imp 690 89
imp 691 89
all 692
imp 693 89
imp 226 694
imp 680 695
imp 676 696
imp 665 697
all 698
all 699
all 700
all 701
s 70
* 5 703
+ 704 1
* 17 705
s 706
s 69
* 708 703
= 707 709
all 710
all 711
all 712
= 59 112
imp 714 89
all 715
imp 716 89
imp 204 717
imp 220 718
all 719
* 6 127
s 721
* 722 1
* 253 127
s 724
* 725 17
s 726
= 723 727
imp 728 89
all 729
imp 730 89
imp 317 731
all 732
imp 733 89
all 734
imp 735 89
imp 720 736
imp 385 737
all 738
all 739
s 611
+ 654 5
* 741 742
+ 17 743
* 1 742
+ 745 17
* 746 253
+ 747 5
= 744 748
all 749
all 750
all 751
all 752
= 169 725
imp 754 89
all 755
imp 756 89
* 1 725
+ 758 17
= 232 759
imp 760 89
all 761
imp 762 89
imp 763 89
imp 757 764
imp 765 89
* 725 1
= 767 5
imp 768 89
all 769
imp 770 89
+ 232 5
= 772 759
imp 773 89
all 774
imp 775 89
imp 776 89
imp 757 777
imp 778 89
imp 771 779
imp 766 780
all 781
all 782
all 783
all 784
all 785
= 59 127
imp 787 89
all 788
imp 789 89
imp 481 790
imp 220 791
all 792
= 5 759
imp 794 89
all 795
imp 796 89
imp 797 89
imp 757 798
imp 799 89
= 169 232
imp 801 89
all 802
imp 803 89
* 168 408
s 805
= 7 806
imp 807 89
all 808
imp 809 89
v n7
* 1 806
+ 812 5
= 811 813
imp 814 89
all 815
imp 816 89
imp 817 89
imp 810 818
imp 819 89
= 112 813
imp 821 89
all 822
imp 823 89
imp 824 89
imp 810 825
imp 826 89
imp 820 827
imp 804 828
all 829
all 830
imp 831 89
imp 800 832
imp 833 89
imp 834 89
all 835
imp 836 89
imp 481 837
imp 793 838
imp 294 839
all 840
all 841
all 842
all 843
imp 427 669
all 845
all 846
all 847
all 848
= 169 253
imp 850 89
all 851
imp 852 89
+ 611 17
= 854 127
imp 855 89
all 856
imp 857 89
imp 858 89
imp 853 859
imp 860 89
= 612 127
imp 862 89
all 863
imp 864 89
imp 865 89
imp 610 866
imp 867 89
imp 868 104
imp 861 869
all 870
all 871
all 872
all 873
imp 427 633
all 875
all 876
all 877
all 878
= 7 725
imp 880 89
all 881
imp 882 89
+ 758 5
= 232 884
imp 885 89
all 886
imp 887 89
imp 888 89
imp 883 889
imp 890 89
imp 891 104
imp 766 892
all 893
all 894
all 895
all 896
all 897
= 128 5
imp 899 89
all 900
imp 901 89
* 168 127
s 903
= 7 904
imp 905 89
all 906
imp 907 89
* 1 904
+ 909 5
= 112 910
imp 911 89
all 912
imp 913 89
imp 914 89
imp 908 915
imp 916 89
imp 820 917
imp 804 918
all 919
all 920
imp 921 89
all 922
imp 923 89
imp 902 924
imp 595 925
imp 220 926
all 927
all 928
all 929
all 930
* 168 811
s 932
= 7 933
imp 934 89
all 935
imp 936 89
* 1 933
+ 938 5
= 428 939
imp 940 89
all 941
imp 942 89
imp 943 89
imp 937 944
imp 945 89
imp 946 427
imp 412 947
all 948
all 949
imp 950 89
imp 465 951
imp 952 89
imp 953 89
all 954
imp 955 89
imp 956 89
all 957
imp 958 89
all 959
all 960
all 961
all 962
* 168 428
s 964
= 7 965
imp 966 89
all 967
imp 968 89
v n9
* 1 965
+ 971 5
= 970 972
imp 973 89
all 974
imp 975 89
imp 976 89
imp 969 977
imp 978 89
imp 979 820
imp 804 980
all 981
all 982
= 232 910
imp 984 89
all 985
imp 986 89
imp 987 89
imp 908 988
imp 989 89
imp 990 820
imp 298 991
imp 983 992
all 993
all 994
all 995
all 996
all 997
all 998
all 999
* 5 811
s 1001
+ 1002 1
= 1003 434
imp 1004 89
all 1005
imp 1006 89
+ 439 1001
= 127 1008
imp 1009 89
all 1010
imp 1011 89
imp 1012 89
imp 1007 1013
imp 1014 89
imp 427 1015
imp 412 1016
all 1017
all 1018
imp 1019 466
imp 1020 89
imp 1021 89
imp 407 1022
imp 1023 89
imp 1024 89
all 1025
imp 1026 89
imp 1027 89
all 1028
imp 1029 89
s 408
= 169 1031
imp 1032 89
all 1033
imp 1034 89
imp 1035 1016
all 1036
all 1037
* 112 232
s 1039
+ 1040 1
s 230
* 1042 5
s 1043
= 1041 1044
imp 1045 89
all 1046
imp 1047 89
* 1 1044
+ 1049 1039
= 17 1050
imp 1051 89
all 1052
imp 1053 89
imp 1054 89
imp 1048 1055
imp 1056 89
imp 1057 89
imp 1038 1058
imp 1059 89
imp 1060 89
imp 407 1061
imp 1062 89
imp 1063 89
all 1064
imp 1065 89
imp 1066 89
all 1067
imp 1068 89
imp 1030 1069
all 1070
all 1071
all 1072
imp 1030 89
all 1074
imp 1075 89
all 1076
all 1077
* 5 408
s 1079
+ 1080 1
= 1081 434
imp 1082 89
all 1083
imp 1084 89
+ 439 1079
= 127 1086
imp 1087 89
all 1088
imp 1089 89
imp 1090 89
imp 1085 1091
imp 1092 89
imp 427 1093
imp 528 1094
all 1095
all 1096
= 254 394
imp 1098 89
all 1099
imp 1100 89
+ 399 112
= 17 1102
imp 1103 89
all 1104
imp 1105 89
imp 1106 89
imp 1101 1107
imp 1108 89
imp 1109 89
imp 1097 1110
imp 1111 89
imp 1112 89
imp 407 1113
imp 1114 89
imp 1115 89
all 1116
imp 1117 89
imp 1118 89
all 1119
imp 1120 89
imp 1121 348
all 1122
all 1123
= 254 1044
imp 1125 89
all 1126
imp 1127 89
+ 1049 112
= 17 1129
imp 1130 89
all 1131
imp 1132 89
imp 1133 89
imp 1128 1134
imp 1135 89
imp 1136 89
imp 1038 1137
imp 1138 89
imp 1139 89
imp 407 1140
imp 1141 89
imp 1142 89
all 1143
imp 1144 89
imp 1145 89
all 1146
imp 1147 89
= 169 811
imp 1149 89
all 1150
imp 1151 89
imp 1152 448
all 1153
all 1154
* 233 5
s 1156
= 254 1157
imp 1158 89
all 1159
imp 1160 89
* 1 1157
+ 1162 112
= 17 1163
imp 1164 89
all 1165
imp 1166 89
imp 1167 89
imp 1161 1168
imp 1169 89
imp 1170 89
imp 1155 1171
imp 1172 89
imp 1173 89
imp 407 1174
imp 1175 89
imp 1176 89
all 1177
imp 1178 89
imp 1179 89
all 1180
imp 1181 89
* 1 112
= 5 1183
imp 1184 89
imp 1182 1185
imp 1186 89
imp 1187 89
all 1188
imp 1189 89
imp 1148 1190
all 1191
all 1192
all 1193
= 231 1157
imp 1195 89
all 1196
imp 1197 89
+ 1162 127
= 17 1199
imp 1200 89
all 1201
imp 1202 89
imp 1203 89
imp 1198 1204
imp 1205 89
imp 1206 89
imp 1155 1207
imp 1208 89
imp 1209 89
imp 407 1210
imp 1211 89
imp 1212 89
all 1213
imp 1214 89
imp 1215 89
all 1216
imp 1217 89
imp 1182 104
imp 1218 1219
all 1220
all 1221
all 1222
all 1223
* 5 970
s 1225
+ 1226 1
= 1227 434
imp 1228 89
all 1229
imp 1230 89
+ 439 1225
= 127 1232
imp 1233 89
all 1234
imp 1235 89
imp 1236 89
imp 1231 1237
imp 1238 89
imp 427 1239
imp 412 1240
all 1241
all 1242
imp 1243 466
imp 1244 89
imp 1245 89
imp 407 1246
imp 1247 89
imp 1248 89
all 1249
imp 1250 89
imp 1251 89
all 1252
imp 1253 89
+ 428 408
= 169 1255
imp 1256 89
all 1257
imp 1258 89
imp 1259 1240
all 1260
all 1261
* 232 112
s 1263
+ 1264 1
+ 408 127
s 1266
* 1267 5
s 1268
= 1265 1269
imp 1270 89
all 1271
imp 1272 89
* 1 1269
+ 1274 1263
= 17 1275
imp 1276 89
all 1277
imp 1278 89
imp 1279 89
imp 1273 1280
imp 1281 89
imp 1282 89
imp 1262 1283
imp 1284 89
imp 1285 89
imp 407 1286
imp 1287 89
imp 1288 89
all 1289
imp 1290 89
imp 1291 89
all 1292
imp 1293 89
imp 1254 1294
all 1295
all 1296
imp 1030 1297
all 1298
all 1299
all 1300
= 169 428
imp 1302 89
all 1303
imp 1304 89
imp 1305 1240
all 1306
all 1307
* 1031 5
s 1309
= 231 1310
imp 1311 89
all 1312
imp 1313 89
* 1 1310
+ 1315 127
= 17 1316
imp 1317 89
all 1318
imp 1319 89
imp 1320 89
imp 1314 1321
imp 1322 89
imp 1323 89
imp 1308 1324
imp 1325 89
imp 1326 89
imp 407 1327
imp 1328 89
imp 1329 89
all 1330
imp 1331 89
imp 1332 89
all 1333
imp 1334 89
imp 1152 1240
all 1336
all 1337
imp 1338 1171
imp 1339 89
imp 1340 89
imp 407 1341
imp 1342 89
imp 1343 89
all 1344
imp 1345 89
imp 1346 89
all 1347
imp 1348 89
imp 1349 520
imp 1335 1350
imp 132 1351
all 1352
all 1353
all 1354
all 1355
all 1356
imp 1030 220
all 1358
all 1359
imp 220 1360
all 1361
= 216 232
imp 1363 89
all 1364
imp 1365 89
imp 1349 108
imp 1335 1367
imp 132 1368
imp 1366 1369
all 1370
all 1371
all 1372
all 1373
all 1374
= 377 232
imp 1376 89
all 1377
imp 1378 89
+ 232 1
= 1380 51
imp 1381 89
all 1382
imp 1383 89
imp 1384 288
= 112 0
imp 1386 288
v n10
* 5 1388
s 1389
+ 1390 1
= 1391 434
imp 1392 89
all 1393
imp 1394 89
+ 439 1389
= 127 1396
imp 1397 89
all 1398
imp 1399 89
imp 1400 89
imp 1395 1401
imp 1402 89
imp 427 1403
imp 1305 1404
all 1405
all 1406
= 254 1310
imp 1408 89
all 1409
imp 1410 89
+ 1315 112
= 17 1412
imp 1413 89
all 1414
imp 1415 89
imp 1416 89
imp 1411 1417
imp 1418 89
imp 1419 89
imp 1407 1420
imp 1421 89
imp 1422 89
imp 407 1423
imp 1424 89
imp 1425 89
all 1426
imp 1427 89
imp 1428 89
all 1429
imp 1430 89
= 8 232
imp 1432 89
all 1433
imp 1434 89
+ 233 1
= 1436 1079
imp 1437 89
all 1438
imp 1439 89
imp 1440 89
imp 1435 1441
imp 1442 89
imp 1443 89
imp 1431 1444
imp 1445 89
imp 1446 89
all 1447
imp 1448 89
imp 665 1449
imp 1379 1450
imp 1451 89
imp 1387 1452
imp 1453 89
imp 1454 89
imp 1385 1455
imp 1456 89
= 254 17
imp 1458 89
all 1459
imp 1460 89
= 231 5
imp 1462 89
all 1463
imp 1464 89
imp 1254 1465
imp 1461 1466
imp 1457 1467
imp 665 1468
imp 1379 1469
all 1470
all 1471
all 1472
all 1473
all 1474
imp 669 680
imp 1254 1476
imp 1457 1477
imp 1379 1478
all 1479
all 1480
all 1481
all 1482
all 1483
imp 1379 1468
all 1485
all 1486
all 1487
all 1488
all 1489
imp 340 89
all 1491
imp 1492 89
imp 1493 89
all 1494
imp 1495 89
imp 220 1496
all 1497
all 1498
= 1 17
imp 391 1500
+ 70 5
= 1502 112
imp 1503 89
all 1504
imp 1505 89
imp 1506 89
imp 226 1507
imp 1508 89
imp 385 1509
imp 1510 89
imp 1501 1511
imp 1512 89
imp 1513 89
all 1514
imp 1515 89
all 1516
all 1517
imp 288 391
= 7 127
imp 1520 89
all 1521
imp 1522 89
+ 654 1
= 1524 127
imp 1525 89
imp 1523 1526
imp 1527 89
imp 1528 89
all 1529
imp 1530 89
imp 294 1531
imp 1532 89
imp 1519 1533
imp 1534 89
imp 329 340
imp 1535 1536
imp 294 1537
all 1538
all 1539
all 1540
all 1541
imp 329 337
imp 1535 1543
all 1544
all 1545
all 1546
all 1547
imp 385 1493
imp 1549 89
imp 392 1550
imp 1551 89
all 338
imp 1553 89
imp 1552 1554
all 1555
all 1556
all 1557
= 231 112
imp 1559 89
all 1560
imp 1561 89
s 133
+ 1563 1
= 1564 135
imp 1565 89
all 1566
imp 1567 89
imp 108 1568
imp 1562 1569
all 1570
all 1571
all 1572
all 1573
* 17 6
= 254 1575
imp 1576 89
all 1577
imp 1578 89
imp 1552 1579
imp 385 1580
all 1581
all 1582
all 1583
+ 148 1
= 1585 127
imp 1586 89
all 1587
imp 1588 89
imp 204 1589
imp 1589 204
imp 1591 89
imp 1590 1592
imp 1593 89
imp 1535 1594
imp 294 1595
all 1596
all 1597
all 1598
all 1599
imp 1254 669
imp 680 1601
imp 1457 1602
imp 665 1603
imp 1379 1604
all 1605
all 1606
all 1607
all 1608
all 1609
= 8 0
imp 1611 89
all 1612
imp 1613 89
imp 1614 191
all 1615
imp 503 191
imp 389 1617
all 1618
all 1619
all 1620
all 1604
all 1622
all 1623
all 1624
all 1625
imp 391 89
= 377 51
imp 1628 89
all 1629
imp 1630 89
imp 1631 191
= 377 346
imp 1633 89
all 1634
imp 1635 89
* 5 346
s 1637
+ 1638 1
= 1639 434
imp 1640 89
all 1641
imp 1642 89
+ 439 1637
= 127 1644
imp 1645 89
all 1646
imp 1647 89
imp 1648 89
imp 1643 1649
imp 1650 89
imp 427 1651
imp 412 1652
all 1653
all 1654
imp 1655 466
imp 1656 89
imp 1657 89
imp 407 1658
imp 1659 89
imp 1660 89
all 1661
imp 1662 89
imp 1663 89
all 1664
imp 1665 89
= 254 1637
imp 1667 89
all 1668
imp 1669 89
imp 1670 89
imp 481 1671
imp 1672 89
imp 1673 89
imp 1666 1674
imp 1675 89
imp 1676 89
all 1677
imp 1678 89
imp 385 1679
imp 1636 1680
imp 1681 89
imp 392 1682
imp 1683 89
imp 1684 89
imp 1632 1685
imp 1686 89
imp 1305 1652
all 1688
all 1689
= 1436 1310
imp 1691 89
all 1692
imp 1693 89
+ 1315 232
= 17 1695
imp 1696 89
all 1697
imp 1698 89
imp 1699 89
imp 1694 1700
imp 1701 89
imp 1702 89
imp 1690 1703
imp 1704 89
imp 1705 89
imp 407 1706
imp 1707 89
imp 1708 89
all 1709
imp 1710 89
imp 1711 89
all 1712
imp 1713 89
= 1524 232
imp 1715 89
imp 1523 1716
imp 1717 89
imp 1718 89
all 1719
imp 1720 89
imp 294 1721
imp 1722 89
imp 1519 1723
imp 1724 89
= 1 5
imp 347 1726
= 359 17
imp 1728 89
all 1729
imp 1730 89
imp 1731 89
imp 357 1732
imp 1733 89
imp 353 1734
imp 1735 89
imp 1727 1736
imp 1737 89
imp 1738 348
imp 1725 1739
imp 1714 1740
all 1741
all 1742
all 1743
imp 1687 1744
imp 1627 1745
all 1746
all 1747
= 1502 0
imp 1749 89
all 1750
imp 1751 89
imp 1752 89
imp 226 1753
imp 1754 89
imp 385 1755
imp 1756 89
imp 392 1757
imp 1758 89
imp 1759 191
all 1760
all 1761
imp 288 191
imp 1523 1587
imp 1764 89
imp 1765 89
all 1766
imp 1767 89
imp 294 1768
imp 1769 89
imp 1763 1770
imp 1771 89
imp 1772 104
imp 1535 1773
all 1774
all 1775
all 1776
all 1777
imp 340 1535
all 1779
all 1780
all 1781
all 1782
= 1436 112
imp 1784 89
all 1785
imp 1786 89
imp 1738 191
imp 1725 1788
imp 1787 1789
imp 1714 1790
all 1791
all 1792
all 1793
all 1794
all 1795
= 254 5
imp 1797 89
all 1798
imp 1799 89
imp 1666 1800
all 1801
imp 1714 1789
all 1803
all 1804
all 1805
imp 1802 1806
all 1807
all 1808
= 1524 408
imp 1810 89
imp 1523 1811
imp 1812 89
imp 1813 89
all 1814
imp 1815 89
imp 294 1816
imp 1817 89
imp 1519 1818
imp 1819 89
imp 1820 1788
imp 1714 1821
all 1822
all 1823
all 1824
imp 186 1825
all 1826
imp 1827 89
imp 1744 1828
imp 1829 89
imp 1687 1830
imp 1627 1831
all 1832
all 1833
= 25 51
imp 1835 89
all 1836
imp 1837 89
= 0 0
imp 1838 1839
imp 191 1839
= 377 17
imp 1842 89
all 1843
imp 1844 89
imp 528 1016
all 1846
all 1847
imp 1848 1110
imp 1849 89
imp 1850 89
imp 407 1851
imp 1852 89
imp 1853 89
all 1854
imp 1855 89
imp 1856 89
all 1857
imp 1858 89
* 5 112
= 169 1860
imp 1861 89
all 1862
imp 1863 89
imp 1864 89
imp 204 1865
imp 1866 89
imp 1867 89
imp 1859 1868
imp 1869 89
imp 1870 89
all 1871
imp 1872 89
imp 220 1873
imp 1845 1874
imp 1875 89
imp 1841 1876
imp 1877 89
imp 1878 89
imp 1840 1879
imp 1880 89
imp 226 1881
all 1882
all 1883
= 377 127
imp 1885 89
all 1886
imp 1887 89
= 128 51
imp 1889 89
all 1890
imp 1891 89
imp 1892 391
= 231 529
imp 1894 89
all 1895
imp 1896 89
imp 1897 89
imp 669 1898
imp 1899 89
imp 1900 89
imp 1349 1901
imp 1902 89
imp 1903 89
all 1904
imp 1905 89
imp 294 1906
imp 1888 1907
imp 1908 89
imp 1519 1909
imp 1910 89
imp 1911 89
imp 1893 1912
imp 1913 89
imp 486 1914
imp 481 1915
imp 477 1916
imp 294 1917
imp 1888 1918
all 1919
all 1920
all 1921
all 1922
s 146
+ 1924 1
= 1925 148
imp 1926 89
all 1927
imp 1928 89
imp 108 1929
imp 385 1930
imp 1562 1931
all 1932
all 1933
all 1934
all 1935
imp 389 391
imp 191 391
= 169 482
imp 1939 89
all 1940
imp 1941 89
imp 1942 89
imp 204 1943
imp 1944 89
imp 1945 89
imp 1182 1946
imp 1947 89
imp 1948 89
all 1949
imp 1950 89
imp 220 1951
imp 381 1952
imp 1953 89
imp 1938 1954
imp 1955 89
imp 1956 89
imp 1937 1957
imp 1958 89
imp 1030 1959
imp 381 1960
all 1961
all 1962
all 1963
= 377 5
imp 1965 89
all 1966
imp 1967 89
= 6 0
imp 1969 191
= 216 168
imp 1971 89
all 1972
imp 1973 89
= 8 253
imp 1975 89
all 1976
imp 1977 89
s 253
+ 1979 1
= 1980 482
imp 1981 89
all 1982
imp 1983 89
imp 1984 89
imp 1978 1985
imp 1986 89
imp 1987 89
imp 477 1988
imp 1989 89
imp 1990 89
all 1991
imp 1992 89
imp 1974 1993
imp 381 1994
imp 1995 89
imp 1970 1996
imp 1997 89
imp 1998 89
imp 390 1999
imp 2000 89
imp 2001 89
all 2002
imp 2003 89
all 2004
imp 1968 2005
all 2006
= 8 51
imp 2008 89
all 2009
imp 2010 89
imp 2011 1839
imp 1839 1839
= 216 0
imp 2014 89
all 2015
imp 2016 89
* 5 17
= 216 2018
imp 2019 89
all 2020
imp 2021 89
imp 2022 89
imp 1614 2023
imp 2024 89
imp 2025 89
imp 1121 2026
imp 2027 89
imp 2028 89
all 2029
imp 2030 89
imp 2017 2031
imp 1968 2032
imp 2033 89
imp 2013 2034
imp 2035 89
imp 2036 89
imp 2012 2037
imp 2038 89
all 2039
imp 1838 1881
all 2041
all 2042
imp 503 89
all 2044
imp 2045 89
all 2046
all 2047
imp 288 89
= 231 1637
imp 2050 89
all 2051
imp 2052 89
imp 2053 89
imp 669 2054
imp 2055 89
imp 2056 89
imp 1666 2057
imp 2058 89
imp 2059 89
all 2060
imp 2061 89
imp 294 2062
imp 1636 2063
imp 2064 89
imp 1763 2065
imp 2066 89
imp 2067 89
imp 1632 2068
imp 2069 89
imp 1820 1739
imp 1714 2071
all 2072
all 2073
all 2074
= 1524 811
imp 2076 89
imp 1523 2077
imp 2078 89
imp 2079 89
all 2080
imp 2081 89
imp 294 2082
imp 2083 89
imp 1519 2084
imp 2085 89
imp 2086 1788
imp 1714 2087
all 2088
all 2089
all 2090
imp 186 2091
all 2092
imp 2093 89
imp 2075 2094
imp 2095 89
imp 2070 2096
imp 2049 2097
hyp
spec 1833 5 2099
spec 2098 1 2100
mp 1627 2101 2099
imp 2070 89
all 2103
imp 1687 89
all 2105
imp 2106 89
spec 2047 346 2099
spec 2107 5 2108
imp 1631 391
imp 1152 1652
all 2111
all 2112
imp 2113 1171
imp 2114 89
imp 2115 89
imp 407 2116
imp 2117 89
imp 2118 89
all 2119
imp 2120 89
imp 2121 89
all 2122
imp 2123 89
imp 2124 2057
imp 2125 89
imp 2126 89
all 2127
imp 2128 89
imp 294 2129
imp 1636 2130
imp 2131 89
imp 1519 2132
imp 2133 89
imp 2134 89
imp 2110 2135
imp 2136 89
imp 1386 191
= 1436 1637
imp 2139 89
all 2140
imp 2141 89
imp 2142 89
imp 1435 2143
imp 2144 89
imp 2145 89
imp 1666 2146
imp 2147 89
imp 2148 89
all 2149
imp 2150 89
imp 665 2151
imp 1636 2152
imp 2153 89
imp 2138 2154
imp 2155 89
imp 2156 89
imp 1632 2157
imp 2158 89
imp 2159 1500
spec 2160 1 2099
mp 2070 2161 2099
subst 2159 1 5 2162 2099
mp 2137 2099 2163
intro 2164
gen 2165
mp 2104 2109 2166
intro 2167
dne 2168
mp 1687 2102 2169
intro 2170
intro 2171
gen 2172
gen 2173
intro 2174
imp 1838 89
spec 198 1 2099
mp 192 2177 2099
imp 1892 191
imp 1254 1901
imp 2180 89
imp 2181 89
all 2182
imp 2183 89
imp 294 2184
imp 1888 2185
imp 2186 89
imp 1763 2187
imp 2188 89
imp 2189 89
imp 2179 2190
imp 2191 89
imp 2192 89
all 2193
imp 2194 89
imp 1384 191
imp 412 1404
all 2197
all 2198
imp 2199 466
imp 2200 89
imp 2201 89
imp 407 2202
imp 2203 89
imp 2204 89
all 2205
imp 2206 89
imp 2207 89
all 2208
imp 2209 89
= 254 1079
imp 2211 89
all 2212
imp 2213 89
imp 2214 89
imp 481 2215
imp 2216 89
imp 2217 89
imp 2210 2218
imp 2219 89
imp 2220 89
all 2221
imp 2222 89
imp 385 2223
imp 1379 2224
imp 2225 89
imp 392 2226
imp 2227 89
imp 2228 89
imp 2196 2229
imp 2230 89
imp 2231 89
all 2232
imp 2233 89
refl 5
law 2235
subst 1500 5 193 2099 2236
= 1980 1079
imp 2238 89
all 2239
imp 2240 89
imp 2241 89
imp 1978 2242
imp 2243 89
imp 2244 89
imp 2210 2245
imp 2246 89
imp 2247 89
all 2248
imp 2249 89
imp 1974 2250
imp 1379 2251
imp 2252 89
imp 1970 2253
imp 2254 89
imp 2255 89
imp 2196 2256
imp 2257 89
imp 2258 89
all 2259
imp 2260 89
spec 2006 17 2099
imp 389 89
imp 902 89
imp 2264 1523
spec 228 17 2099
spec 2265 51 2266
mp 2263 2267 2099
mp 381 2262 2268
spec 2261 1 2269
subst 2234 193 5 2237 2270
mp 2195 2099 2271
intro 2272
gen 2273
mp 196 2178 2274
intro 2275
dne 2276
mp 2046 2099 2277
intro 2278
spec 2044 0 2099
imp 389 1839
imp 528 448
all 2282
all 2283
imp 2284 1110
imp 2285 89
imp 2286 89
imp 407 2287
imp 2288 89
imp 2289 89
all 2290
imp 2291 89
imp 2292 89
all 2293
imp 2294 89
imp 2295 1946
imp 2296 89
imp 2297 89
all 2298
imp 2299 89
imp 220 2300
imp 381 2301
imp 2302 89
imp 1841 2303
imp 2304 89
imp 2305 89
imp 2281 2306
imp 2307 89
refl 1
law 2309
subst 1726 1 0 2099 2310
spec 2039 5 2099
subst 2308 0 1 2311 2312
mp 1881 2280 2313
intro 2314
mp 2046 2099 2315
intro 2316
mp 192 2279 2317
intro 2318
dne 2319
mp 2046 2099 2320
intro 2321
imp 389 2308
spec 2042 5 2099
spec 2323 1 2324
mp 1838 2325 2099
mp 1881 2280 2326
intro 2327
mp 2046 2099 2328
intro 2329
mp 2176 2322 2330
intro 2331
dne 2332
gen 2333
gen 2334
mp 2048 2175 2335
intro 2336
refl 0
law 2338
intro 2339
mp 1840 2099 2340
mp 1841 2099 2340
spec 181 51 2099
imp 121 1968
imp 381 2344
imp 108 1968
imp 1845 2346
all 2347
spec 125 346 2099
spec 2348 5 2349
spec 2345 51 2350
mp 1845 2351 2099
mp 1838 2352 2099
mp 1631 2343 2353
intro 2354
dne 2355
intro 2356
intro 2357
mp 1875 2342 2358
intro 2359
mp 1878 2341 2360
intro 2361
intro 2362
gen 2363
gen 2364
mp 2043 2337 2365
intro 2366
mp 2012 2099 2340
mp 2013 2099 2340
spec 181 0 2099
= 2 0
imp 2371 89
all 2372
imp 2373 89
imp 97 220
imp 2017 2375
imp 108 220
imp 385 2377
all 2378
spec 125 51 2099
spec 2379 0 2380
spec 2376 0 2381
mp 2017 2382 2099
spec 92 0 2099
mp 2374 2383 2384
mp 2017 2370 2385
intro 2386
dne 2387
intro 2388
intro 2389
mp 2033 2369 2390
intro 2391
mp 2036 2368 2392
intro 2393
gen 2394
mp 2040 2367 2395
intro 2396
s 6
= 2398 0
imp 2399 191
= 216 432
imp 2401 89
all 2402
imp 2403 89
= 8 1979
imp 2405 89
all 2406
imp 2407 89
s 1979
+ 2409 1
= 2410 482
imp 2411 89
all 2412
imp 2413 89
imp 2414 89
imp 2408 2415
imp 2416 89
imp 2417 89
imp 477 2418
imp 2419 89
imp 2420 89
all 2421
imp 2422 89
imp 2404 2423
imp 381 2424
imp 2425 89
imp 2400 2426
imp 2427 89
imp 2428 89
imp 390 2429
imp 2430 89
imp 2431 89
all 2432
imp 2433 89
imp 2004 2434
all 2435
imp 1838 191
= 51 0
imp 2438 191
= 216 51
imp 2440 89
all 2441
imp 2442 89
= 377 1860
imp 2444 89
all 2445
imp 2446 89
imp 2447 89
imp 2011 2448
imp 2449 89
imp 2450 89
imp 1030 2451
imp 2452 89
imp 2453 89
all 2454
imp 2455 89
imp 2443 2456
imp 1845 2457
imp 2458 89
imp 2439 2459
imp 2460 89
imp 2461 89
imp 2437 2462
imp 2463 89
imp 2464 89
all 2465
imp 2466 89
ind 2004
imp 2438 1839
= 377 2018
imp 2470 89
all 2471
imp 2472 89
imp 2473 89
imp 2011 2474
imp 2475 89
imp 2476 89
imp 1121 2477
imp 2478 89
imp 2479 89
all 2480
imp 2481 89
imp 2443 2482
imp 1968 2483
imp 2484 89
imp 2469 2485
imp 2486 89
imp 2487 89
imp 2012 2488
imp 2489 89
spec 2465 0 2099
spec 1883 1 2099
spec 1882 51 2492
mp 1968 2493 2099
mp 2490 2491 2494
intro 2495
mp 2467 2468 2496
= 432 0
imp 2498 191
= 216 1979
imp 2500 89
all 2501
imp 2502 89
= 8 1042
imp 2504 89
all 2505
imp 2506 89
s 1042
+ 2508 1
= 2509 529
imp 2510 89
all 2511
imp 2512 89
imp 2513 89
imp 2507 2514
imp 2515 89
imp 2516 89
imp 1254 2517
imp 2518 89
imp 2519 89
all 2520
imp 2521 89
imp 2503 2522
imp 1888 2523
imp 2524 89
imp 2499 2525
imp 2526 89
imp 2527 89
imp 2179 2528
imp 2529 89
imp 2530 89
all 2531
imp 2532 89
= 216 253
imp 2534 89
all 2535
imp 2536 89
= 168 0
imp 2538 191
= 8 230
imp 2540 89
all 2541
imp 2542 89
+ 1042 1
= 2544 529
imp 2545 89
all 2546
imp 2547 89
imp 2548 89
imp 2543 2549
imp 2550 89
imp 2551 89
imp 1254 2552
imp 2553 89
imp 2554 89
all 2555
imp 2556 89
imp 2537 2557
imp 1888 2558
imp 2559 89
imp 2539 2560
imp 2561 89
imp 2562 89
imp 2179 2563
imp 2564 89
imp 2565 2557
imp 2537 2566
imp 1888 2567
imp 2231 2223
imp 385 2569
imp 1379 2570
all 2571
spec 508 17 2099
spec 2572 6 2573
spec 2568 1 2574
mp 381 2575 2099
spec 564 5 2099
mp 1974 2576 2577
mp 2001 2578 2099
= 1979 0
imp 2580 191
= 216 1042
imp 2582 89
all 2583
imp 2584 89
s 233
= 8 2586
imp 2587 89
all 2588
imp 2589 89
s 2586
+ 2591 1
= 2592 1079
imp 2593 89
all 2594
imp 2595 89
imp 2596 89
imp 2590 2597
imp 2598 89
imp 2599 89
imp 2210 2600
imp 2601 89
imp 2602 89
all 2603
imp 2604 89
imp 2585 2605
imp 1379 2606
imp 2607 89
imp 2581 2608
imp 2609 89
imp 2610 89
imp 2196 2611
imp 2612 89
imp 2613 89
all 2614
imp 2615 89
imp 1892 1969
imp 2498 1969
s 811
= 169 2619
imp 2620 89
all 2621
imp 2622 89
imp 2623 1240
all 2624
all 2625
* 2586 5
s 2627
= 254 2628
imp 2629 89
all 2630
imp 2631 89
* 1 2628
+ 2633 112
= 17 2634
imp 2635 89
all 2636
imp 2637 89
imp 2638 89
imp 2632 2639
imp 2640 89
imp 2641 89
imp 2626 2642
imp 2643 89
imp 2644 89
imp 407 2645
imp 2646 89
imp 2647 89
all 2648
imp 2649 89
imp 2650 89
all 2651
imp 2652 89
imp 2653 2517
imp 2654 89
imp 2655 89
all 2656
imp 2657 89
imp 2503 2658
imp 1888 2659
imp 2660 89
imp 2618 2661
imp 2662 89
imp 2663 89
imp 2617 2664
imp 2665 89
spec 2614 6 2099
imp 1384 2538
imp 191 2538
s 428
= 169 2670
imp 2671 89
all 2672
imp 2673 89
imp 2674 1404
all 2675
all 2676
s 1031
* 2678 5
s 2679
= 254 2680
imp 2681 89
all 2682
imp 2683 89
* 1 2680
+ 2685 112
= 17 2686
imp 2687 89
all 2688
imp 2689 89
imp 2690 89
imp 2684 2691
imp 2692 89
imp 2693 89
imp 2677 2694
imp 2695 89
imp 2696 89
imp 407 2697
imp 2698 89
imp 2699 89
all 2700
imp 2701 89
imp 2702 89
all 2703
imp 2704 89
= 169 1079
imp 2706 89
all 2707
imp 2708 89
imp 2709 89
imp 204 2710
imp 2711 89
imp 2712 89
imp 2705 2713
imp 2714 89
imp 2715 89
all 2716
imp 2717 89
imp 220 2718
imp 1379 2719
imp 2720 89
imp 2669 2721
imp 2722 89
imp 2723 89
imp 2668 2724
imp 2725 89
+ 482 1
= 2727 1979
imp 2728 89
all 2729
imp 2730 89
* 17 232
+ 2732 1
= 2733 5
imp 2734 89
all 2735
imp 2736 89
= 8 2732
imp 2738 89
all 2739
imp 2740 89
= 482 1
imp 2741 2742
imp 2737 2743
spec 214 1183 2099
spec 2744 432 2745
= 2509 5
imp 2747 89
all 2748
imp 2749 89
imp 2750 89
imp 2751 2507
spec 375 432 2099
spec 2752 1183 2753
mp 2415 2754 2099
mp 2731 2746 2755
mp 1984 2756 2099
imp 1035 448
all 2758
all 2759
* 112 408
s 2761
+ 2762 1
= 2763 1044
imp 2764 89
all 2765
imp 2766 89
+ 1049 2761
= 17 2768
imp 2769 89
all 2770
imp 2771 89
imp 2772 89
imp 2767 2773
imp 2774 89
imp 2775 89
imp 2760 2776
imp 2777 89
imp 2778 89
imp 407 2779
imp 2780 89
imp 2781 89
all 2782
imp 2783 89
imp 2784 89
all 2785
imp 2786 89
imp 2653 2726
imp 1379 2788
= 377 408
imp 2790 89
all 2791
imp 2792 89
+ 408 1
= 2794 51
imp 2795 89
all 2796
imp 2797 89
imp 2798 391
v n11
* 5 2800
s 2801
+ 2802 1
= 2803 434
imp 2804 89
all 2805
imp 2806 89
+ 439 2801
= 127 2808
imp 2809 89
all 2810
imp 2811 89
imp 2812 89
imp 2807 2813
imp 2814 89
imp 427 2815
imp 1152 2816
all 2817
all 2818
imp 2819 1171
imp 2820 89
imp 2821 89
imp 407 2822
imp 2823 89
imp 2824 89
all 2825
imp 2826 89
imp 2827 89
all 2828
imp 2829 89
= 169 1001
imp 2831 89
all 2832
imp 2833 89
imp 2834 89
imp 204 2835
imp 2836 89
imp 2837 89
imp 2830 2838
imp 2839 89
imp 2840 89
all 2841
imp 2842 89
imp 220 2843
imp 2793 2844
imp 2845 89
imp 1938 2846
imp 2847 89
imp 2848 89
imp 2799 2849
imp 2850 89
imp 2210 2851
imp 2793 2852
all 2853
spec 1963 112 2099
spec 2854 6 2855
spec 2789 1183 2856
mp 1888 2857 2099
* 112 811
s 2859
+ 2860 1
= 2861 2628
imp 2862 89
all 2863
imp 2864 89
+ 2633 2859
= 17 2866
imp 2867 89
all 2868
imp 2869 89
imp 2870 89
imp 2865 2871
imp 2872 89
imp 2873 89
imp 2626 2874
imp 2875 89
imp 2876 89
imp 407 2877
imp 2878 89
imp 2879 89
all 2880
imp 2881 89
imp 2882 89
all 2883
imp 2884 89
imp 1349 2885
imp 1035 1404
all 2887
all 2888
* 112 428
s 2890
+ 2891 1
= 2892 1044
imp 2893 89
all 2894
imp 2895 89
+ 1049 2890
= 17 2897
imp 2898 89
all 2899
imp 2900 89
imp 2901 89
imp 2896 2902
imp 2903 89
imp 2904 89
imp 2889 2905
imp 2906 89
imp 2907 89
imp 407 2908
imp 2909 89
imp 2910 89
all 2911
imp 2912 89
imp 2913 89
all 2914
imp 2915 89
imp 2210 2916
all 2917
spec 1072 112 2099
spec 2918 5 2919
spec 2886 1 2920
mp 477 2921 2099
mp 2787 2858 2922
subst 2726 1183 432 2757 2923
mp 2666 2667 2924
intro 2925
mp 2616 2099 2926
intro 2927
imp 2498 391
imp 1349 2517
imp 2930 89
imp 2931 89
all 2932
imp 2933 89
imp 2503 2934
imp 1888 2935
imp 2936 89
imp 2929 2937
imp 2938 89
imp 2939 89
imp 1893 2940
imp 2941 89
spec 2614 5 2099
imp 2580 288
imp 1431 2600
imp 2945 89
imp 2946 89
all 2947
imp 2948 89
imp 2585 2949
imp 1379 2950
imp 2951 89
imp 2944 2952
imp 2953 89
imp 2954 89
imp 1385 2955
imp 2956 89
imp 2513 2957
imp 2507 2958
imp 1349 2959
imp 2585 2960
imp 1379 2961
= 216 2586
imp 2963 89
all 2964
imp 2965 89
= 1042 0
imp 2967 391
= 8 2678
imp 2969 89
all 2970
imp 2971 89
s 2678
+ 2973 1
= 2974 1001
imp 2975 89
all 2976
imp 2977 89
imp 2978 89
imp 2972 2979
imp 2980 89
imp 2981 89
imp 2830 2982
imp 2983 89
imp 2984 89
all 2985
imp 2986 89
imp 2966 2987
imp 2793 2988
imp 2989 89
imp 2968 2990
imp 2991 89
imp 2992 89
imp 2799 2993
imp 2994 89
imp 2596 2995
imp 2590 2996
imp 2210 2997
imp 2966 2998
imp 2793 2999
all 3000
= 377 811
imp 3002 89
all 3003
imp 3004 89
imp 412 2816
all 3006
all 3007
imp 3008 466
imp 3009 89
imp 3010 89
imp 407 3011
imp 3012 89
imp 3013 89
all 3014
imp 3015 89
imp 3016 89
all 3017
imp 3018 89
= 254 1001
imp 3020 89
all 3021
imp 3022 89
+ 811 1
= 3024 51
imp 3025 89
all 3026
imp 3027 89
imp 3028 391
v n12
* 5 3030
s 3031
+ 3032 1
= 3033 434
imp 3034 89
all 3035
imp 3036 89
+ 439 3031
= 127 3038
imp 3039 89
all 3040
imp 3041 89
imp 3042 89
imp 3037 3043
imp 3044 89
imp 427 3045
imp 1152 3046
all 3047
all 3048
imp 3049 1171
imp 3050 89
imp 3051 89
imp 407 3052
imp 3053 89
imp 3054 89
all 3055
imp 3056 89
imp 3057 89
all 3058
imp 3059 89
= 231 429
imp 3061 89
all 3062
imp 3063 89
imp 3064 89
imp 669 3065
imp 3066 89
imp 3067 89
imp 3060 3068
imp 3069 89
imp 3070 89
all 3071
imp 3072 89
imp 294 3073
imp 3005 3074
imp 3075 89
imp 1519 3076
imp 3077 89
imp 3078 89
imp 3029 3079
imp 3080 89
imp 3023 3081
imp 481 3082
imp 3019 3083
imp 294 3084
imp 3005 3085
all 3086
all 3087
spec 1922 112 2099
spec 3088 432 3089
spec 3001 5 3090
spec 2962 1 3091
mp 1888 3092 2099
spec 564 168 2099
mp 2503 3093 3094
mp 477 3095 2099
= 254 1979
imp 3097 89
all 3098
imp 3099 89
= 25 230
imp 3101 89
all 3102
imp 3103 89
imp 1465 108
imp 3104 3105
spec 125 1 2099
spec 124 168 3107
spec 3106 432 3108
mp 1978 3109 2099
spec 102 168 2099
mp 3100 3110 3111
mp 2408 3096 3112
mp 2414 3113 2099
mp 2942 2943 3114
intro 3115
mp 2616 2099 3116
intro 3117
mp 2415 2928 3118
intro 3119
dne 3120
intro 3121
mp 1984 2099 2099
intro 3123
intro 3124
mp 1986 2099 3125
intro 3126
dne 3127
mp 1984 3122 3128
intro 3129
mp 1978 2099 2099
intro 3131
intro 3132
mp 1986 2099 3133
intro 3134
dne 3135
mp 1978 3130 3136
intro 3137
mp 1987 2099 2099
intro 3139
intro 3140
mp 1989 2099 3141
intro 3142
dne 3143
mp 1987 3138 3144
intro 3145
mp 477 2099 2099
intro 3147
intro 3148
mp 1989 2099 3149
intro 3150
dne 3151
mp 477 3146 3152
intro 3153
mp 1990 3154 2099
mp 2616 2099 3155
intro 3156
gen 3157
mp 1992 2579 3158
intro 3159
dne 3160
mp 2533 2099 3161
intro 3162
gen 3163
mp 2003 2099 3164
intro 3165
dne 3166
intro 3167
gen 3168
mp 2436 2497 3169
intro 3170
gen 3171
mp 2007 2397 3172
intro 3173
= 7 1860
imp 3175 89
all 3176
imp 3177 89
imp 1892 288
imp 391 288
imp 1308 1420
imp 3181 89
imp 3182 89
imp 407 3183
imp 3184 89
imp 3185 89
all 3186
imp 3187 89
imp 3188 89
all 3189
imp 3190 89
= 254 529
imp 3192 89
all 3193
imp 3194 89
imp 3195 89
imp 481 3196
imp 3197 89
imp 3198 89
imp 3191 3199
imp 3200 89
imp 3201 89
all 3202
imp 3203 89
imp 385 3204
imp 1888 3205
imp 3206 89
imp 3180 3207
imp 3208 89
imp 3209 89
imp 3179 3210
imp 3211 89
imp 1942 3212
imp 204 3213
imp 1182 3214
imp 385 3215
imp 1888 3216
imp 1384 391
imp 1152 1404
all 3219
all 3220
imp 3221 1171
imp 3222 89
imp 3223 89
imp 407 3224
imp 3225 89
imp 3226 89
all 3227
imp 3228 89
imp 3229 89
all 3230
imp 3231 89
= 231 1079
imp 3233 89
all 3234
imp 3235 89
imp 3236 89
imp 669 3237
imp 3238 89
imp 3239 89
imp 3232 3240
imp 3241 89
imp 3242 89
all 3243
imp 3244 89
imp 294 3245
imp 1379 3246
imp 3247 89
imp 1519 3248
imp 3249 89
imp 3250 89
imp 3218 3251
imp 3252 89
imp 3195 3253
imp 481 3254
imp 1254 3255
imp 294 3256
imp 1379 3257
all 3258
= 231 1001
imp 3260 89
all 3261
imp 3262 89
imp 3263 89
imp 669 3264
imp 3265 89
imp 3266 89
imp 2830 3267
imp 3268 89
imp 3269 89
all 3270
imp 3271 89
imp 294 3272
imp 2793 3273
imp 3274 89
imp 1519 3275
imp 3276 89
imp 3277 89
imp 2799 3278
imp 3279 89
imp 2214 3280
imp 481 3281
imp 2210 3282
imp 294 3283
imp 2793 3284
all 3285
all 3286
spec 1922 17 2099
spec 3287 1 3288
spec 3259 5 3289
spec 3217 1 3290
mp 381 3291 2099
imp 1182 220
imp 1254 220
all 3294
spec 1361 17 2099
imp 1968 220
imp 353 3297
spec 2379 346 2380
spec 3298 17 3299
spec 102 51 2099
mp 353 3300 3301
mp 381 3302 2099
mp 294 3296 3303
spec 3295 5 3304
spec 3293 1 3305
mp 1030 3306 2099
mp 220 3292 3307
mp 1030 3308 2099
spec 92 1 2099
mp 92 3309 3310
+ 394 1
= 3312 1860
imp 3313 89
all 3314
imp 3315 89
= 7 394
imp 3317 89
all 3318
imp 3319 89
* 51 17
s 3321
= 169 3322
imp 3323 89
all 3324
imp 3325 89
+ 3322 1
= 3327 5
imp 3328 89
all 3329
imp 3330 89
imp 3331 186
imp 3326 3332
* 1 17
imp 108 1800
imp 1461 3335
all 3336
s 55
spec 125 193 2099
spec 3337 3338 3339
spec 3333 3334 3340
= 193 3338
= 6 1
imp 3343 186
spec 110 193 2099
spec 3344 3338 3345
= 1 394
= 394 1
+ 1 51
spec 15 1 2099
spec 14 51 3350
+ 5 51
= 1 3352
= 3352 1
+ 1 0
s 3355
+ 5 0
s 3357
= 3358 193
add0 1
law 3360
refl 3356
law 3362
subst 3359 3355 1 3361 3363
addS 1 0
law 3365
subst 3354 3356 193 3364 3366
refl 3349
law 3368
subst 3353 3349 193 3367 3369
= 394 193
spec 56 1 2099
refl 3338
law 3373
subst 3371 55 1 3372 3374
subst 3348 193 3349 3370 3375
subst 3348 3349 216 3351 3376
subst 3347 3338 216 3377 3374
subst 3343 3349 216 3351 3370
subst 3343 216 3338 3378 3379
mp 3342 3346 3380
mp 3320 3341 3381
= 1585 1860
imp 3383 89
all 3384
imp 3385 89
= 3312 148
imp 3387 89
all 3388
imp 3389 89
= 3327 146
imp 3391 89
all 3392
imp 3393 89
= 147 5
imp 3395 89
all 3396
imp 3397 89
imp 3398 3331
imp 3394 3399
* 51 112
s 3401
+ 3402 1
= 3403 17
imp 3404 89
all 3405
imp 3406 89
= 3403 5
imp 3408 89
all 3409
imp 3410 89
imp 108 3411
imp 3407 3412
all 3413
spec 125 3338 2099
spec 3414 70 3415
spec 3400 3334 3416
= 3327 269
imp 3418 89
all 3419
imp 3420 89
imp 108 3421
imp 385 3422
imp 1888 3423
* 232 5
= 3327 3425
imp 3426 89
all 3427
imp 3428 89
imp 108 3429
imp 385 3430
imp 1379 3431
all 3432
= 3327 148
imp 3434 89
all 3435
imp 3436 89
imp 108 3437
imp 385 3438
imp 381 3439
all 3440
all 3441
spec 1935 51 2099
spec 3442 17 3443
spec 3433 1 3444
spec 3424 1 3445
mp 381 3446 2099
mp 220 3447 3307
mp 92 3448 3310
mp 3390 3417 3449
= 70 3334
= 148 1
imp 3452 3398
spec 110 70 2099
spec 3453 3334 3454
= 299 1183
spec 66 17 2099
spec 3456 1 3457
mp 3451 3455 3458
mp 3386 3450 3459
mp 3316 3382 3460
mp 3178 3311 3461
intro 3462
intro 3463
gen 3464
gen 3465
gen 3466
mp 1964 3174 3467
intro 3468
* 230 17
+ 3470 1
= 3471 148
imp 3472 89
all 3473
imp 3474 89
= 1925 3470
imp 3476 89
all 3477
imp 3478 89
* 233 112
= 1265 3480
imp 3481 89
all 3482
imp 3483 89
+ 3480 1
= 3485 5
imp 3486 89
all 3487
imp 3488 89
= 1265 5
imp 3490 89
all 3491
imp 3492 89
imp 3489 3493
imp 3484 3494
* 408 127
s 3496
+ 3497 1
= 3498 17
imp 3499 89
all 3500
imp 3501 89
= 3498 5
imp 3503 89
all 3504
imp 3505 89
imp 108 3506
imp 3502 3507
all 3508
* 253 5
s 148
spec 125 3511 2099
spec 3509 3510 3512
spec 3495 70 3513
+ 146 51
+ 3515 1
= 3516 3470
imp 3517 89
all 3518
imp 3519 89
= 1925 3515
imp 3521 89
all 3522
imp 3523 89
+ 1263 51
= 1265 3525
imp 3526 89
all 3527
imp 3528 89
+ 3525 1
= 3530 5
imp 3531 89
all 3532
imp 3533 89
imp 3534 3493
imp 3529 3535
+ 148 51
spec 3509 3537 3512
spec 3536 3510 3538
= 3511 3537
= 1924 1
imp 3541 3493
spec 110 3511 2099
spec 3542 3537 3543
+ 51 1860
= 1 3515
= 3515 1
+ 1860 51
* 17 127
+ 3549 1
+ 1 3549
= 3550 3551
spec 15 1860 2099
spec 3552 51 3553
= 3515 3349
* 127 1
* 1 127
= 3556 3557
spec 66 112 2099
spec 3558 5 3559
refl 3537
law 3561
subst 3555 148 1860 3560 3562
subst 3547 3548 3545 3554 3563
subst 3546 3537 3545 3564 3562
s 1860
+ 3549 51
= 1 3567
= 3567 1
+ 1860 0
s 3570
+ 3549 0
s 3572
= 3573 193
add0 1860
law 3575
refl 3571
law 3577
subst 3574 3570 1860 3576 3578
addS 1860 0
law 3580
subst 3569 3571 3566 3579 3581
refl 3548
law 3583
subst 3568 3548 3566 3582 3584
= 1924 193
refl 3511
law 3587
subst 3586 148 1860 3560 3588
subst 3541 3566 3548 3585 3589
subst 3541 3548 3545 3554 3590
subst 3541 3545 3537 3565 3591
mp 3540 3544 3592
mp 3524 3539 3593
+ 146 17
+ 3595 1
= 3596 3470
imp 3597 89
all 3598
imp 3599 89
= 3516 3595
imp 3601 89
all 3602
imp 3603 89
+ 1263 112
= 3530 3605
imp 3606 89
all 3607
imp 3608 89
+ 3605 1
= 3610 5
imp 3611 89
all 3612
imp 3613 89
imp 3614 3534
imp 3609 3615
+ 3496 51
+ 3617 1
= 3618 17
imp 3619 89
all 3620
imp 3621 89
= 3618 5
imp 3623 89
all 3624
imp 3625 89
imp 108 3626
imp 3622 3627
all 3628
+ 148 5
spec 125 3537 2099
spec 3629 3630 3631
spec 3616 3510 3632
= 147 146
imp 3634 89
all 3635
imp 3636 89
+ 1263 1
= 3638 1263
imp 3639 89
all 3640
imp 3641 89
+ 1263 5
= 3530 3643
imp 3644 89
all 3645
imp 3646 89
imp 220 3647
imp 3642 3648
+ 3496 1
= 3650 3496
imp 3651 89
all 3652
imp 3653 89
+ 3496 17
+ 3655 1
+ 3496 5
= 3656 3657
imp 3658 89
all 3659
imp 3660 89
imp 108 3661
imp 3654 3662
all 3663
* 811 232
+ 3665 1
= 3666 112
imp 3667 89
all 3668
imp 3669 89
+ 3665 17
+ 3671 1
= 3672 135
imp 3673 89
all 3674
imp 3675 89
imp 108 3676
imp 3670 3677
all 3678
all 3679
spec 144 148 2099
spec 3680 148 3681
spec 3664 51 3682
spec 3649 5 3683
spec 92 148 2099
mp 3637 3684 3685
mp 385 3686 2099
mp 3604 3633 3687
= 3630 3510
= 3595 1
imp 3690 3614
spec 110 3630 2099
spec 3691 3510 3692
+ 5 1860
= 1 3470
= 3470 1
+ 51 112
* 3697 5
+ 51 127
* 3699 17
= 3700 1
+ 393 148
+ 3321 146
= 3703 1
+ 5 148
+ 17 146
= 3706 25
refl 3705
law 3708
subst 3707 148 1860 3560 3709
+ 1 146
= 3703 3711
spec 56 5 2099
refl 3702
law 3714
subst 3712 393 5 3713 3715
subst 3704 3705 3694 3710 3716
* 3699 1
+ 55 3556
= 3718 3719
+ 51 5
* 3721 1
+ 55 59
= 3722 3723
all 3724
spec 80 51 2099
spec 3725 112 3726
spec 3720 5 3727
subst 3701 3702 3694 3717 3728
= 3470 3334
= 230 1
+ 112 51
+ 1 127
= 128 3733
spec 15 112 2099
spec 3734 51 3735
+ 127 51
= 1 3737
= 3737 1
+ 112 0
s 3740
+ 127 0
s 3742
= 3743 193
add0 112
law 3745
refl 3741
law 3747
subst 3744 3740 112 3746 3748
addS 112 0
law 3750
subst 3739 3741 253 3749 3751
refl 3732
law 3753
subst 3738 3732 253 3752 3754
subst 3731 3732 3697 3736 3755
refl 3510
law 3757
subst 3730 253 3697 3756 3758
subst 3696 3698 3694 3729 3759
subst 3695 3510 3694 3760 3758
+ 1860 5
spec 3552 5 3553
= 3595 42
refl 3630
law 3765
subst 3764 148 1860 3560 3766
subst 3690 3762 3694 3763 3767
subst 3690 3694 3510 3761 3768
mp 3689 3693 3769
mp 3600 3688 3770
mp 3520 3594 3771
mp 3479 3514 3772
= 1436 127
imp 3774 89
all 3775
imp 3776 89
= 3485 269
imp 3778 89
all 3779
imp 3780 89
imp 121 3781
imp 3777 3782
+ 1031 1
= 3784 232
imp 3785 89
all 3786
imp 3787 89
* 1031 17
+ 3789 1
= 3790 3425
imp 3791 89
all 3792
imp 3793 89
imp 108 3794
imp 3788 3795
all 3796
+ 2619 1
= 3798 112
imp 3799 89
all 3800
imp 3801 89
* 2619 17
+ 3803 1
= 3804 148
imp 3805 89
all 3806
imp 3807 89
imp 108 3808
imp 3802 3809
all 3810
all 3811
spec 157 253 2099
spec 3812 17 3813
spec 3797 5 3814
spec 3783 1 3815
mp 1562 3816 2099
mp 108 3817 2099
mp 3475 3773 3818
intro 3819
intro 3820
intro 3821
gen 3822
gen 3823
gen 3824
gen 3825
mp 1936 3469 3826
intro 3827
= 1380 5
imp 3829 89
all 3830
imp 3831 89
imp 3832 1968
imp 1379 3833
spec 2348 112 2349
spec 3834 51 3835
mp 1888 3836 2099
mp 1892 3837 2099
mp 1631 2343 3838
intro 3839
dne 3840
intro 3841
mp 1893 2099 3842
= 113 0
imp 3844 89
all 3845
imp 3846 89
imp 902 220
imp 665 3848
spec 2379 17 2380
spec 3849 0 3850
mp 294 3851 2099
= 112 1
imp 3853 902
spec 110 17 2099
spec 3854 0 3855
mp 288 3856 2099
mp 3847 3852 3857
mp 2017 2370 3858
intro 3859
dne 3860
intro 3861
mp 1519 2099 3862
spec 1904 1 2099
mp 481 2099 2099
mp 486 3865 2099
intro 3866
mp 489 3147 3867
intro 3868
mp 492 3864 3869
intro 3870
intro 3871
intro 3872
mp 1908 3863 3873
intro 3874
mp 1911 3843 3875
intro 3876
intro 3877
intro 3878
intro 3879
intro 3880
intro 3881
gen 3882
gen 3883
gen 3884
gen 3885
mp 1923 3828 3886
intro 3887
imp 1097 548
imp 3889 89
imp 3890 89
imp 407 3891
imp 3892 89
imp 3893 89
all 3894
imp 3895 89
imp 3896 89
all 3897
imp 3898 89
= 7 3321
imp 3900 89
all 3901
imp 3902 89
imp 3903 89
imp 220 3904
imp 3905 89
imp 3906 89
imp 3899 3907
imp 3908 89
spec 1871 51 2099
spec 559 5 2099
mp 3899 2099 3911
mp 220 2099 2099
= 1 3321
refl 393
law 3915
subst 3914 393 5 3713 3916
subst 186 5 393 3917 2099
mp 3903 3913 3918
intro 3919
mp 3906 3912 3920
intro 3921
mp 3909 3910 3922
intro 3923
intro 3924
intro 3925
mp 1875 2342 3926
intro 3927
mp 1878 2341 3928
intro 3929
intro 3930
gen 3931
gen 3932
mp 1884 3888 3933
intro 3934
imp 2070 2075
imp 2049 3936
spec 1747 5 2099
spec 3937 1 3938
mp 1627 3939 2099
mp 1687 3940 2099
mp 1744 2099 3941
imp 1666 1465
all 3943
= 1436 5
imp 3945 89
all 3946
imp 3947 89
imp 1666 3948
all 3949
imp 3950 2091
spec 1808 17 2099
spec 3951 1 3952
imp 1631 288
imp 1690 1420
imp 3955 89
imp 3956 89
imp 407 3957
imp 3958 89
imp 3959 89
all 3960
imp 3961 89
imp 3962 89
all 3963
imp 3964 89
imp 3965 2146
imp 3966 89
imp 3967 89
all 3968
imp 3969 89
imp 665 3970
imp 1636 3971
imp 3972 89
imp 1387 3973
imp 3974 89
imp 3975 89
imp 3954 3976
imp 3977 89
imp 1631 1386
= 127 0
imp 3980 1386
= 169 970
imp 3982 89
all 3983
imp 3984 89
imp 3985 1652
all 3986
all 3987
* 2619 5
s 3989
= 254 3990
imp 3991 89
all 3992
imp 3993 89
* 1 3990
+ 3995 112
= 17 3996
imp 3997 89
all 3998
imp 3999 89
imp 4000 89
imp 3994 4001
imp 4002 89
imp 4003 89
imp 3988 4004
imp 4005 89
imp 4006 89
imp 407 4007
imp 4008 89
imp 4009 89
all 4010
imp 4011 89
imp 4012 89
all 4013
imp 4014 89
= 8 408
imp 4016 89
all 4017
imp 4018 89
= 3784 1637
imp 4020 89
all 4021
imp 4022 89
imp 4023 89
imp 4019 4024
imp 4025 89
imp 4026 89
imp 4015 4027
imp 4028 89
imp 4029 89
all 4030
imp 4031 89
imp 1366 4032
imp 1636 4033
imp 4034 89
imp 3981 4035
imp 4036 89
imp 4037 89
imp 3979 4038
imp 4039 89
imp 2124 3948
imp 1562 4041
imp 4040 4042
imp 1636 4043
imp 1631 3980
= 232 0
imp 4046 3980
= 216 408
imp 4048 89
all 4049
imp 4050 89
= 169 1388
imp 4052 89
all 4053
imp 4054 89
imp 4055 1652
all 4056
all 4057
* 2670 5
s 4059
= 254 4060
imp 4061 89
all 4062
imp 4063 89
* 1 4060
+ 4065 112
= 17 4066
imp 4067 89
all 4068
imp 4069 89
imp 4070 89
imp 4064 4071
imp 4072 89
imp 4073 89
imp 4058 4074
imp 4075 89
imp 4076 89
imp 407 4077
imp 4078 89
imp 4079 89
all 4080
imp 4081 89
imp 4082 89
all 4083
imp 4084 89
= 8 811
imp 4086 89
all 4087
imp 4088 89
= 3798 1637
imp 4090 89
all 4091
imp 4092 89
imp 4093 89
imp 4089 4094
imp 4095 89
imp 4096 89
imp 4085 4097
imp 4098 89
imp 4099 89
all 4100
imp 4101 89
imp 4051 4102
imp 1636 4103
imp 4104 89
imp 4047 4105
imp 4106 89
imp 4107 89
imp 4045 4108
imp 4109 89
= 1436 17
imp 4111 89
all 4112
imp 4113 89
= 3784 5
imp 4115 89
all 4116
imp 4117 89
imp 1666 4118
imp 4114 4119
imp 4110 4120
imp 1636 4121
all 4122
= 408 0
imp 4124 288
= 216 811
imp 4126 89
all 4127
imp 4128 89
= 8 428
imp 4130 89
all 4131
imp 4132 89
+ 2670 1
= 4134 1637
imp 4135 89
all 4136
imp 4137 89
imp 4138 89
imp 4133 4139
imp 4140 89
imp 4141 89
imp 3965 4142
imp 4143 89
imp 4144 89
all 4145
imp 4146 89
imp 4129 4147
imp 1636 4148
imp 4149 89
imp 4125 4150
imp 4151 89
imp 4152 89
imp 3954 4153
imp 4154 89
= 3798 5
imp 4156 89
all 4157
imp 4158 89
imp 1666 4159
imp 1461 4160
imp 4155 4161
imp 1636 4162
all 4163
all 4164
imp 1461 3943
imp 3978 4166
imp 1636 4167
all 4168
all 4169
all 4170
spec 1489 346 2099
spec 4171 112 4172
spec 4165 17 4173
spec 4123 5 4174
spec 4044 1 4175
spec 92 346 2099
mp 1636 4176 4177
mp 3978 4178 2099
mp 1461 4179 2099
mp 1666 4180 2099
intro 4181
gen 4182
mp 3944 3953 4183
intro 4184
gen 4185
mp 1827 3942 4186
intro 4187
intro 4188
intro 4189
gen 4190
gen 4191
mp 1834 3935 4192
intro 4193
= 3784 3990
imp 4195 89
all 4196
imp 4197 89
+ 3995 408
= 17 4199
imp 4200 89
all 4201
imp 4202 89
imp 4203 89
imp 4198 4204
imp 4205 89
imp 4206 89
imp 3988 4207
imp 4208 89
imp 4209 89
imp 407 4210
imp 4211 89
imp 4212 89
all 4213
imp 4214 89
imp 4215 89
all 4216
imp 4217 89
= 3784 127
imp 4219 89
all 4220
imp 4221 89
+ 259 1
= 4223 408
imp 4224 89
imp 268 4225
imp 4226 89
imp 4227 89
all 4228
imp 4229 89
imp 665 4230
imp 4231 89
imp 1387 4232
imp 4233 89
imp 347 1500
= 359 112
imp 4236 89
all 4237
imp 4238 89
imp 4239 89
imp 357 4240
imp 4241 89
imp 353 4242
imp 4243 89
imp 4235 4244
imp 4245 89
imp 4246 191
imp 4234 4247
imp 4222 4248
imp 4218 4249
= 3798 4060
imp 4251 89
all 4252
imp 4253 89
+ 4065 811
= 17 4255
imp 4256 89
all 4257
imp 4258 89
imp 4259 89
imp 4254 4260
imp 4261 89
imp 4262 89
imp 4058 4263
imp 4264 89
imp 4265 89
imp 407 4266
imp 4267 89
imp 4268 89
all 4269
imp 4270 89
imp 4271 89
all 4272
imp 4273 89
= 3798 232
imp 4275 89
all 4276
imp 4277 89
imp 3980 391
= 7 408
imp 4280 89
all 4281
imp 4282 89
* 232 17
+ 4284 1
= 4285 811
imp 4286 89
imp 4283 4287
imp 4288 89
imp 4289 89
all 4290
imp 4291 89
imp 1366 4292
imp 4293 89
imp 4279 4294
imp 4295 89
imp 4296 1788
imp 4278 4297
imp 4274 4298
all 4299
= 169 2800
imp 4301 89
all 4302
imp 4303 89
imp 4304 1652
all 4305
all 4306
s 970
* 4308 5
s 4309
= 1436 4310
imp 4311 89
all 4312
imp 4313 89
* 1 4310
+ 4315 232
= 17 4316
imp 4317 89
all 4318
imp 4319 89
imp 4320 89
imp 4314 4321
imp 4322 89
imp 4323 89
imp 4307 4324
imp 4325 89
imp 4326 89
imp 407 4327
imp 4328 89
imp 4329 89
all 4330
imp 4331 89
imp 4332 89
all 4333
imp 4334 89
= 4134 112
imp 4336 89
all 4337
imp 4338 89
= 1524 428
imp 4340 89
imp 1523 4341
imp 4342 89
imp 4343 89
all 4344
imp 4345 89
imp 294 4346
imp 4347 89
imp 1519 4348
imp 4349 89
imp 4350 1788
imp 4339 4351
imp 4335 4352
all 4353
all 4354
+ 4308 1
= 4356 112
imp 4357 89
all 4358
imp 4359 89
= 1524 970
imp 4361 89
imp 1523 4362
imp 4363 89
imp 4364 89
all 4365
imp 4366 89
imp 294 4367
imp 4368 89
imp 1519 4369
imp 4370 89
imp 4371 1788
imp 4360 4372
imp 1714 4373
all 4374
all 4375
all 4376
spec 1795 127 2099
spec 4377 112 4378
spec 4355 17 4379
spec 4300 5 4380
spec 4250 1 4381
mp 1714 4382 2099
imp 4015 4118
spec 4384 17 2099
mp 1714 4385 2099
mp 1787 4383 4386
mp 1725 4387 2099
mp 1738 4388 2099
intro 4389
intro 4390
intro 4391
gen 4392
gen 4393
gen 4394
intro 4395
gen 4396
gen 4397
mp 1809 4194 4398
intro 4399
imp 347 191
= 359 0
imp 4402 89
all 4403
imp 4404 89
imp 4405 89
imp 357 4406
imp 4407 89
imp 353 4408
imp 4409 89
imp 4401 4410
imp 4411 89
imp 4412 191
spec 1761 346 2099
spec 4413 1 4414
imp 347 104
= 169 346
imp 4417 89
all 4418
imp 4419 89
+ 358 17
= 4421 5
imp 4422 89
all 4423
imp 4424 89
imp 4425 89
imp 4420 4426
imp 4427 89
imp 353 4428
imp 4429 89
imp 4416 4430
imp 4431 89
imp 288 1839
* 112 0
+ 4434 1
= 4435 232
imp 4436 89
imp 1523 4437
imp 4438 89
imp 4439 89
all 4440
imp 4441 89
imp 294 4442
imp 4443 89
imp 4433 4444
imp 4445 89
= 270 408
imp 4447 89
imp 268 4448
imp 4449 89
imp 4450 89
all 4451
imp 4452 89
imp 665 4453
imp 4454 89
imp 2138 4455
imp 4456 89
imp 4457 276
imp 4234 4458
imp 3980 191
+ 3425 1
= 4461 811
imp 4462 89
imp 4283 4463
imp 4464 89
imp 4465 89
all 4466
imp 4467 89
imp 1366 4468
imp 4469 89
imp 4460 4470
imp 4471 89
imp 4472 104
imp 4296 4473
all 4474
= 1585 428
imp 4476 89
imp 1523 4477
imp 4478 89
imp 4479 89
all 4480
imp 4481 89
imp 294 4482
imp 4483 89
imp 1763 4484
imp 4485 89
imp 4486 104
imp 4350 4487
all 4488
all 4489
spec 1777 127 2099
spec 4490 17 4491
spec 4475 5 4492
spec 4459 0 4493
mp 1725 4494 2099
* 17 0
+ 4496 127
= 4497 127
imp 4498 89
imp 1787 4499
imp 4500 89
imp 1386 1839
* 127 0
+ 4503 1
= 4504 408
imp 4505 89
imp 268 4506
imp 4507 89
imp 4508 89
all 4509
imp 4510 89
imp 665 4511
imp 4512 89
imp 4502 4513
imp 4514 89
imp 4439 4515
imp 4450 4296
all 4517
= 336 811
imp 4519 89
imp 317 4520
imp 4521 89
imp 4522 4350
all 4523
all 4524
spec 1782 127 2099
spec 4525 17 4526
spec 4518 0 4527
spec 4516 127 4528
mp 1787 2099 2099
+ 4434 232
= 4531 1
+ 0 127
spec 3 127 2099
+ 1 232
= 4531 4535
mul0 17
law 4537
refl 4497
law 4539
subst 4536 4496 0 4538 4540
subst 4532 4533 127 4534 4541
mp 4498 4530 4542
intro 4543
mp 4501 4529 4544
mp 4446 4495 4545
subst 4432 5 0 4546 2099
mp 4412 4415 4547
intro 4548
intro 4549
intro 4550
intro 4551
gen 4552
gen 4553
gen 4554
gen 4555
gen 4556
mp 1796 4400 4557
intro 4558
= 0 17
= 0 1
imp 4561 89
imp 220 4562
spec 189 0 2099
spec 4563 17 4564
imp 186 220
imp 1974 4566
spec 2379 193 2380
spec 4567 17 4568
imp 97 564
spec 175 0 2099
spec 4570 1 4571
spec 97 1 2099
mp 97 4572 4573
mp 564 4569 4574
mp 317 2099 2099
intro 4576
intro 4577
mp 339 2099 4578
intro 4579
dne 4580
mp 317 4575 4581
mp 294 4565 4582
refl 17
law 4584
subst 312 17 0 2099 4585
mp 4560 4583 4586
intro 4587
dne 4588
intro 4589
mp 1519 2099 4590
spec 1529 1 2099
mp 340 4592 2099
intro 4593
intro 4594
mp 1532 4591 4595
intro 4596
intro 4597
gen 4598
gen 4599
gen 4600
gen 4601
mp 1783 4559 4602
intro 4603
mp 1532 2099 2099
intro 4605
intro 4606
mp 1534 2099 4607
intro 4608
dne 4609
imp 4560 89
= 2 112
imp 4612 89
all 4613
imp 4614 89
imp 4562 220
imp 97 4616
spec 210 0 2099
spec 4617 17 4618
spec 97 17 2099
mp 4615 4619 4620
subst 191 0 17 2099 2339
mp 288 2099 4622
intro 4623
mp 4611 4621 4624
mp 294 4610 4625
= 147 232
imp 4627 89
imp 268 4628
imp 4629 89
imp 4630 89
all 4631
imp 1386 391
imp 4632 89
imp 665 4634
imp 4635 89
imp 4633 4636
mp 4635 2099 2099
intro 4638
intro 4639
mp 4637 2099 4640
intro 4641
dne 4642
= 0 112
imp 4644 89
= 2 127
imp 4646 89
all 4647
imp 4648 89
spec 4617 112 4618
spec 97 112 2099
mp 4649 4650 4651
subst 191 0 112 2099 2339
mp 1386 2099 4653
intro 4654
mp 4645 4652 4655
mp 665 4643 4656
= 112 17
imp 4658 187
+ 259 5
= 4660 232
imp 4661 89
imp 804 4662
imp 4663 89
= 254 408
imp 4665 89
all 4666
imp 4667 89
* 232 127
+ 4669 17
= 4670 408
imp 4671 89
imp 4668 4672
imp 4673 89
= 3638 408
imp 4675 89
imp 4283 4676
imp 4677 89
= 127 112
imp 4679 277
imp 4680 89
imp 4678 4681
imp 4674 4682
= 231 811
imp 4684 89
all 4685
imp 4686 89
* 408 232
+ 4688 112
= 4689 811
imp 4690 89
imp 4687 4691
imp 4692 89
= 7 811
imp 4694 89
all 4695
imp 4696 89
* 408 5
+ 4698 1
= 4699 811
imp 4700 89
imp 4697 4701
imp 4702 89
= 232 5
imp 3853 89
imp 4704 4705
imp 4706 89
imp 4703 4707
imp 4693 4708
all 4709
= 254 428
imp 4711 89
all 4712
imp 4713 89
* 811 408
+ 4715 17
= 4716 428
imp 4717 89
imp 4714 4718
imp 4719 89
= 7 428
imp 4721 89
all 4722
imp 4723 89
* 811 5
+ 4725 1
= 4726 428
imp 4727 89
imp 4724 4728
imp 4729 89
= 408 5
imp 4731 277
imp 4732 89
imp 4730 4733
imp 4720 4734
all 4735
all 4736
= 254 970
imp 4738 89
all 4739
imp 4740 89
* 428 112
+ 4742 17
= 4743 970
imp 4744 89
imp 4741 4745
imp 4746 89
= 7 970
imp 4748 89
all 4749
imp 4750 89
* 428 5
+ 4752 1
= 4753 970
imp 4754 89
imp 4751 4755
imp 4756 89
imp 4757 279
imp 4747 4758
all 4759
all 4760
all 4761
= 260 1388
imp 4763 89
imp 258 4764
imp 4765 89
= 270 1388
imp 4767 89
imp 268 4768
imp 4769 89
imp 4770 279
imp 4766 4771
all 4772
all 4773
all 4774
all 4775
spec 286 232 2099
spec 4776 127 4777
spec 4762 112 4778
spec 4737 5 4779
spec 4710 17 4780
spec 4683 1 4781
mp 4664 4782 2099
mp 4630 4783 2099
mp 4658 2099 2099
intro 4785
intro 4786
mp 4659 4784 4787
intro 4788
dne 4789
intro 4790
mp 4627 2099 2099
intro 4792
intro 4793
mp 4629 2099 4794
intro 4795
dne 4796
mp 4627 4791 4797
intro 4798
mp 268 2099 2099
intro 4800
intro 4801
mp 4629 2099 4802
intro 4803
dne 4804
mp 268 4799 4805
intro 4806
mp 4630 4807 2099
mp 4658 2099 4808
intro 4809
gen 4810
mp 4632 4657 4811
intro 4812
dne 4813
intro 4814
mp 1525 2099 2099
intro 4816
intro 4817
mp 1527 2099 4818
intro 4819
dne 4820
mp 1525 4815 4821
intro 4822
mp 1523 2099 2099
intro 4824
intro 4825
mp 1527 2099 4826
intro 4827
dne 4828
mp 1523 4823 4829
intro 4830
mp 1528 4831 2099
mp 37 2099 4832
intro 4833
gen 4834
mp 1530 4626 4835
intro 4836
dne 4837
mp 104 2099 4838
intro 4839
mp 1763 2099 2099
intro 4841
intro 4842
mp 1771 2099 4843
intro 4844
dne 4845
mp 288 4846 2099
subst 1726 1 0 4847 2310
mp 1519 2099 2099
intro 4849
intro 4850
mp 1534 2099 4851
intro 4852
dne 4853
mp 288 4854 2099
subst 276 0 1 4848 4855
mp 104 2099 4856
intro 4857
mp 2049 4840 4858
intro 4859
dne 4860
intro 4861
intro 4862
gen 4863
gen 4864
gen 4865
gen 4866
mp 1778 4604 4867
intro 4868
imp 391 1839
+ 70 0
= 4871 0
imp 4872 89
all 4873
imp 4874 89
imp 4875 89
imp 385 4876
imp 4877 89
imp 385 4878
imp 4879 89
imp 4870 4880
imp 4881 89
= 300 0
imp 4883 89
all 4884
imp 4885 89
imp 4886 89
imp 298 4887
imp 4888 89
imp 294 4889
imp 4890 89
imp 1519 4891
imp 4892 89
= 318 0
imp 4894 89
all 4895
imp 4896 89
imp 4897 89
imp 317 4898
imp 4899 89
imp 294 4900
imp 4901 89
imp 1763 4902
imp 4903 89
imp 4904 104
imp 4893 4905
= 169 127
imp 4907 89
all 4908
imp 4909 89
+ 3556 17
= 4911 0
imp 4912 89
all 4913
imp 4914 89
imp 4915 89
imp 4910 4916
imp 4917 89
imp 665 4918
imp 4919 89
imp 4633 4920
imp 4921 89
+ 3556 5
= 4923 0
imp 4924 89
all 4925
imp 4926 89
imp 4927 89
imp 1523 4928
imp 4929 89
imp 665 4930
imp 4931 89
imp 2138 4932
imp 4933 89
imp 4934 104
imp 4922 4935
all 4936
all 4906
all 4938
spec 334 0 2099
spec 4939 5 4940
spec 4937 1 4941
spec 4906 0 4942
mp 1759 4943 2099
mp 4870 2099 2340
mp 385 2099 2099
* 5 0
+ 4947 0
= 4948 0
spec 4873 0 2099
+ 4496 0
= 4951 1
+ 0 0
add0 0
law 4954
= 4951 3355
mul0 5
law 4957
refl 4948
law 4959
subst 4956 4947 0 4958 4960
subst 4952 4953 0 4955 4961
mp 4949 4950 4962
intro 4963
mp 4875 4946 4964
intro 4965
intro 4966
mp 4879 4945 4967
intro 4968
mp 4882 4944 4969
intro 4970
gen 4971
gen 4972
mp 1762 4869 4973
intro 4974
spec 371 1 2099
imp 481 276
imp 121 4977
spec 214 5 2099
spec 4978 51 4979
imp 1845 89
imp 1968 89
imp 4982 2011
spec 375 51 2099
spec 4983 5 4984
= 1436 232
imp 4986 89
all 4987
imp 4988 89
spec 181 127 2099
* 112 346
+ 4991 1
= 4992 232
imp 4993 89
all 4994
imp 4995 89
= 1436 4991
imp 4997 89
all 4998
imp 4999 89
* 127 346
= 3784 5001
imp 5002 89
all 5003
imp 5004 89
+ 5001 1
= 5006 5
imp 5007 89
all 5008
imp 5009 89
imp 5010 4118
imp 5005 5011
= 3798 17
imp 5013 89
all 5014
imp 5015 89
imp 108 4159
imp 5016 5017
all 5018
* 17 346
spec 125 230 2099
spec 5019 5020 5021
spec 5012 127 5022
* 346 17
* 346 112
= 5025 1
+ 17 17
= 1 4991
= 4991 1
+ 51 51
* 17 5030
* 112 5030
= 5032 1
* 17 51
+ 5034 5034
* 112 51
+ 5036 5036
= 5037 1
+ 17 5034
+ 112 5036
= 5040 113
spec 53 17 2099
refl 5039
law 5043
subst 5041 5034 17 5042 5044
+ 1 5036
= 5037 5046
refl 5035
law 5048
subst 5047 5034 17 5042 5049
subst 5038 5039 5027 5045 5050
* 112 216
+ 5036 299
= 5052 5053
* 127 8
+ 269 3556
= 5055 5056
all 5057
spec 74 17 2099
spec 5058 51 5059
spec 5054 51 5060
subst 5033 5035 5027 5051 5061
= 4991 299
= 1 5030
= 5030 1
+ 51 0
s 5066
= 5067 193
add0 51
law 5069
refl 5067
law 5071
subst 5068 5066 51 5070 5072
addS 51 0
law 5074
subst 5065 5067 346 5073 5075
refl 5030
law 5077
subst 5064 5030 346 5076 5078
refl 5020
law 5080
subst 5063 346 5030 5079 5081
subst 5029 5031 5027 5062 5082
subst 5028 5020 5027 5083 5081
* 5030 17
* 5030 112
= 5086 1
+ 3321 3321
+ 3401 3401
= 5089 1
+ 17 3321
+ 112 3401
= 5092 113
spec 56 17 2099
refl 5091
law 5095
subst 5093 3321 17 5094 5096
+ 1 3401
= 5089 5098
refl 5088
law 5100
subst 5099 3321 17 5094 5101
subst 5090 5091 5027 5097 5102
* 5030 1
+ 55 55
= 5104 5105
spec 3725 51 3726
spec 5106 17 5107
subst 5087 5088 5027 5103 5108
= 5025 1183
refl 5024
law 5111
subst 5110 346 5030 5079 5112
subst 5026 5085 5027 5109 5113
subst 5026 5027 5020 5084 5114
= 1 5025
subst 5116 5024 5027 5114 5112
subst 5029 5027 5024 5117 5083
imp 2674 1652
all 5119
all 5120
* 232 346
s 5122
+ 5123 1
= 5124 2680
imp 5125 89
all 5126
imp 5127 89
+ 2685 5122
= 17 5129
imp 5130 89
all 5131
imp 5132 89
imp 5133 89
imp 5128 5134
imp 5135 89
imp 5136 89
imp 5121 5137
imp 5138 89
imp 5139 89
imp 407 5140
imp 5141 89
imp 5142 89
all 5143
imp 5144 89
imp 5145 89
all 5146
imp 5147 89
= 231 230
imp 5149 89
all 5150
imp 5151 89
= 1436 233
imp 5153 89
all 5154
imp 5155 89
= 169 4308
imp 5157 89
all 5158
imp 5159 89
imp 5160 1652
all 5161
all 5162
s 2619
* 5164 5
s 5165
= 254 5166
imp 5167 89
all 5168
imp 5169 89
* 1 5166
+ 5171 112
= 17 5172
imp 5173 89
all 5174
imp 5175 89
imp 5176 89
imp 5170 5177
imp 5178 89
imp 5179 89
imp 5163 5180
imp 5181 89
imp 5182 89
imp 407 5183
imp 5184 89
imp 5185 89
all 5186
imp 5187 89
imp 5188 89
all 5189
imp 5190 89
imp 5191 4118
imp 5156 5192
imp 4110 5193
imp 1636 5194
imp 1631 4046
imp 4124 4046
= 254 4310
imp 5198 89
all 5199
imp 5200 89
+ 4315 112
= 17 5202
imp 5203 89
all 5204
imp 5205 89
imp 5206 89
imp 5201 5207
imp 5208 89
imp 5209 89
imp 4307 5210
imp 5211 89
imp 5212 89
imp 407 5213
imp 5214 89
imp 5215 89
all 5216
imp 5217 89
imp 5218 89
all 5219
imp 5220 89
imp 5221 4142
imp 5222 89
imp 5223 89
all 5224
imp 5225 89
imp 4129 5226
imp 1636 5227
imp 5228 89
imp 5197 5229
imp 5230 89
imp 5231 89
imp 5196 5232
imp 5233 89
= 3784 17
imp 5235 89
all 5236
imp 5237 89
imp 5238 4160
imp 5234 5239
imp 1636 5240
all 5241
= 811 0
imp 5243 288
= 216 428
imp 5245 89
all 5246
imp 5247 89
= 8 970
imp 5249 89
all 5250
imp 5251 89
= 4356 1637
imp 5253 89
all 5254
imp 5255 89
imp 5256 89
imp 5252 5257
imp 5258 89
imp 5259 89
imp 3965 5260
imp 5261 89
imp 5262 89
all 5263
imp 5264 89
imp 5248 5265
imp 1636 5266
imp 5267 89
imp 5244 5268
imp 5269 89
imp 5270 89
imp 3954 5271
imp 5272 89
= 4134 5
imp 5274 89
all 5275
imp 5276 89
imp 1666 5277
imp 1461 5278
imp 5273 5279
imp 1636 5280
all 5281
all 5282
spec 4171 127 4172
spec 5283 112 5284
spec 5242 253 5285
spec 5195 5020 5286
mp 1636 5287 4177
mp 4040 5288 2099
spec 92 253 2099
mp 5152 5289 5290
s 4991
+ 5292 1
= 5293 5166
imp 5294 89
all 5295
imp 5296 89
+ 5171 4991
= 17 5298
imp 5299 89
all 5300
imp 5301 89
imp 5302 89
imp 5297 5303
imp 5304 89
imp 5305 89
imp 5163 5306
imp 5307 89
imp 5308 89
imp 407 5309
imp 5310 89
imp 5311 89
all 5312
imp 5313 89
imp 5314 89
all 5315
imp 5316 89
imp 4015 5317
imp 1035 1652
all 5319
all 5320
= 5293 1044
imp 5322 89
all 5323
imp 5324 89
+ 1049 4991
= 17 5326
imp 5327 89
all 5328
imp 5329 89
imp 5330 89
imp 5325 5331
imp 5332 89
imp 5333 89
imp 5321 5334
imp 5335 89
imp 5336 89
imp 407 5337
imp 5338 89
imp 5339 89
all 5340
imp 5341 89
imp 5342 89
all 5343
imp 5344 89
imp 1666 5345
all 5346
spec 1072 346 2099
spec 5347 112 5348
spec 5318 17 5349
mp 1714 5350 2099
mp 5148 5291 5351
subst 4118 5020 5024 5118 5352
subst 4118 5024 5020 5115 5353
mp 5000 5023 5354
imp 1845 4996
imp 4996 1845
imp 5357 89
imp 5356 5358
all 4448
imp 5360 89
imp 481 5361
imp 5361 481
imp 5363 89
imp 5362 5364
imp 5365 89
imp 4234 5366
imp 665 5367
all 4463
imp 5369 89
imp 204 5370
imp 5370 204
imp 5372 89
imp 5371 5373
imp 5374 89
imp 4296 5375
imp 1366 5376
all 5377
all 4477
imp 5379 89
imp 204 5380
imp 5380 204
imp 5382 89
imp 5381 5383
imp 5384 89
imp 4350 5385
imp 294 5386
all 5387
all 5388
spec 1599 127 2099
spec 5389 17 5390
spec 5378 5 5391
spec 5368 346 5392
imp 4015 220
imp 1666 220
all 5395
spec 1361 346 2099
spec 564 51 2099
mp 353 5397 5398
spec 5396 112 5399
spec 5394 17 5400
mp 1714 5401 2099
mp 294 5393 5402
mp 1725 5403 2099
mp 5356 2099 2099
intro 5405
intro 5406
mp 5359 5404 5407
intro 5408
dne 5409
mp 1845 5410 2099
mp 4996 5355 5411
mp 4989 4990 5412
intro 5413
mp 4981 4985 5414
mp 1838 4980 5415
+ 5036 1
= 5417 232
imp 5418 89
all 5419
imp 5420 89
imp 385 5421
imp 5421 385
imp 5423 89
imp 5422 5424
spec 5368 51 5392
mp 294 5426 5402
mp 1725 5427 2099
mp 5423 2099 2099
intro 5429
intro 5430
mp 5425 5428 5431
intro 5432
dne 5433
= 113 232
imp 5435 89
all 5436
imp 5437 89
= 5417 112
imp 5439 89
all 5440
imp 5441 89
* 127 51
+ 5443 1
= 5444 127
imp 5445 89
all 5446
imp 5447 89
= 5444 5
imp 5449 89
all 5450
imp 5451 89
imp 902 5452
imp 5448 5453
* 232 51
+ 5455 1
= 5456 17
imp 5457 89
all 5458
imp 5459 89
= 5456 5
imp 5461 89
all 5462
imp 5463 89
imp 108 5464
imp 5460 5465
all 5466
spec 125 5034 2099
spec 5467 17 5468
spec 5454 127 5469
= 5034 17
= 5036 1
imp 5472 5452
spec 110 5034 2099
spec 5473 17 5474
mp 5471 5475 5042
mp 5442 5470 5476
= 1380 232
imp 5478 89
all 5479
imp 5480 89
= 128 408
imp 5482 89
all 5483
imp 5484 89
= 2794 5
imp 5486 89
all 5487
imp 5488 89
imp 5489 902
imp 5485 5490
= 1380 17
imp 5492 89
all 5493
imp 5494 89
imp 108 3832
imp 5495 5496
all 5497
spec 125 17 2099
spec 5498 127 5499
spec 5491 127 5500
= 128 127
imp 5502 89
all 5503
imp 5504 89
imp 4015 4019
imp 5481 5506
imp 4110 5507
imp 4051 5508
= 25 408
imp 5510 89
all 5511
imp 5512 89
imp 1666 4089
imp 5513 5514
imp 5234 5515
imp 4129 5516
all 5517
imp 1666 4133
imp 680 5519
imp 5273 5520
imp 5248 5521
all 5522
all 5523
imp 1666 669
imp 680 5525
imp 3978 5526
imp 665 5527
all 5528
all 5529
all 5530
spec 1625 346 2099
spec 5531 127 5532
spec 5524 112 5533
spec 5518 112 5534
spec 5509 17 5535
= 0 127
imp 5537 89
= 2 232
imp 5539 89
all 5540
imp 5541 89
spec 4617 127 4618
spec 97 127 2099
mp 5542 5543 5544
subst 191 0 127 2099 2339
mp 3980 2099 5546
intro 5547
mp 5538 5545 5548
mp 1366 5536 5549
mp 4040 5550 2099
spec 92 112 2099
mp 5505 5551 5552
mp 1714 5553 2099
mp 5438 5501 5554
= 127 127
= 232 1
imp 5557 5489
spec 110 127 2099
spec 5558 127 5559
refl 127
law 5561
mp 5556 5560 5562
mp 5481 5555 5563
mp 5438 5477 5564
mp 5421 5434 5565
mp 385 5416 5566
subst 4432 5 51 5567 2099
mp 370 4976 5568
intro 5569
intro 5570
intro 5571
gen 5572
gen 5573
gen 5574
intro 5575
intro 5576
gen 5577
gen 5578
mp 1748 4975 5579
intro 5580
imp 1384 89
imp 2798 1386
imp 3985 2816
all 5584
all 5585
imp 5586 4004
imp 5587 89
imp 5588 89
imp 407 5589
imp 5590 89
imp 5591 89
all 5592
imp 5593 89
imp 5594 89
all 5595
imp 5596 89
= 3784 1001
imp 5598 89
all 5599
imp 5600 89
imp 5601 89
imp 4019 5602
imp 5603 89
imp 5604 89
imp 5597 5605
imp 5606 89
imp 5607 89
all 5608
imp 5609 89
imp 1366 5610
imp 2793 5611
imp 5612 89
imp 3981 5613
imp 5614 89
imp 5615 89
imp 5583 5616
imp 5617 89
= 113 127
imp 5619 89
all 5620
imp 5621 89
imp 3232 1435
imp 5622 5623
imp 5618 5624
imp 1366 5625
imp 2793 5626
imp 3028 3980
imp 4055 3046
all 5629
all 5630
imp 5631 4074
imp 5632 89
imp 5633 89
imp 407 5634
imp 5635 89
imp 5636 89
all 5637
imp 5638 89
imp 5639 89
all 5640
imp 5641 89
= 3798 429
imp 5643 89
all 5644
imp 5645 89
imp 5646 89
imp 4089 5647
imp 5648 89
imp 5649 89
imp 5642 5650
imp 5651 89
imp 5652 89
all 5653
imp 5654 89
imp 4051 5655
imp 3005 5656
imp 5657 89
imp 4047 5658
imp 5659 89
imp 5660 89
imp 5628 5661
imp 5662 89
= 25 232
imp 5664 89
all 5665
imp 5666 89
imp 3019 4019
imp 5667 5668
imp 5663 5669
imp 4051 5670
imp 3005 5671
all 5672
= 377 428
imp 5674 89
all 5675
imp 5676 89
+ 428 1
= 5678 51
imp 5679 89
all 5680
imp 5681 89
imp 5682 288
v n13
* 5 5684
s 5685
+ 5686 1
= 5687 434
imp 5688 89
all 5689
imp 5690 89
+ 439 5685
= 127 5692
imp 5693 89
all 5694
imp 5695 89
imp 5696 89
imp 5691 5697
imp 5698 89
imp 427 5699
imp 1305 5700
all 5701
all 5702
imp 5703 1420
imp 5704 89
imp 5705 89
imp 407 5706
imp 5707 89
imp 5708 89
all 5709
imp 5710 89
imp 5711 89
all 5712
imp 5713 89
= 4134 1225
imp 5715 89
all 5716
imp 5717 89
imp 5718 89
imp 4133 5719
imp 5720 89
imp 5721 89
imp 5714 5722
imp 5723 89
imp 5724 89
all 5725
imp 5726 89
imp 4129 5727
imp 5677 5728
imp 5729 89
imp 4125 5730
imp 5731 89
imp 5732 89
imp 5683 5733
imp 5734 89
imp 412 3046
all 5736
all 5737
imp 5738 466
imp 5739 89
imp 5740 89
imp 407 5741
imp 5742 89
imp 5743 89
all 5744
imp 5745 89
imp 5746 89
all 5747
imp 5748 89
imp 5749 4089
imp 680 5750
imp 5735 5751
imp 4129 5752
imp 5677 5753
all 5754
all 5755
= 377 970
imp 5757 89
all 5758
imp 5759 89
+ 970 1
= 5761 51
imp 5762 89
all 5763
imp 5764 89
imp 5765 288
v n14
* 5 5767
s 5768
+ 5769 1
= 5770 434
imp 5771 89
all 5772
imp 5773 89
+ 439 5768
= 127 5775
imp 5776 89
all 5777
imp 5778 89
imp 5779 89
imp 5774 5780
imp 5781 89
imp 427 5782
imp 1305 5783
all 5784
all 5785
imp 5786 1420
imp 5787 89
imp 5788 89
imp 407 5789
imp 5790 89
imp 5791 89
all 5792
imp 5793 89
imp 5794 89
all 5795
imp 5796 89
= 1436 1389
imp 5798 89
all 5799
imp 5800 89
imp 5801 89
imp 1435 5802
imp 5803 89
imp 5804 89
imp 5797 5805
imp 5806 89
imp 5807 89
all 5808
imp 5809 89
imp 665 5810
imp 5760 5811
imp 5812 89
imp 1387 5813
imp 5814 89
imp 5815 89
imp 5766 5816
imp 5817 89
imp 412 5700
all 5819
all 5820
imp 5821 466
imp 5822 89
imp 5823 89
imp 407 5824
imp 5825 89
imp 5826 89
all 5827
imp 5828 89
imp 5829 89
all 5830
imp 5831 89
imp 5832 669
imp 680 5833
imp 5818 5834
imp 665 5835
imp 5760 5836
all 5837
all 5838
all 5839
spec 1609 127 2099
spec 5840 112 5841
spec 5756 17 5842
spec 5673 5 5843
spec 5627 1 5844
imp 5489 89
imp 5846 4283
spec 228 127 2099
spec 5847 51 5848
mp 5582 5849 2099
mp 1379 5845 5850
mp 665 5851 2099
mp 1457 5852 2099
mp 680 5853 2099
mp 1254 5854 2099
mp 669 2099 5855
intro 5856
imp 528 1240
all 5858
all 5859
imp 5860 1110
imp 5861 89
imp 5862 89
imp 407 5863
imp 5864 89
imp 5865 89
all 5866
imp 5867 89
imp 5868 89
all 5869
imp 5870 89
imp 528 1404
all 5872
all 5873
imp 5874 1110
imp 5875 89
imp 5876 89
imp 407 5877
imp 5878 89
imp 5879 89
all 5880
imp 5881 89
imp 5882 89
all 5883
imp 5884 89
imp 5885 348
spec 1123 127 2099
spec 5886 1 5887
imp 804 1404
all 5889
all 5890
s 3510
= 231 5892
imp 5893 89
all 5894
imp 5895 89
* 1 5892
+ 5897 127
= 17 5898
imp 5899 89
all 5900
imp 5901 89
imp 5902 89
imp 5896 5903
imp 5904 89
imp 5905 89
imp 5891 5906
imp 5907 89
imp 5908 89
imp 407 5909
imp 5910 89
imp 5911 89
all 5912
imp 5913 89
imp 5914 89
all 5915
imp 5916 89
= 25 0
imp 5918 89
all 5919
imp 5920 89
spec 1615 5 2099
imp 2798 191
imp 3019 5605
imp 5924 89
imp 5925 89
all 5926
imp 5927 89
imp 1366 5928
imp 2793 5929
imp 5930 89
imp 4460 5931
imp 5932 89
imp 5933 89
imp 5923 5934
imp 5935 89
imp 5936 191
imp 2798 5937
imp 3028 191
= 254 429
imp 5940 89
all 5941
imp 5942 89
imp 5943 89
imp 481 5944
imp 5945 89
imp 5946 89
imp 5749 5947
imp 5948 89
imp 5949 89
all 5950
imp 5951 89
imp 385 5952
imp 3005 5953
imp 5954 89
imp 392 5955
imp 5956 89
imp 5957 89
imp 5939 5958
imp 5959 89
imp 5960 191
imp 3028 5961
all 5962
spec 1620 127 2099
spec 5963 112 5964
spec 5938 17 5965
mp 1384 5966 2099
mp 1457 5967 2099
subst 121 17 0 5968 2099
mp 5921 5922 5969
subst 5917 5 0 5970 2099
mp 5871 5888 5971
subst 1726 1 51 5972 2310
subst 1435 51 1 5973 2099
mp 669 2099 5974
intro 5975
mp 5582 5857 5976
intro 5977
dne 5978
intro 5979
intro 5980
intro 5981
intro 5982
gen 5983
gen 5984
gen 5985
gen 5986
gen 5987
mp 1626 5581 5988
intro 5989
mp 390 2099 2099
intro 5991
intro 5992
mp 502 2099 5993
intro 5994
dne 5995
mp 389 5996 2099
intro 5997
intro 5998
gen 5999
gen 6000
gen 6001
mp 1621 5990 6002
intro 6003
spec 214 1 2099
spec 213 0 6005
mp 1614 6006 2099
mp 97 6007 4573
intro 6008
gen 6009
mp 1616 6004 6010
intro 6011
imp 5936 5928
imp 1366 6013
imp 2793 6014
imp 5960 5952
imp 385 6016
imp 3005 6017
all 6018
spec 508 127 2099
spec 6019 112 6020
spec 6015 17 6021
mp 1379 6022 2099
mp 665 6023 2099
mp 1457 6024 2099
= 128 17
imp 6026 89
all 6027
imp 6028 89
imp 108 902
imp 6029 6030
all 6031
spec 125 5 2099
spec 6032 1 6033
spec 123 127 6034
imp 3221 1207
imp 6036 89
imp 6037 89
imp 407 6038
imp 6039 89
imp 6040 89
all 6041
imp 6042 89
imp 6043 89
all 6044
imp 6045 89
= 128 232
imp 6047 89
all 6048
imp 6049 89
imp 1305 2816
all 6051
all 6052
imp 6053 1703
imp 6054 89
imp 6055 89
imp 407 6056
imp 6057 89
imp 6058 89
all 6059
imp 6060 89
imp 6061 89
all 6062
imp 6063 89
imp 5597 121
imp 6064 6065
imp 6050 6066
imp 4129 6067
= 1380 408
imp 6069 89
all 6070
imp 6071 89
imp 3985 3046
all 6073
all 6074
= 231 3990
imp 6076 89
all 6077
imp 6078 89
+ 3995 127
= 17 6080
imp 6081 89
all 6082
imp 6083 89
imp 6084 89
imp 6079 6085
imp 6086 89
imp 6087 89
imp 6075 6088
imp 6089 89
imp 6090 89
imp 407 6091
imp 6092 89
imp 6093 89
all 6094
imp 6095 89
imp 6096 89
all 6097
imp 6098 89
imp 5642 108
imp 6099 6100
imp 6072 6101
imp 5248 6102
all 6103
= 216 970
imp 6105 89
all 6106
imp 6107 89
= 2794 112
imp 6109 89
all 6110
imp 6111 89
imp 4055 5700
all 6113
all 6114
= 231 4060
imp 6116 89
all 6117
imp 6118 89
+ 4065 127
= 17 6120
imp 6121 89
all 6122
imp 6123 89
imp 6124 89
imp 6119 6125
imp 6126 89
imp 6127 89
imp 6115 6128
imp 6129 89
imp 6130 89
imp 407 6131
imp 6132 89
imp 6133 89
all 6134
imp 6135 89
imp 6136 89
all 6137
imp 6138 89
imp 1152 5700
all 6140
all 6141
imp 6142 1171
imp 6143 89
imp 6144 89
imp 407 6145
imp 6146 89
imp 6147 89
all 6148
imp 6149 89
imp 6150 89
all 6151
imp 6152 89
imp 6153 108
imp 6139 6154
imp 6112 6155
imp 6108 6156
all 6157
all 6158
= 216 1388
imp 6160 89
all 6161
imp 6162 89
imp 5786 1324
imp 6164 89
imp 6165 89
imp 407 6166
imp 6167 89
imp 6168 89
all 6169
imp 6170 89
imp 6171 89
all 6172
imp 6173 89
imp 1152 5783
all 6175
all 6176
imp 6177 1171
imp 6178 89
imp 6179 89
imp 407 6180
imp 6181 89
imp 6182 89
all 6183
imp 6184 89
imp 6185 89
all 6186
imp 6187 89
imp 6188 108
imp 6174 6189
imp 132 6190
imp 6163 6191
all 6192
all 6193
all 6194
spec 1374 232 2099
spec 6195 17 6196
spec 6159 112 6197
spec 6104 5 6198
spec 6068 1 6199
spec 3298 232 3299
mp 353 6201 3301
mp 2793 6202 2099
mp 4051 6200 6203
mp 5622 6204 2099
mp 6046 6205 2099
mp 1431 6206 2099
mp 108 6035 6207
mp 1435 6208 2099
intro 6209
mp 1440 2099 2099
intro 6211
intro 6212
mp 1442 2099 6213
intro 6214
dne 6215
mp 1440 6210 6216
intro 6217
mp 1435 2099 2099
intro 6219
intro 6220
mp 1442 2099 6221
intro 6222
dne 6223
mp 1435 6218 6224
intro 6225
mp 1443 2099 2099
intro 6227
intro 6228
mp 1445 2099 6229
intro 6230
dne 6231
mp 1443 6226 6232
intro 6233
mp 1431 2099 2099
intro 6235
intro 6236
mp 1445 2099 6237
intro 6238
dne 6239
mp 1431 6234 6240
intro 6241
mp 1446 6242 2099
mp 5667 2099 6243
intro 6244
gen 6245
mp 1448 6025 6246
intro 6247
dne 6248
intro 6249
intro 6250
intro 6251
intro 6252
intro 6253
gen 6254
gen 6255
gen 6256
gen 6257
gen 6258
mp 1610 6012 6259
intro 6260
all 1526
imp 6262 89
= 1585 654
imp 6264 89
all 6265
imp 6266 89
= 147 259
imp 6268 89
all 6269
imp 6270 89
= 4223 5
imp 6272 89
all 6273
imp 6274 89
imp 6275 3398
imp 6271 6276
= 3638 17
imp 6278 89
all 6279
imp 6280 89
= 3638 5
imp 6282 89
all 6283
imp 6284 89
imp 108 6285
imp 6281 6286
all 6287
spec 125 70 2099
spec 6288 69 6289
spec 6277 112 6290
= 113 112
imp 6292 89
all 6293
imp 6294 89
= 147 269
imp 6296 89
all 6297
imp 6298 89
imp 108 6299
imp 5505 6300
= 4285 3425
imp 6302 89
all 6303
imp 6304 89
imp 108 6305
imp 5481 6306
all 6307
* 408 17
+ 6309 1
= 6310 148
imp 6311 89
all 6312
imp 6313 89
imp 108 6314
imp 6112 6315
all 6316
all 6317
spec 157 17 2099
spec 6318 17 6319
spec 6308 1 6320
spec 6301 5 6321
spec 92 17 2099
mp 6295 6322 6323
mp 204 6324 2099
mp 6267 6291 6325
imp 274 89
all 6327
imp 6328 89
imp 665 6329
imp 6330 89
imp 2138 6331
imp 6332 89
all 272
imp 6334 89
imp 6333 6335
= 336 408
imp 6337 89
imp 317 6338
imp 6339 89
imp 6340 89
all 6341
imp 6342 89
imp 385 6343
imp 6344 89
imp 392 6345
imp 6346 89
all 6338
imp 6348 89
imp 6347 6349
all 6350
spec 1557 112 2099
spec 6351 17 6352
spec 6336 5 6353
mp 1535 6354 2099
mp 6263 6326 6355
intro 6356
mp 1590 2099 6357
= 231 127
imp 6359 89
all 6360
imp 6361 89
spec 181 112 2099
= 231 148
imp 6364 89
all 6365
imp 6366 89
= 1436 146
imp 6368 89
all 6369
imp 6370 89
imp 3398 3948
imp 6371 6372
imp 108 4118
imp 5238 6374
all 6375
spec 125 253 2099
spec 6376 70 6377
spec 6373 112 6378
* 112 168
+ 6380 1
= 6381 148
imp 6382 89
all 6383
imp 6384 89
= 231 6380
imp 6386 89
all 6387
imp 6388 89
* 127 253
= 1436 6390
imp 6391 89
all 6392
imp 6393 89
+ 6390 1
= 6395 5
imp 6396 89
all 6397
imp 6398 89
imp 6399 3948
imp 6394 6400
spec 6376 1575 6377
spec 6401 70 6402
* 127 6
= 1436 6404
imp 6405 89
all 6406
imp 6407 89
imp 6333 6408
imp 665 6409
= 3784 1575
imp 6411 89
all 6412
imp 6413 89
imp 6347 6414
imp 385 6415
all 6416
spec 1583 112 2099
spec 6417 17 6418
spec 6410 5 6419
mp 294 6420 2099
mp 1535 6421 2099
mp 6389 6403 6422
= 6395 269
imp 6424 89
all 6425
imp 6426 89
imp 1800 6427
imp 5505 6428
spec 6308 6 6320
spec 6429 1 6430
mp 6295 6431 6323
imp 204 89
spec 228 1 2099
spec 227 5 6434
mp 6433 6435 2099
mp 186 6432 6436
mp 6385 6423 6437
mp 6367 6379 6438
mp 1589 6439 2099
mp 6362 6363 6440
intro 6441
dne 6442
intro 6443
mp 1591 6358 6444
intro 6445
intro 6446
intro 6447
gen 6448
gen 6449
gen 6450
gen 6451
mp 1600 6261 6452
intro 6453
mp 1549 2099 2099
intro 6455
intro 6456
mp 1551 2099 6457
intro 6458
dne 6459
mp 385 6460 2099
+ 5 654
s 6462
+ 6463 1
= 6464 6380
imp 6465 89
all 6466
imp 6467 89
= 231 6463
imp 6469 89
all 6470
imp 6471 89
+ 17 259
s 6473
= 1436 6474
imp 6475 89
all 6476
imp 6477 89
+ 6474 1
= 6479 5
imp 6480 89
all 6481
imp 6482 89
imp 6483 3948
imp 6478 6484
+ 1 69
s 6486
spec 6376 6487 6377
spec 6485 1575 6488
= 253 6487
imp 3731 3948
spec 110 253 2099
spec 6491 6487 6492
= 230 193
= 127 1
= 742 1
+ 1 2018
= 1 6462
= 6462 8
spec 3456 5 3457
refl 6486
law 6501
subst 6499 69 2018 6500 6502
subst 6498 6486 6497 6503 6502
+ 2018 1
* 17 112
+ 6506 1
+ 1 6506
= 6507 6508
spec 15 2018 2099
spec 6509 1 6510
= 742 13
refl 336
law 6513
subst 6512 69 2018 6500 6514
subst 6496 6505 6497 6511 6515
subst 6496 6497 6486 6504 6516
= 1 742
subst 6518 336 112 2099 6514
subst 6495 336 6486 6517 6519
refl 253
law 6521
subst 6494 112 6486 6520 6522
mp 6490 6493 6523
mp 6472 6489 6524
+ 112 654
+ 6526 1
= 6527 6380
imp 6528 89
all 6529
imp 6530 89
= 6464 6526
imp 6532 89
all 6533
imp 6534 89
+ 127 259
= 6479 6536
imp 6537 89
all 6538
imp 6539 89
+ 6536 1
= 6541 5
imp 6542 89
all 6543
imp 6544 89
imp 6545 6483
imp 6540 6546
+ 112 4669
s 6548
+ 6549 1
= 6550 17
imp 6551 89
all 6552
imp 6553 89
= 6550 5
imp 6555 89
all 6556
imp 6557 89
imp 108 6558
imp 6554 6559
all 6560
+ 17 69
spec 125 6487 2099
spec 6561 6562 6563
spec 6547 1575 6564
= 1524 654
imp 6566 89
all 6567
imp 6568 89
+ 127 5
= 6479 6570
imp 6571 89
all 6572
imp 6573 89
imp 6275 6574
imp 4910 6575
+ 112 17
s 6577
+ 6578 1
= 6579 772
imp 6580 89
all 6581
imp 6582 89
imp 108 6583
imp 258 6584
all 6585
spec 1573 1 2099
spec 1572 17 6587
spec 6586 69 6588
spec 6576 69 6589
mp 317 6590 2099
spec 92 69 2099
mp 6569 6591 6592
mp 6535 6565 6593
= 6562 1575
= 6526 1
imp 6596 6545
spec 110 6562 2099
spec 6597 1575 6598
+ 2018 17
= 1 6380
= 6380 1
* 17 3721
+ 51 17
* 112 6604
= 6605 1
+ 17 2018
+ 1 112
= 113 6608
spec 15 17 2099
spec 6609 2018 6610
+ 5034 69
+ 5036 654
= 6613 1
= 6526 113
refl 6562
law 6616
subst 6615 69 2018 6500 6617
+ 1 654
= 6613 6619
refl 6612
law 6621
subst 6620 5034 17 5042 6622
subst 6614 6562 6607 6618 6623
spec 5054 5 5060
subst 6606 6612 6607 6624 6625
subst 6606 6607 6600 6611 6626
= 6380 299
= 168 1
= 25 42
spec 15 5 2099
spec 6630 51 6631
+ 17 51
= 1 6633
= 6633 1
+ 17 0
s 6636
= 6637 193
add0 5
law 6639
refl 3358
law 6641
subst 6638 3357 5 6640 6642
addS 5 0
law 6644
subst 6635 3358 6 6643 6645
refl 3352
law 6647
subst 6634 3352 6 6646 6648
subst 6629 3352 3721 6632 6649
refl 1575
law 6651
subst 6628 6 3721 6650 6652
subst 6602 6603 6600 6627 6653
subst 6601 1575 6600 6654 6652
subst 6596 6607 6600 6611 6618
subst 6596 6600 1575 6655 6656
mp 6595 6599 6657
mp 6531 6594 6658
mp 6468 6525 6659
intro 6660
mp 337 2099 2099
intro 6662
intro 6663
mp 339 2099 6664
intro 6665
dne 6666
mp 337 6661 6667
intro 6668
mp 317 6669 4581
intro 6670
mp 340 6671 2099
mp 6389 2099 6672
intro 6673
gen 6674
mp 1492 6461 6675
intro 6676
dne 6677
intro 6678
intro 6679
gen 6680
gen 6681
gen 6682
mp 1584 6454 6683
intro 6684
+ 230 17
+ 6686 1
= 6687 135
imp 6688 89
all 6689
imp 6690 89
= 1564 6686
imp 6692 89
all 6693
imp 6694 89
+ 232 112
s 6696
+ 6697 1
+ 233 112
= 6698 6699
imp 6700 89
all 6701
imp 6702 89
+ 6699 1
= 6704 5
imp 6705 89
all 6706
imp 6707 89
= 6698 5
imp 6709 89
all 6710
imp 6711 89
imp 6708 6712
imp 6703 6713
+ 1267 1
= 6715 17
imp 6716 89
all 6717
imp 6718 89
= 6715 5
imp 6720 89
all 6721
imp 6722 89
imp 108 6723
imp 6719 6724
all 6725
+ 253 5
s 135
spec 125 6728 2099
spec 6726 6727 6729
spec 6714 25 6730
= 6728 6727
= 1563 1
imp 6733 6712
spec 110 6728 2099
spec 6734 6727 6735
= 1 6686
s 128
= 231 6738
spec 11 112 2099
spec 6739 5 6740
refl 6727
law 6742
subst 6737 6727 6728 6741 6743
mp 6732 6736 6744
mp 6695 6731 6745
= 6704 6570
imp 6747 89
all 6748
imp 6749 89
imp 121 6750
imp 3777 6751
+ 1031 17
+ 6753 1
= 6754 772
imp 6755 89
all 6756
imp 6757 89
imp 108 6758
imp 3788 6759
all 6760
+ 2619 17
+ 6762 1
= 6763 135
imp 6764 89
all 6765
imp 6766 89
imp 108 6767
imp 3802 6768
all 6769
all 6770
spec 144 253 2099
spec 6771 17 6772
spec 6761 5 6773
spec 6752 1 6774
mp 1562 6775 2099
mp 108 6776 2099
mp 6691 6746 6777
intro 6778
intro 6779
gen 6780
gen 6781
gen 6782
gen 6783
mp 1574 6685 6784
intro 6785
imp 329 89
all 6787
= 1 127
imp 391 6789
= 1502 232
imp 6791 89
all 6792
imp 6793 89
imp 6794 89
imp 226 6795
imp 6796 89
imp 385 6797
imp 6798 89
imp 6790 6799
imp 6800 89
imp 6801 89
all 6802
imp 6803 89
spec 1517 17 2099
spec 6804 5 6805
spec 1526 1 2099
= 4223 232
imp 6808 89
imp 268 6809
imp 6810 89
imp 6811 89
all 6812
imp 6813 89
imp 665 6814
imp 6815 89
imp 1387 6816
imp 6817 89
imp 1386 6789
= 4923 232
imp 6820 89
all 6821
imp 6822 89
imp 6823 89
imp 1523 6824
imp 6825 89
imp 665 6826
imp 6827 89
imp 6819 6828
imp 6829 89
imp 6830 1525
imp 6818 6831
= 4285 408
imp 6833 89
imp 4283 6834
imp 6835 89
imp 6836 89
all 6837
imp 6838 89
imp 1366 6839
imp 6840 89
imp 4279 6841
imp 6842 89
= 1 232
imp 3980 6844
* 232 1
+ 6846 5
= 6847 408
imp 6848 89
all 6849
imp 6850 89
imp 6851 89
imp 268 6852
imp 6853 89
imp 1366 6854
imp 6855 89
imp 6845 6856
imp 6857 89
imp 6858 271
imp 6843 6859
all 6860
= 1 408
imp 288 6862
= 318 811
imp 6864 89
all 6865
imp 6866 89
imp 6867 89
imp 317 6868
imp 6869 89
imp 294 6870
imp 6871 89
imp 6863 6872
imp 6873 89
imp 6874 6337
imp 2086 6875
all 6876
all 6877
spec 1547 112 2099
spec 6878 17 6879
spec 6861 5 6880
spec 6832 1 6881
mp 1535 6882 2099
mp 329 6883 2099
mp 337 6807 6884
intro 6885
mp 6263 2099 6886
intro 6887
gen 6888
mp 6788 6806 6889
intro 6890
dne 6891
intro 6892
gen 6893
gen 6894
gen 6895
mp 1558 6786 6896
intro 6897
imp 6830 1528
imp 6818 6899
imp 665 6900
imp 6858 274
imp 6843 6902
imp 1366 6903
all 6904
imp 6874 6340
imp 2086 6906
imp 294 6907
all 6908
all 6909
spec 1541 112 2099
spec 6910 17 6911
spec 6905 5 6912
spec 6901 1 6913
mp 294 6914 4625
mp 1535 6915 2099
mp 329 6916 2099
mp 339 6917 6664
intro 6918
dne 6919
mp 337 2099 6920
intro 6921
mp 313 2099 2099
intro 6923
intro 6924
mp 328 2099 6925
intro 6926
dne 6927
mp 288 6928 2099
spec 3 1 2099
= 654 1
* 0 5
spec 49 5 2099
= 654 3334
refl 69
law 6935
subst 6934 17 0 2099 6936
subst 6931 6932 0 6933 6937
subst 6512 69 0 6938 6514
subst 6496 2 1 6930 6939
subst 6496 1 112 6929 6940
mp 337 2099 6941
intro 6942
mp 2049 6922 6943
intro 6944
dne 6945
intro 6946
intro 6947
gen 6948
gen 6949
gen 6950
gen 6951
mp 1548 6898 6952
intro 6953
mp 294 4610 2099
= 742 127
imp 6956 89
imp 4910 6957
imp 6958 89
= 4911 232
imp 6960 89
all 6961
imp 6962 89
imp 6963 89
imp 4910 6964
imp 6965 89
imp 258 6961
imp 6967 89
+ 4669 1
= 6969 408
imp 6970 89
imp 4283 6971
imp 6972 89
= 5 17
imp 6974 89
imp 3853 6975
= 4461 408
imp 6977 89
imp 4283 6978
imp 6979 89
= 127 5
imp 6981 277
imp 6982 89
imp 6980 6983
imp 4674 6984
spec 4710 1 4780
spec 6985 17 6986
mp 4664 6987 2099
mp 6968 6988 2099
mp 6974 2099 2099
intro 6990
intro 6991
mp 6976 6989 6992
intro 6993
dne 6994
subst 6973 5 17 6995 2099
intro 6996
mp 258 2099 2099
mp 6960 6998 2099
intro 6999
mp 6968 6997 7000
mp 264 2099 7001
intro 7002
gen 7003
mp 6962 2099 7004
intro 7005
dne 7006
intro 7007
mp 6963 2099 2099
intro 7009
intro 7010
mp 6965 2099 7011
intro 7012
dne 7013
mp 6963 7008 7014
intro 7015
mp 4910 2099 2099
intro 7017
intro 7018
mp 6965 2099 7019
intro 7020
dne 7021
mp 4910 7016 7022
intro 7023
= 5 127
imp 1386 7025
imp 665 6966
imp 7027 89
imp 7026 7028
mp 7027 2099 2099
intro 7030
intro 7031
mp 7029 2099 7032
intro 7033
dne 7034
mp 665 7035 2099
mp 6966 7024 7036
intro 7037
mp 1525 7038 4821
intro 7039
mp 1523 7040 4829
intro 7041
mp 1528 7042 2099
mp 6959 2099 7043
intro 7044
gen 7045
mp 1530 6955 7046
intro 7047
dne 7048
intro 7049
intro 7050
intro 7051
gen 7052
gen 7053
gen 7054
gen 7055
mp 1542 6954 7056
intro 7057
= 336 127
imp 7059 89
imp 317 7060
imp 7061 89
imp 7062 89
all 7063
imp 7064 89
imp 7065 89
all 7066
imp 7067 89
imp 220 7068
spec 1498 5 2099
spec 7069 1 7070
spec 4617 1 4618
mp 97 7072 4573
subst 191 0 1 2099 2339
mp 191 2099 7074
intro 7075
mp 4562 7073 7076
mp 220 7071 7077
imp 6788 89
imp 6830 89
all 7080
imp 7081 89
spec 7080 1 2099
imp 1528 6830
imp 274 6858
all 7085
imp 6340 6874
all 7087
all 7088
spec 344 112 2099
spec 7089 17 7090
spec 7086 5 7091
spec 7084 1 7092
mp 340 7093 2099
mp 329 7083 7094
intro 7095
mp 7082 2099 7096
intro 7097
gen 7098
mp 1492 2099 7099
intro 7100
dne 7101
mp 7079 2099 7102
intro 7103
gen 7104
mp 1495 7078 7105
intro 7106
dne 7107
mp 1516 2099 7108
intro 7109
= 5 5
imp 191 7111
+ 59 17
= 7113 17
imp 7114 89
all 7115
imp 7116 89
imp 7117 89
imp 186 7118
imp 7119 89
imp 220 7120
imp 7121 89
imp 7112 7122
imp 7123 89
spec 1514 5 2099
intro 2236
mp 7112 2099 7126
spec 4563 1 4564
mp 220 7128 2099
mp 4561 7129 2311
intro 7130
dne 7131
intro 7132
mp 7121 7127 7133
intro 7134
mp 7124 7125 7135
intro 7136
mp 1516 2099 7137
intro 7138
mp 192 7110 7139
intro 7140
dne 7141
gen 7142
gen 7143
mp 1518 7058 7144
intro 7145
spec 221 1 2099
mp 220 7147 2099
imp 1768 89
all 7149
imp 7150 89
= 336 232
imp 7152 89
imp 317 7153
imp 7154 89
imp 7155 89
all 7156
imp 7157 89
imp 7158 89
all 7159
imp 7160 89
= 7 168
imp 7162 89
all 7163
imp 7164 89
* 168 1
+ 7166 5
= 7167 127
imp 7168 89
all 7169
imp 7170 89
imp 7171 89
imp 7165 7172
imp 7173 89
imp 7174 89
all 7175
spec 623 1 2099
spec 622 17 7177
= 7 230
imp 7179 89
all 7180
imp 7181 89
+ 3510 1
= 7183 232
imp 7184 89
imp 7182 7185
imp 7186 89
imp 7187 89
all 7188
imp 7189 89
imp 7190 89
all 7191
imp 7192 89
= 7 233
imp 7194 89
all 7195
imp 7196 89
+ 238 1
= 7198 408
imp 7199 89
imp 7197 7200
imp 7201 89
imp 7202 89
all 7203
imp 7204 89
imp 7205 89
all 7206
imp 7207 89
spec 7206 1 2099
imp 853 7169
imp 7210 89
spec 7188 5 2099
mp 853 2099 2099
mp 7168 7213 2099
intro 7214
mp 7211 7212 7215
intro 7216
mp 7190 7209 7217
intro 7218
mp 7208 2099 7219
intro 7220
gen 7221
mp 7170 2099 7222
intro 7223
dne 7224
intro 7225
mp 7171 2099 2099
intro 7227
intro 7228
mp 7173 2099 7229
intro 7230
dne 7231
mp 7171 7226 7232
intro 7233
mp 7165 2099 2099
intro 7235
intro 7236
mp 7173 2099 7237
intro 7238
dne 7239
mp 7165 7234 7240
intro 7241
mp 7174 7242 2099
mp 7193 2099 7243
intro 7244
gen 7245
mp 7176 7178 7246
intro 7247
dne 7248
subst 7161 193 5 2237 7249
mp 7151 2099 7250
intro 7251
gen 7252
mp 196 7148 7253
intro 7254
dne 7255
intro 7256
gen 7257
gen 7258
mp 1499 7146 7259
intro 7260
imp 669 89
spec 227 112 6434
= 254 112
imp 7264 89
all 7265
imp 7266 89
spec 181 17 2099
imp 121 1465
imp 1562 7269
imp 108 3948
imp 4114 7271
all 7272
spec 125 168 2099
spec 7273 5 7274
spec 7270 17 7275
mp 1461 7276 2099
imp 1435 5622
imp 3232 7278
imp 5618 7279
imp 2793 7280
imp 4019 5667
imp 3019 7282
imp 5663 7283
imp 3005 7284
all 7285
imp 4089 680
imp 5749 7287
imp 5735 7288
imp 5677 7289
all 7290
all 7291
imp 5832 1476
imp 5818 7293
imp 5760 7294
all 7295
all 7296
all 7297
spec 1483 127 2099
spec 7298 112 7299
spec 7292 17 7300
spec 7286 5 7301
spec 7281 1 7302
mp 1379 7303 2099
mp 1457 7304 2099
mp 1254 7305 2099
mp 669 7306 2099
mp 680 7277 7307
mp 7267 7268 7308
intro 7309
mp 7262 7263 7310
intro 7311
intro 7312
intro 7313
intro 7314
gen 7315
gen 7316
gen 7317
gen 7318
gen 7319
mp 1490 7261 7320
intro 7321
imp 1461 89
imp 1465 89
imp 7324 669
spec 375 17 2099
spec 7325 5 7326
spec 6376 1 6377
spec 7272 112 7328
imp 3232 3948
imp 1562 7330
imp 5618 7331
imp 1366 7332
imp 2793 7333
imp 3019 4118
imp 4114 7335
imp 5663 7336
imp 4051 7337
imp 3005 7338
all 7339
imp 5749 4159
imp 1461 7341
imp 5735 7342
imp 4129 7343
imp 5677 7344
all 7345
all 7346
imp 5832 1465
imp 1461 7348
imp 5818 7349
imp 665 7350
imp 5760 7351
all 7352
all 7353
all 7354
spec 1474 127 2099
spec 7355 112 7356
spec 7347 17 7357
spec 7340 5 7358
spec 7334 1 7359
mp 1379 7360 2099
spec 2379 1 2380
spec 2378 112 7362
imp 3232 220
imp 3019 220
all 7365
spec 1361 127 2099
spec 3298 127 3299
mp 353 7368 3301
mp 1379 7369 2099
mp 1366 7367 7370
spec 7366 5 7371
spec 7364 1 7372
mp 1254 7373 2099
mp 220 7363 7374
mp 669 7375 2099
mp 665 7361 7376
mp 1457 7377 2099
mp 1461 7378 2099
mp 1254 7379 2099
mp 1465 7329 7380
mp 669 7381 2099
mp 6362 6363 7382
intro 7383
mp 7323 7327 7384
intro 7385
intro 7386
intro 7387
intro 7388
gen 7389
gen 7390
gen 7391
gen 7392
gen 7393
mp 1484 7322 7394
intro 7395
+ 1079 1
= 7397 17
imp 7398 89
all 7399
imp 7400 89
* 17 811
= 3784 7402
imp 7403 89
all 7404
imp 7405 89
+ 7402 1
= 7407 5
imp 7408 89
all 7409
imp 7410 89
imp 7411 4118
imp 7406 7412
* 1 232
spec 5019 7414 5021
spec 7413 5 7415
mp 1440 7416 2099
= 2892 2680
imp 7418 89
all 7419
imp 7420 89
+ 2685 2890
= 17 7422
imp 7423 89
all 7424
imp 7425 89
imp 7426 89
imp 7421 7427
imp 7428 89
imp 7429 89
imp 2677 7430
imp 7431 89
imp 7432 89
imp 407 7433
imp 7434 89
imp 7435 89
all 7436
imp 7437 89
imp 7438 89
all 7439
imp 7440 89
imp 5160 2816
all 7442
all 7443
* 127 970
s 7445
+ 7446 1
= 7447 5166
imp 7448 89
all 7449
imp 7450 89
+ 5171 7445
= 17 7452
imp 7453 89
all 7454
imp 7455 89
imp 7456 89
imp 7451 7457
imp 7458 89
imp 7459 89
imp 7444 7460
imp 7461 89
imp 7462 89
imp 407 7463
imp 7464 89
imp 7465 89
all 7466
imp 7467 89
imp 7468 89
all 7469
imp 7470 89
imp 6053 1420
imp 7472 89
imp 7473 89
imp 407 7474
imp 7475 89
imp 7476 89
all 7477
imp 7478 89
imp 7479 89
all 7480
imp 7481 89
imp 7482 7411
imp 7471 7483
imp 3777 7484
imp 4129 7485
s 1388
= 169 7487
imp 7488 89
all 7489
imp 7490 89
imp 7491 3046
all 7492
all 7493
s 2670
* 7495 5
s 7496
= 231 7497
imp 7498 89
all 7499
imp 7500 89
* 1 7497
+ 7502 127
= 17 7503
imp 7504 89
all 7505
imp 7506 89
imp 7507 89
imp 7501 7508
imp 7509 89
imp 7510 89
imp 7494 7511
imp 7512 89
imp 7513 89
imp 407 7514
imp 7515 89
imp 7516 89
all 7517
imp 7518 89
imp 7519 89
all 7520
imp 7521 89
imp 6075 4004
imp 7523 89
imp 7524 89
imp 407 7525
imp 7526 89
imp 7527 89
all 7528
imp 7529 89
imp 7530 89
all 7531
imp 7532 89
imp 7533 108
imp 7522 7534
imp 3788 7535
imp 5248 7536
all 7537
s 2800
= 169 7539
imp 7540 89
all 7541
imp 7542 89
imp 7543 5700
all 7544
all 7545
s 4308
* 7547 5
s 7548
= 231 7549
imp 7550 89
all 7551
imp 7552 89
* 1 7549
+ 7554 127
= 17 7555
imp 7556 89
all 7557
imp 7558 89
imp 7559 89
imp 7553 7560
imp 7561 89
imp 7562 89
imp 7546 7563
imp 7564 89
imp 7565 89
imp 407 7566
imp 7567 89
imp 7568 89
all 7569
imp 7570 89
imp 7571 89
all 7572
imp 7573 89
imp 7574 6154
imp 3802 7575
imp 6108 7576
all 7577
all 7578
spec 6195 253 6196
spec 7579 17 7580
spec 7538 7414 7581
spec 7486 5 7582
mp 4051 7583 6203
mp 1562 7584 2099
* 112 970
s 7586
+ 7587 1
= 7588 5166
imp 7589 89
all 7590
imp 7591 89
+ 5171 7586
= 17 7593
imp 7594 89
all 7595
imp 7596 89
imp 7597 89
imp 7592 7598
imp 7599 89
imp 7600 89
imp 7444 7601
imp 7602 89
imp 7603 89
imp 407 7604
imp 7605 89
imp 7606 89
all 7607
imp 7608 89
imp 7609 89
all 7610
imp 7611 89
imp 5597 7612
imp 1035 3046
all 7614
all 7615
* 112 1388
s 7617
+ 7618 1
= 7619 1044
imp 7620 89
all 7621
imp 7622 89
+ 1049 7617
= 17 7624
imp 7625 89
all 7626
imp 7627 89
imp 7628 89
imp 7623 7629
imp 7630 89
imp 7631 89
imp 7616 7632
imp 7633 89
imp 7634 89
imp 407 7635
imp 7636 89
imp 7637 89
all 7638
imp 7639 89
imp 7640 89
all 7641
imp 7642 89
imp 5749 7643
all 7644
spec 1072 232 2099
spec 7645 112 7646
spec 7613 1 7647
mp 1431 7648 2099
mp 7441 7585 7649
mp 6046 7650 2099
mp 7401 7417 7651
intro 7652
mp 1440 7653 6216
intro 7654
mp 1435 7655 6224
intro 7656
mp 1443 7657 6232
intro 7658
mp 1431 7659 6240
intro 7660
mp 1446 7661 2099
mp 4114 2099 7662
intro 7663
gen 7664
mp 1448 6025 7665
intro 7666
dne 7667
intro 7668
intro 7669
intro 7670
intro 7671
intro 7672
gen 7673
gen 7674
gen 7675
gen 7676
gen 7677
mp 1475 7396 7678
intro 7679
= 299 5
imp 7681 89
all 7682
imp 7683 89
imp 192 121
imp 7684 7685
spec 523 5 2099
spec 7686 1 7687
= 1380 127
imp 7689 89
all 7690
imp 7691 89
imp 3985 1404
all 7693
all 7694
= 1436 3990
imp 7696 89
all 7697
imp 7698 89
+ 3995 232
= 17 7700
imp 7701 89
all 7702
imp 7703 89
imp 7704 89
imp 7699 7705
imp 7706 89
imp 7707 89
imp 7695 7708
imp 7709 89
imp 7710 89
imp 407 7711
imp 7712 89
imp 7713 89
all 7714
imp 7715 89
imp 7716 89
all 7717
imp 7718 89
imp 1431 7684
imp 7719 7720
imp 7692 7721
= 2794 232
imp 7723 89
all 7724
imp 7725 89
imp 4055 2816
all 7727
all 7728
imp 7729 6128
imp 7730 89
imp 7731 89
imp 407 7732
imp 7733 89
imp 7734 89
all 7735
imp 7736 89
imp 7737 89
all 7738
imp 7739 89
imp 5597 520
imp 7740 7741
imp 7726 7742
all 7743
= 3024 112
imp 7745 89
all 7746
imp 7747 89
imp 4304 3046
all 7749
all 7750
= 231 4310
imp 7752 89
all 7753
imp 7754 89
+ 4315 127
= 17 7756
imp 7757 89
all 7758
imp 7759 89
imp 7760 89
imp 7755 7761
imp 7762 89
imp 7763 89
imp 7751 7764
imp 7765 89
imp 7766 89
imp 407 7767
imp 7768 89
imp 7769 89
all 7770
imp 7771 89
imp 7772 89
all 7773
imp 7774 89
imp 3060 520
imp 7775 7776
imp 7748 7777
all 7778
all 7779
imp 5703 1324
imp 7781 89
imp 7782 89
imp 407 7783
imp 7784 89
imp 7785 89
all 7786
imp 7787 89
imp 7788 89
all 7789
imp 7790 89
imp 6153 520
imp 7791 7792
imp 132 7793
all 7794
all 7795
all 7796
spec 1356 127 2099
spec 7797 112 7798
spec 7780 17 7799
spec 7744 5 7800
spec 7722 1 7801
mp 132 7802 2099
mp 1335 7803 2099
mp 1349 7804 2099
mp 520 7688 7805
imp 1431 220
mp 1366 7367 2099
spec 7366 17 7808
spec 7807 1 7809
mp 1349 7810 2099
mp 220 7128 7811
mp 4561 7812 2311
intro 7813
mp 192 7806 7814
intro 7815
intro 7816
intro 7817
intro 7818
gen 7819
gen 7820
gen 7821
gen 7822
gen 7823
mp 1375 7680 7824
intro 7825
imp 1148 220
all 7827
imp 1359 7828
all 7829
imp 1121 220
all 7831
ind 1359
imp 1859 348
spec 1123 5 2099
spec 7834 1 7835
mp 1121 7836 2099
subst 1726 1 51 7837 2310
spec 92 51 2099
subst 220 51 1 7838 7839
intro 7840
gen 7841
mp 7832 7833 7842
imp 2623 448
all 7844
all 7845
imp 7846 2642
imp 7847 89
imp 7848 89
imp 407 7849
imp 7850 89
imp 7851 89
all 7852
imp 7853 89
imp 7854 89
all 7855
imp 7856 89
= 5 3557
imp 7858 89
imp 3191 7859
imp 7860 89
imp 7861 89
all 7862
imp 7863 89
imp 7857 7864
imp 1035 1240
all 7866
all 7867
imp 7868 1137
imp 7869 89
imp 7870 89
imp 407 7871
imp 7872 89
imp 7873 89
all 7874
imp 7875 89
imp 7876 89
all 7877
imp 7878 89
= 5 7414
imp 7880 89
imp 3232 7881
imp 7882 89
imp 7883 89
all 7884
imp 7885 89
imp 7879 7886
all 7887
spec 1193 17 2099
spec 7888 5 7889
spec 7865 1 7890
mp 1148 7891 2099
mp 1184 2099 2099
intro 7893
intro 7894
mp 1186 2099 7895
intro 7896
dne 7897
subst 1500 5 1183 7898 2236
spec 572 1 2099
spec 571 112 7900
imp 3191 220
spec 7902 1 2099
mp 1182 2099 2099
intro 7904
intro 7905
mp 1186 2099 7906
intro 7907
dne 7908
mp 1182 7903 7909
mp 220 7901 7910
mp 665 7911 2099
subst 220 1183 5 7899 7912
mp 385 2099 7913
intro 7914
gen 7915
mp 1189 7892 7916
intro 7917
dne 7918
intro 7919
gen 7920
intro 7921
gen 7922
mp 7830 7843 7923
intro 7924
gen 7925
mp 1362 7826 7926
intro 7927
imp 3019 89
all 7929
imp 5749 89
all 7931
imp 7932 89
spec 1077 232 2099
spec 7933 1 7934
= 3556 112
imp 7936 89
all 7937
imp 7938 89
= 6846 5
imp 7940 89
all 7941
imp 7942 89
imp 5586 7708
imp 7944 89
imp 7945 89
imp 407 7946
imp 7947 89
imp 7948 89
all 7949
imp 7950 89
imp 7951 89
all 7952
imp 7953 89
* 408 112
s 7955
+ 7956 1
= 7957 3990
imp 7958 89
all 7959
imp 7960 89
+ 3995 7955
= 17 7962
imp 7963 89
all 7964
imp 7965 89
imp 7966 89
imp 7961 7967
imp 7968 89
imp 7969 89
imp 5586 7970
imp 7971 89
imp 7972 89
imp 407 7973
imp 7974 89
imp 7975 89
all 7976
imp 7977 89
imp 7978 89
all 7979
imp 7980 89
* 811 127
s 7982
+ 7983 1
= 7984 4060
imp 7985 89
all 7986
imp 7987 89
+ 4065 7982
= 17 7989
imp 7990 89
all 7991
imp 7992 89
imp 7993 89
imp 7988 7994
imp 7995 89
imp 7996 89
imp 5631 7997
imp 7998 89
imp 7999 89
imp 407 8000
imp 8001 89
imp 8002 89
all 8003
imp 8004 89
imp 8005 89
all 8006
imp 8007 89
= 269 1
imp 5642 8009
imp 8008 8010
imp 4304 5700
all 8012
all 8013
imp 8014 7764
imp 8015 89
imp 8016 89
imp 407 8017
imp 8018 89
imp 8019 89
all 8020
imp 8021 89
imp 8022 89
all 8023
imp 8024 89
imp 8014 5210
imp 8026 89
imp 8027 89
imp 407 8028
imp 8029 89
imp 8030 89
all 8031
imp 8032 89
imp 8033 89
all 8034
imp 8035 89
imp 8036 104
imp 8025 8037
all 8038
imp 6177 1207
imp 8040 89
imp 8041 89
imp 407 8042
imp 8043 89
imp 8044 89
all 8045
imp 8046 89
imp 8047 89
all 8048
imp 8049 89
imp 6188 104
imp 8050 8051
all 8052
all 8053
spec 1223 408 2099
spec 8054 127 8055
spec 8039 299 8056
spec 8011 17 8057
imp 804 3046
all 8059
all 8060
= 7984 5892
imp 8062 89
all 8063
imp 8064 89
+ 5897 7982
= 17 8066
imp 8067 89
all 8068
imp 8069 89
imp 8070 89
imp 8065 8071
imp 8072 89
imp 8073 89
imp 8061 8074
imp 8075 89
imp 8076 89
imp 407 8077
imp 8078 89
imp 8079 89
all 8080
imp 8081 89
imp 8082 89
all 8083
imp 8084 89
+ 2800 811
= 169 8086
imp 8087 89
all 8088
imp 8089 89
imp 8090 3046
all 8091
all 8092
* 811 112
s 8094
+ 8095 1
+ 970 232
s 8097
* 8098 5
s 8099
= 8096 8100
imp 8101 89
all 8102
imp 8103 89
* 1 8100
+ 8105 8094
= 17 8106
imp 8107 89
all 8108
imp 8109 89
imp 8110 89
imp 8104 8111
imp 8112 89
imp 8113 89
imp 8093 8114
imp 8115 89
imp 8116 89
imp 407 8117
imp 8118 89
imp 8119 89
all 8120
imp 8121 89
imp 8122 89
all 8123
imp 8124 89
imp 3060 8125
+ 3030 408
= 169 8127
imp 8128 89
all 8129
imp 8130 89
imp 8131 5700
all 8132
all 8133
s 4742
+ 8135 1
+ 1388 127
s 8137
* 8138 5
s 8139
= 8136 8140
imp 8141 89
all 8142
imp 8143 89
* 1 8140
+ 8145 4742
= 17 8146
imp 8147 89
all 8148
imp 8149 89
imp 8150 89
imp 8144 8151
imp 8152 89
imp 8153 89
imp 8134 8154
imp 8155 89
imp 8156 89
imp 407 8157
imp 8158 89
imp 8159 89
all 8160
imp 8161 89
imp 8162 89
all 8163
imp 8164 89
imp 5832 8165
all 8166
= 3784 4060
imp 8168 89
all 8169
imp 8170 89
+ 4065 408
= 17 8172
imp 8173 89
all 8174
imp 8175 89
imp 8176 89
imp 8171 8177
imp 8178 89
imp 8179 89
imp 7729 8180
imp 8181 89
imp 8182 89
imp 407 8183
imp 8184 89
imp 8185 89
all 8186
imp 8187 89
imp 8188 89
all 8189
imp 8190 89
imp 7751 5210
imp 8192 89
imp 8193 89
imp 407 8194
imp 8195 89
imp 8196 89
all 8197
imp 8198 89
imp 8199 89
all 8200
imp 8201 89
imp 412 5783
all 8203
all 8204
imp 8205 466
imp 8206 89
imp 8207 89
imp 407 8208
imp 8209 89
imp 8210 89
all 8211
imp 8212 89
imp 8213 89
all 8214
imp 8215 89
+ 5684 408
= 169 8217
imp 8218 89
all 8219
imp 8220 89
imp 8221 5783
all 8222
all 8223
+ 2800 127
s 8225
* 8226 5
s 8227
= 1265 8228
imp 8229 89
all 8230
imp 8231 89
* 1 8228
+ 8233 1263
= 17 8234
imp 8235 89
all 8236
imp 8237 89
imp 8238 89
imp 8232 8239
imp 8240 89
imp 8241 89
imp 8224 8242
imp 8243 89
imp 8244 89
imp 407 8245
imp 8246 89
imp 8247 89
all 8248
imp 8249 89
imp 8250 89
all 8251
imp 8252 89
imp 8216 8253
all 8254
all 8255
imp 8202 8256
v n15
* 5 8258
s 8259
+ 8260 1
= 8261 434
imp 8262 89
all 8263
imp 8264 89
+ 439 8259
= 127 8266
imp 8267 89
all 8268
imp 8269 89
imp 8270 89
imp 8265 8271
imp 8272 89
imp 427 8273
imp 412 8274
all 8275
all 8276
imp 8277 466
imp 8278 89
imp 8279 89
imp 407 8280
imp 8281 89
imp 8282 89
all 8283
imp 8284 89
imp 8285 89
all 8286
imp 8287 89
imp 1259 8274
all 8289
all 8290
imp 8291 1283
imp 8292 89
imp 8293 89
imp 407 8294
imp 8295 89
imp 8296 89
all 8297
imp 8298 89
imp 8299 89
all 8300
imp 8301 89
imp 8288 8302
all 8303
all 8304
imp 5832 8305
all 8306
spec 1300 408 2099
spec 8307 232 8308
spec 8257 112 8309
mp 8191 8310 2099
spec 8167 5 8311
spec 8126 1 8312
mp 3019 8313 2099
subst 8085 772 127 2099 8314
mp 7981 8058 8315
mp 7954 8316 2099
= 299 299
= 3556 269
imp 8319 89
spec 8320 1 2099
refl 299
law 8322
mp 8318 8321 8323
intro 8324
subst 7943 299 17 8317 8325
mp 7939 2099 8326
intro 8327
gen 8328
mp 7930 7935 8329
intro 8330
dne 8331
mp 577 2099 8332
intro 8333
gen 8334
mp 131 2099 8335
intro 8336
dne 8337
intro 8338
intro 8339
intro 8340
gen 8341
gen 8342
gen 8343
gen 8344
gen 8345
mp 1357 7928 8346
intro 8347
+ 428 1031
= 169 8349
imp 8350 89
all 8351
imp 8352 89
imp 8353 1240
all 8354
all 8355
+ 408 230
s 8357
* 8358 5
s 8359
= 1265 8360
imp 8361 89
all 8362
imp 8363 89
* 1 8360
+ 8365 1263
= 17 8366
imp 8367 89
all 8368
imp 8369 89
imp 8370 89
imp 8364 8371
imp 8372 89
imp 8373 89
imp 8356 8374
imp 8375 89
imp 8376 89
imp 407 8377
imp 8378 89
imp 8379 89
all 8380
imp 8381 89
imp 8382 89
all 8383
imp 8384 89
imp 7879 8385
all 8386
imp 1296 8387
all 8388
+ 811 0
= 169 8390
imp 8391 89
all 8392
imp 8393 89
imp 8394 448
all 8395
all 8396
s 259
+ 8398 1
+ 232 0
s 8400
* 8401 5
s 8402
= 8399 8403
imp 8404 89
all 8405
imp 8406 89
* 1 8403
+ 8408 259
= 17 8409
imp 8410 89
all 8411
imp 8412 89
imp 8413 89
imp 8407 8414
imp 8415 89
imp 8416 89
imp 8397 8417
imp 8418 89
imp 8419 89
imp 407 8420
imp 8421 89
imp 8422 89
all 8423
imp 8424 89
imp 8425 89
all 8426
imp 8427 89
imp 2295 8428
all 8429
ind 1296
+ 428 0
= 169 8432
imp 8433 89
all 8434
imp 8435 89
imp 8436 1240
all 8437
all 8438
+ 408 0
s 8440
* 8441 5
s 8442
= 254 8443
imp 8444 89
all 8445
imp 8446 89
* 1 8443
+ 8448 112
= 17 8449
imp 8450 89
all 8451
imp 8452 89
imp 8453 89
imp 8447 8454
imp 8455 89
imp 8456 89
imp 8439 8457
imp 8458 89
imp 8459 89
imp 407 8460
imp 8461 89
imp 8462 89
all 8463
imp 8464 89
imp 8465 89
all 8466
imp 8467 89
= 1 69
= 70 17
imp 5871 348
spec 1123 112 2099
spec 8471 1 8472
mp 2295 8473 2099
subst 1726 1 51 8474 2310
spec 53 5 2099
subst 8470 51 1 8475 8476
refl 59
law 8478
subst 8469 59 5 8477 8479
imp 804 1240
all 8481
all 8482
= 1436 5892
imp 8484 89
all 8485
imp 8486 89
+ 5897 232
= 17 8488
imp 8489 89
all 8490
imp 8491 89
imp 8492 89
imp 8487 8493
imp 8494 89
imp 8495 89
imp 8483 8496
imp 8497 89
imp 8498 89
imp 407 8499
imp 8500 89
imp 8501 89
all 8502
imp 8503 89
imp 8504 89
all 8505
imp 8506 89
= 1 3740
add0 17
law 8509
refl 6636
law 8511
subst 8508 6636 17 8510 8512
subst 8507 17 6636 8513 2099
subst 8468 5 59 8480 8514
intro 8515
gen 8516
mp 8430 8431 8517
imp 2623 1404
all 8519
all 8520
imp 8521 2642
imp 8522 89
imp 8523 89
imp 407 8524
imp 8525 89
imp 8526 89
all 8527
imp 8528 89
imp 8529 89
all 8530
imp 8531 89
* 1 408
= 5 8533
imp 8534 89
imp 7482 8535
imp 8536 89
imp 8537 89
all 8538
imp 8539 89
imp 8532 8540
imp 1035 2816
all 8542
all 8543
imp 8544 1137
imp 8545 89
imp 8546 89
imp 407 8547
imp 8548 89
imp 8549 89
all 8550
imp 8551 89
imp 8552 89
all 8553
imp 8554 89
* 1 811
= 5 8556
imp 8557 89
imp 3060 8558
imp 8559 89
imp 8560 89
all 8561
imp 8562 89
imp 8555 8563
all 8564
spec 1193 127 2099
spec 8565 5 8566
spec 8541 1 8567
mp 7879 8568 2099
+ 970 2619
= 169 8570
imp 8571 89
all 8572
imp 8573 89
imp 8574 1404
all 8575
all 8576
+ 811 233
s 8578
* 8579 5
s 8580
= 3498 8581
imp 8582 89
all 8583
imp 8584 89
* 1 8581
+ 8586 3496
= 17 8587
imp 8588 89
all 8589
imp 8590 89
imp 8591 89
imp 8585 8592
imp 8593 89
imp 8594 89
imp 8577 8595
imp 8596 89
imp 8597 89
imp 407 8598
imp 8599 89
imp 8600 89
all 8601
imp 8602 89
imp 8603 89
all 8604
imp 8605 89
+ 1388 2670
= 169 8607
imp 8608 89
all 8609
imp 8610 89
imp 8611 2816
all 8612
all 8613
s 8349
* 8615 5
s 8616
= 254 8617
imp 8618 89
all 8619
imp 8620 89
* 1 8617
+ 8622 112
= 17 8623
imp 8624 89
all 8625
imp 8626 89
imp 8627 89
imp 8621 8628
imp 8629 89
imp 8630 89
imp 8614 8631
imp 8632 89
imp 8633 89
imp 407 8634
imp 8635 89
imp 8636 89
all 8637
imp 8638 89
imp 8639 89
all 8640
imp 8641 89
* 299 232
* 269 408
= 8644 1
* 112 7414
* 127 1079
= 8647 3556
subst 1500 5 7414 2099 2236
refl 8646
law 8650
subst 8648 7414 5 8649 8651
* 1 1039
= 1 8647
= 8647 1
* 1183 232
* 482 1
* 5 3556
= 8657 8658
spec 86 1 2099
spec 85 112 8660
spec 8659 232 8661
= 8644 8533
spec 3558 1 3559
refl 8643
law 8665
subst 8663 299 1183 8664 8666
= 1 8644
* 269 1
* 127 59
= 8669 8670
* 3425 1
* 232 59
= 8672 8673
all 8674
spec 86 112 2099
spec 8675 1 8676
spec 8671 232 8677
subst 8668 8643 8646 8678 8666
subst 8655 8643 8656 8667 8679
subst 8655 8656 8653 8662 8680
subst 8654 8646 8653 8681 8651
subst 8645 8656 8653 8662 8667
subst 8645 8653 8646 8682 8683
subst 8645 8646 148 8652 8684
imp 804 2816
all 8686
all 8687
* 7982 970
s 8689
+ 8690 1
= 8691 5892
imp 8692 89
all 8693
imp 8694 89
+ 5897 8689
= 17 8696
imp 8697 89
all 8698
imp 8699 89
imp 8700 89
imp 8695 8701
imp 8702 89
imp 8703 89
imp 8688 8704
imp 8705 89
imp 8706 89
imp 407 8707
imp 8708 89
imp 8709 89
all 8710
imp 8711 89
imp 8712 89
all 8713
imp 8714 89
+ 127 168
= 6697 1
+ 17 127
+ 51 8718
+ 232 253
= 1 8720
= 8720 1
+ 127 6604
+ 232 3697
= 8724 1
+ 51 133
+ 51 6696
= 8727 216
= 1380 4535
spec 15 127 2099
spec 8729 17 8730
refl 8726
law 8732
subst 8728 133 8718 8731 8733
+ 232 216
+ 51 1380
= 8735 8736
+ 408 8
+ 5 2794
= 8738 8739
all 8740
spec 34 127 2099
spec 8741 51 8742
spec 8737 17 8743
subst 8725 8726 8719 8734 8744
= 8720 1380
= 253 1
spec 6609 51 6610
= 1 3732
= 3732 1
= 3741 193
refl 6637
law 8752
subst 8751 6636 17 8510 8753
addS 17 0
law 8755
subst 8750 6637 168 8754 8756
refl 6633
law 8758
subst 8749 6633 168 8757 8759
subst 8747 6633 6604 8748 8760
refl 8716
law 8762
subst 8746 168 6604 8761 8763
subst 8722 8723 8719 8745 8764
subst 8721 8716 8719 8765 8763
+ 8718 51
+ 112 232
+ 8768 51
= 8769 1
+ 17 3699
+ 112 216
+ 51 113
= 8772 8773
+ 127 8
+ 5 128
= 8775 8776
all 8777
spec 34 17 2099
spec 8778 51 8779
spec 8774 127 8780
+ 17 3737
+ 232 51
+ 112 8783
= 8784 113
spec 8729 51 8730
refl 8782
law 8787
subst 8785 3737 3699 8786 8788
+ 8768 1
+ 112 1380
= 8790 8791
+ 6570 1
= 8793 8775
all 8794
spec 23 17 2099
spec 8795 127 8796
spec 8792 51 8797
subst 8770 8782 8771 8789 8798
subst 8770 8771 8719 8781 8799
s 8718
= 1 8769
+ 8718 0
s 8803
+ 8768 0
s 8805
= 8806 193
add0 8718
law 8808
refl 8804
law 8810
subst 8807 8803 8718 8809 8811
addS 8718 0
law 8813
subst 8770 8804 8801 8812 8814
refl 8767
law 8816
subst 8802 8767 8801 8815 8817
= 6697 193
refl 1563
law 8820
subst 8819 133 8718 8731 8821
subst 8717 8801 8767 8818 8822
subst 8717 8767 8719 8800 8823
subst 8717 8719 8716 8766 8824
+ 970 811
= 169 8826
imp 8827 89
all 8828
imp 8829 89
imp 8830 1404
all 8831
all 8832
+ 811 232
s 8834
* 8835 5
s 8836
= 7957 8837
imp 8838 89
all 8839
imp 8840 89
* 1 8837
+ 8842 7955
= 17 8843
imp 8844 89
all 8845
imp 8846 89
imp 8847 89
imp 8841 8848
imp 8849 89
imp 8850 89
imp 8833 8851
imp 8852 89
imp 8853 89
imp 407 8854
imp 8855 89
imp 8856 89
all 8857
imp 8858 89
imp 8859 89
all 8860
imp 8861 89
+ 1388 428
= 169 8863
imp 8864 89
all 8865
imp 8866 89
imp 8867 2816
all 8868
all 8869
s 1255
* 8871 5
s 8872
= 254 8873
imp 8874 89
all 8875
imp 8876 89
* 1 8873
+ 8878 112
= 17 8879
imp 8880 89
all 8881
imp 8882 89
imp 8883 89
imp 8877 8884
imp 8885 89
imp 8886 89
imp 8870 8887
imp 8888 89
imp 8889 89
imp 407 8890
imp 8891 89
imp 8892 89
all 8893
imp 8894 89
imp 8895 89
all 8896
imp 8897 89
s 8863
= 169 8899
imp 8900 89
all 8901
imp 8902 89
imp 8903 2816
all 8904
all 8905
s 8871
* 8907 5
s 8908
= 7588 8909
imp 8910 89
all 8911
imp 8912 89
* 1 8909
+ 8914 7586
= 17 8915
imp 8916 89
all 8917
imp 8918 89
imp 8919 89
imp 8913 8920
imp 8921 89
imp 8922 89
imp 8906 8923
imp 8924 89
imp 8925 89
imp 407 8926
imp 8927 89
imp 8928 89
all 8929
imp 8930 89
imp 8931 89
all 8932
imp 8933 89
imp 8898 8934
spec 7645 133 7646
spec 8935 299 8936
= 8096 8873
imp 8938 89
all 8939
imp 8940 89
+ 8878 8094
= 17 8942
imp 8943 89
all 8944
imp 8945 89
imp 8946 89
imp 8941 8947
imp 8948 89
imp 8949 89
imp 8870 8950
imp 8951 89
imp 8952 89
imp 407 8953
imp 8954 89
imp 8955 89
all 8956
imp 8957 89
imp 8958 89
all 8959
imp 8960 89
imp 7482 8961
spec 8962 1 2099
mp 3232 8963 2099
mp 8862 8937 8964
subst 8715 1563 8716 8825 8965
subst 8642 8643 148 8685 8966
intro 8967
mp 7880 2099 2099
intro 8969
intro 8970
mp 7882 2099 8971
intro 8972
dne 8973
mp 7880 8968 8974
intro 8975
mp 3232 2099 2099
intro 8977
intro 8978
mp 7882 2099 8979
intro 8980
dne 8981
mp 3232 8976 8982
intro 8983
mp 7883 8984 2099
mp 8606 2099 8985
intro 8986
gen 8987
mp 7885 8569 8988
intro 8989
dne 8990
intro 8991
gen 8992
intro 8993
gen 8994
mp 8389 8518 8995
intro 8996
gen 8997
gen 8998
gen 8999
mp 1301 8348 9000
intro 9001
= 231 2628
imp 9003 89
all 9004
imp 9005 89
+ 2633 127
= 17 9007
imp 9008 89
all 9009
imp 9010 89
imp 9011 89
imp 9006 9012
imp 9013 89
imp 9014 89
imp 7846 9015
imp 9016 89
imp 9017 89
imp 407 9018
imp 9019 89
imp 9020 89
all 9021
imp 9022 89
imp 9023 89
all 9024
imp 9025 89
imp 7857 104
imp 9026 9027
all 9028
all 9029
imp 1222 9030
all 9031
= 231 394
imp 9033 89
all 9034
imp 9035 89
+ 399 127
= 17 9037
imp 9038 89
all 9039
imp 9040 89
imp 9041 89
imp 9036 9042
imp 9043 89
imp 9044 89
imp 1848 9045
imp 9046 89
imp 9047 89
imp 407 9048
imp 9049 89
imp 9050 89
all 9051
imp 9052 89
imp 9053 89
all 9054
imp 9055 89
imp 1859 104
imp 9056 9057
all 9058
all 9059
ind 1222
imp 2295 348
spec 1123 17 2099
spec 9062 1 9063
mp 1859 9064 2099
subst 1726 1 51 9065 2310
spec 9062 5 9063
mp 9056 9067 2099
subst 276 51 1 9066 9068
intro 9069
intro 9070
gen 9071
gen 9072
mp 9060 9061 9073
= 17 3557
imp 9075 89
imp 3191 9076
imp 9077 89
imp 9078 89
all 9079
imp 2674 1240
all 9081
all 9082
imp 9083 2694
imp 9084 89
imp 9085 89
imp 407 9086
imp 9087 89
imp 9088 89
all 9089
imp 9090 89
imp 9091 89
all 9092
imp 9093 89
imp 7695 4004
imp 9095 89
imp 9096 89
imp 407 9097
imp 9098 89
imp 9099 89
all 9100
imp 9101 89
imp 9102 89
all 9103
imp 9104 89
imp 9105 7881
imp 9106 89
imp 9107 89
all 9108
imp 9109 89
imp 9094 9110
imp 2889 1137
imp 9112 89
imp 9113 89
imp 407 9114
imp 9115 89
imp 9116 89
all 9117
imp 9118 89
imp 9119 89
all 9120
imp 9121 89
imp 2830 8535
imp 9123 89
imp 9124 89
all 9125
imp 9126 89
imp 9122 9127
all 9128
spec 1193 112 2099
spec 9129 17 9130
spec 9111 5 9131
mp 9026 9132 2099
= 17 7414
imp 9134 89
imp 9105 9135
imp 9136 89
imp 9137 89
all 9138
= 231 2680
imp 9140 89
all 9141
imp 9142 89
+ 2685 127
= 17 9144
imp 9145 89
all 9146
imp 9147 89
imp 9148 89
imp 9143 9149
imp 9150 89
imp 9151 89
imp 9083 9152
imp 9153 89
imp 9154 89
imp 407 9155
imp 9156 89
imp 9157 89
all 9158
imp 9159 89
imp 9160 89
all 9161
imp 9162 89
imp 5160 1404
all 9164
all 9165
imp 9166 5180
imp 9167 89
imp 9168 89
imp 407 9169
imp 9170 89
imp 9171 89
all 9172
imp 9173 89
imp 9174 89
all 9175
imp 9176 89
imp 7729 4074
imp 9178 89
imp 9179 89
imp 407 9180
imp 9181 89
imp 9182 89
all 9183
imp 9184 89
imp 9185 89
all 9186
imp 9187 89
imp 9188 8535
imp 9189 89
imp 9190 89
all 9191
imp 9192 89
imp 9177 9193
spec 8565 112 8566
spec 9194 5 9195
mp 9163 9196 2099
* 17 408
= 9198 1
mp 9134 2099 2099
intro 9200
intro 9201
mp 9136 2099 9202
intro 9203
dne 9204
subst 312 17 7414 9205 4585
= 9198 8533
imp 7695 6088
imp 9208 89
imp 9209 89
imp 407 9210
imp 9211 89
imp 9212 89
all 9213
imp 9214 89
imp 9215 89
all 9216
imp 9217 89
= 1436 4060
imp 9219 89
all 9220
imp 9221 89
+ 4065 232
= 17 9223
imp 9224 89
all 9225
imp 9226 89
imp 9227 89
imp 9222 9228
imp 9229 89
imp 9230 89
imp 7729 9231
imp 9232 89
imp 9233 89
imp 407 9234
imp 9235 89
imp 9236 89
all 9237
imp 9238 89
imp 9239 89
all 9240
imp 9241 89
imp 9188 276
imp 9242 9243
imp 8202 104
imp 7775 9245
all 9246
spec 9247 5 2099
spec 9244 1 9248
= 112 529
imp 9250 89
imp 9218 9251
mp 9218 2099 2099
intro 9253
intro 9254
mp 9252 2099 9255
intro 9256
dne 9257
mp 9218 9249 9258
mp 9105 2099 2099
intro 9260
intro 9261
mp 9136 2099 9262
intro 9263
dne 9264
mp 9105 9259 9265
refl 529
law 9267
subst 9207 5 1 9266 9268
subst 9199 7414 17 9206 9269
mp 9250 2099 2099
intro 9271
intro 9272
mp 9252 2099 9273
intro 9274
dne 9275
subst 6495 529 17 9270 9276
mp 4658 2099 9277
intro 9278
gen 9279
mp 9139 9197 9280
intro 9281
dne 9282
mp 37 2099 9283
intro 9284
gen 9285
mp 9080 9133 9286
intro 9287
dne 9288
intro 9289
intro 9290
gen 9291
gen 9292
intro 9293
gen 9294
mp 9032 9074 9295
gen 9296
mp 1224 9002 9297
intro 9298
imp 9080 89
= 112 7414
imp 9301 89
imp 9105 9302
imp 9303 89
imp 9304 89
all 9305
imp 9306 89
* 233 17
s 9308
= 7 9309
imp 9310 89
all 9311
imp 9312 89
* 1 9309
+ 9314 5
= 112 9315
imp 9316 89
all 9317
imp 9318 89
imp 9319 89
imp 9313 9320
imp 9321 89
imp 9322 89
all 9323
= 232 420
imp 9325 89
all 9326
imp 9327 89
imp 9328 89
imp 418 9329
imp 9330 89
imp 9331 89
all 9332
imp 9333 89
all 9334
spec 643 5 2099
spec 9335 1 9336
spec 641 112 9337
= 127 8533
imp 9339 89
imp 9188 9340
imp 9341 89
imp 9342 89
all 9343
imp 9344 89
spec 9343 1 2099
= 127 400
imp 9347 89
all 9348
imp 9349 89
imp 9350 89
imp 398 9351
imp 9352 89
= 408 420
imp 9354 89
all 9355
imp 9356 89
imp 9357 89
imp 418 9358
imp 9359 89
= 408 1232
imp 9361 89
all 9362
imp 9363 89
imp 9364 89
imp 1231 9365
imp 9366 89
imp 9360 9367
imp 1305 9368
all 9369
all 9370
= 169 1310
imp 9372 89
all 9373
imp 9374 89
+ 1315 17
= 127 9376
imp 9377 89
all 9378
imp 9379 89
imp 9380 89
imp 9375 9381
imp 9382 89
imp 9383 89
imp 9371 9384
imp 9385 89
imp 9386 89
imp 9353 9387
imp 9388 89
imp 9389 89
all 9390
imp 9391 89
spec 9103 17 2099
= 377 3322
imp 9394 89
all 9395
imp 9396 89
* 1 3322
+ 9398 51
= 112 9399
imp 9400 89
all 9401
imp 9402 89
imp 9403 89
imp 9397 9404
imp 9405 89
* 432 127
s 9407
= 431 9408
imp 9409 89
all 9410
imp 9411 89
* 1 9408
+ 9413 429
= 232 9414
imp 9415 89
all 9416
imp 9417 89
imp 9418 89
imp 9412 9419
imp 9420 89
imp 990 9421
imp 1152 9422
all 9423
all 9424
imp 9425 9323
imp 9426 89
imp 9427 89
imp 9406 9428
imp 9429 89
spec 9390 5 2099
mp 9406 2099 2099
= 254 2670
imp 9433 89
all 9434
imp 9435 89
= 7 685
imp 9437 89
all 9438
imp 9439 89
* 1 685
+ 9441 5
= 408 9442
imp 9443 89
all 9444
imp 9445 89
imp 9446 89
imp 9440 9447
imp 9448 89
* 1979 232
s 9450
= 1227 9451
imp 9452 89
all 9453
imp 9454 89
* 1 9451
+ 9456 1225
= 408 9457
imp 9458 89
all 9459
imp 9460 89
imp 9461 89
imp 9455 9462
imp 9463 89
imp 9449 9464
imp 9436 9465
* 432 408
s 9467
= 1391 9468
imp 9469 89
all 9470
imp 9471 89
* 1 9468
+ 9473 1389
= 811 9474
imp 9475 89
all 9476
imp 9477 89
imp 9478 89
imp 9472 9479
imp 9480 89
imp 820 9481
imp 5160 9482
all 9483
spec 9484 5 2099
spec 9466 1 9485
= 3024 2619
imp 9487 89
all 9488
imp 9489 89
= 5678 5
imp 9491 89
all 9492
imp 9493 89
imp 9494 1800
imp 4714 9495
= 231 17
imp 9497 89
all 9498
imp 9499 89
imp 108 1465
imp 9500 9501
all 9502
spec 125 6 2099
spec 9503 408 9504
spec 9496 1031 9505
mp 1152 9506 2099
spec 102 408 2099
mp 9490 9507 9508
mp 2623 9486 9509
mp 990 9510 2099
intro 9511
intro 9512
gen 9513
gen 9514
mp 9425 2099 9515
mp 9322 9516 2099
intro 9517
mp 9427 9432 9518
intro 9519
mp 9430 9431 9520
intro 9521
mp 9392 9393 9522
intro 9523
mp 9105 2099 9524
* 2586 17
s 9526
= 1081 9527
imp 9528 89
all 9529
imp 9530 89
* 1 9527
+ 9532 1079
= 112 9533
imp 9534 89
all 9535
imp 9536 89
imp 9537 89
imp 9531 9538
imp 9539 89
= 231 9527
imp 9541 89
all 9542
imp 9543 89
+ 9532 127
= 112 9545
imp 9546 89
all 9547
imp 9548 89
imp 9549 89
imp 9544 9550
imp 9551 89
* 2678 112
s 9553
= 1436 9554
imp 9555 89
all 9556
imp 9557 89
* 1 9554
+ 9559 232
= 127 9560
imp 9561 89
all 9562
imp 9563 89
imp 9564 89
imp 9558 9565
imp 9566 89
= 7 9554
imp 9568 89
all 9569
imp 9570 89
+ 9559 5
= 127 9572
imp 9573 89
all 9574
imp 9575 89
imp 9576 89
imp 9571 9577
imp 9578 89
imp 9579 6495
imp 9567 9580
* 5164 127
s 9582
= 169 9583
imp 9584 89
all 9585
imp 9586 89
* 1 9583
+ 9588 17
= 232 9589
imp 9590 89
all 9591
imp 9592 89
imp 9593 89
imp 9587 9594
imp 9595 89
= 7 9583
imp 9597 89
all 9598
imp 9599 89
+ 9588 5
= 232 9601
imp 9602 89
all 9603
imp 9604 89
imp 9605 89
imp 9600 9606
imp 9607 89
imp 9608 104
imp 9596 9609
all 9610
= 169 685
imp 9612 89
all 9613
imp 9614 89
+ 9441 17
= 408 9616
imp 9617 89
all 9618
imp 9619 89
imp 9620 89
imp 9615 9621
imp 9622 89
imp 9449 104
imp 9623 9624
all 9625
all 9626
= 811 759
imp 9628 89
all 9629
imp 9630 89
imp 9631 89
imp 757 9632
imp 9633 89
= 811 884
imp 9635 89
all 9636
imp 9637 89
imp 9638 89
imp 883 9639
imp 9640 89
imp 9641 104
imp 9634 9642
all 9643
all 9644
all 9645
spec 897 17 2099
spec 9646 5 9647
spec 9627 230 9648
spec 9611 112 9649
spec 9581 7414 9650
mp 9552 9651 2099
= 3784 1031
imp 9653 89
all 9654
imp 9655 89
* 1031 112
s 9657
= 7 9658
imp 9659 89
all 9660
imp 9661 89
* 1 9658
+ 9663 5
= 127 9664
imp 9665 89
all 9666
imp 9667 89
imp 9668 89
imp 9662 9669
imp 9670 89
= 1003 9554
imp 9672 89
all 9673
imp 9674 89
+ 9559 1001
= 127 9676
imp 9677 89
all 9678
imp 9679 89
imp 9680 89
imp 9675 9681
imp 9682 89
imp 9671 9683
imp 9656 9684
imp 2623 9422
all 9686
spec 9687 127 2099
spec 9685 1 9688
spec 92 230 2099
mp 5156 9689 9690
mp 9322 9691 2099
mp 9540 9652 9692
mp 9301 9525 9693
intro 9694
mp 9304 9346 9695
intro 9696
mp 9345 2099 9697
intro 9698
gen 9699
mp 9324 9338 9700
intro 9701
dne 9702
intro 9703
mp 1136 2099 2099
intro 9705
intro 9706
mp 1138 2099 9707
intro 9708
dne 9709
mp 1136 9704 9710
intro 9711
mp 1038 2099 2099
intro 9713
intro 9714
mp 1138 2099 9715
intro 9716
dne 9717
mp 1038 9712 9718
intro 9719
mp 1139 2099 2099
intro 9721
intro 9722
mp 1141 2099 9723
intro 9724
dne 9725
mp 1139 9720 9726
intro 9727
mp 407 2099 2099
intro 9729
intro 9730
mp 1141 2099 9731
intro 9732
dne 9733
mp 407 9728 9734
intro 9735
mp 1142 9736 2099
mp 9307 2099 9737
intro 9738
gen 9739
mp 1144 2099 9740
intro 9741
dne 9742
mp 9300 2099 9743
intro 9744
gen 9745
mp 1147 2099 9746
intro 9747
dne 9748
intro 9749
gen 9750
gen 9751
gen 9752
mp 1194 9299 9753
intro 9754
= 5 51
= 17 51
= 231 3322
imp 9758 89
all 9759
imp 9760 89
+ 9398 127
= 112 9762
imp 9763 89
all 9764
imp 9765 89
imp 9766 89
imp 9761 9767
imp 9768 89
= 7 3322
imp 9770 89
all 9771
imp 9772 89
+ 9398 5
= 112 9774
imp 9775 89
all 9776
imp 9777 89
imp 9778 89
imp 9773 9779
imp 9780 89
imp 9781 3853
imp 9769 9782
= 169 3402
imp 9784 89
all 9785
imp 9786 89
* 1 3402
+ 9788 17
= 127 9789
imp 9790 89
all 9791
imp 9792 89
imp 9793 89
imp 9787 9794
imp 9795 89
= 7 3402
imp 9797 89
all 9798
imp 9799 89
+ 9788 5
= 127 9801
imp 9802 89
all 9803
imp 9804 89
imp 9805 89
imp 9800 9806
imp 9807 89
imp 9808 104
imp 9796 9809
all 9810
= 408 759
imp 9812 89
all 9813
imp 9814 89
imp 9815 89
imp 757 9816
imp 9817 89
= 408 884
imp 9819 89
all 9820
imp 9821 89
imp 9822 89
imp 883 9823
imp 9824 89
imp 9825 104
imp 9818 9826
all 9827
all 9828
all 9829
spec 897 5 2099
spec 9830 1 9831
spec 895 0 9832
spec 9811 17 9833
spec 9783 51 9834
mp 1109 9835 2099
mp 407 9836 2099
intro 9837
mp 1109 2099 2099
intro 9839
intro 9840
mp 1111 2099 9841
intro 9842
dne 9843
mp 1109 9838 9844
intro 9845
mp 1097 2099 2099
intro 9847
intro 9848
mp 1111 2099 9849
intro 9850
dne 9851
mp 1097 9846 9852
intro 9853
mp 1112 2099 2099
intro 9855
intro 9856
mp 1114 2099 9857
intro 9858
dne 9859
mp 1112 9854 9860
intro 9861
mp 1114 2099 9731
intro 9863
dne 9864
mp 407 9862 9865
intro 9866
mp 1115 9867 2099
mp 9757 2099 9868
intro 9869
gen 9870
mp 1117 2099 9871
intro 9872
dne 9873
mp 9756 2099 9874
intro 9875
gen 9876
mp 1120 2099 9877
intro 9878
dne 9879
intro 9880
gen 9881
gen 9882
mp 1124 9755 9883
intro 9884
imp 1148 89
all 9886
imp 9887 89
imp 1076 9888
all 9889
imp 1121 89
all 9891
imp 9892 89
ind 1076
spec 9891 51 2099
spec 559 1 2099
mp 559 9895 9896
intro 9897
mp 9893 9894 9898
imp 7857 89
all 9900
imp 9901 89
spec 9900 3334 2099
= 2763 2628
imp 9904 89
all 9905
imp 9906 89
+ 2633 2761
= 17 9908
imp 9909 89
all 9910
imp 9911 89
imp 9912 89
imp 9907 9913
imp 9914 89
imp 9915 89
imp 7846 9916
imp 9917 89
imp 9918 89
imp 407 9919
imp 9920 89
imp 9921 89
all 9922
imp 9923 89
imp 9924 89
all 9925
imp 9926 89
imp 1182 9927
= 2861 1044
imp 9929 89
all 9930
imp 9931 89
+ 1049 2859
= 17 9933
imp 9934 89
all 9935
imp 9936 89
imp 9937 89
imp 9932 9938
imp 9939 89
imp 9940 89
imp 7868 9941
imp 9942 89
imp 9943 89
imp 407 9944
imp 9945 89
imp 9946 89
all 9947
imp 9948 89
imp 9949 89
all 9950
imp 9951 89
imp 1254 9952
all 9953
spec 1072 17 2099
spec 9954 5 9955
spec 9928 1 9956
mp 1030 9957 2099
mp 1069 9903 9958
intro 9959
mp 9902 2099 9960
intro 9961
gen 9962
mp 1075 2099 9963
intro 9964
dne 9965
intro 9966
gen 9967
mp 9890 9899 9968
gen 9969
mp 1078 9885 9970
intro 9971
* 127 408
s 9973
+ 9974 1
= 9975 2628
imp 9976 89
all 9977
imp 9978 89
+ 2633 9973
= 17 9980
imp 9981 89
all 9982
imp 9983 89
imp 9984 89
imp 9979 9985
imp 9986 89
imp 9987 89
imp 7846 9988
imp 9989 89
imp 9990 89
imp 407 9991
imp 9992 89
imp 9993 89
all 9994
imp 9995 89
imp 9996 89
all 9997
imp 9998 89
* 232 811
s 10000
+ 10001 1
= 10002 2680
imp 10003 89
all 10004
imp 10005 89
+ 2685 10000
= 17 10007
imp 10008 89
all 10009
imp 10010 89
imp 10011 89
imp 10006 10012
imp 10013 89
imp 10014 89
imp 9083 10015
imp 10016 89
imp 10017 89
imp 407 10018
imp 10019 89
imp 10020 89
all 10021
imp 10022 89
imp 10023 89
all 10024
imp 10025 89
= 7 682
imp 10027 89
all 10028
imp 10029 89
* 1 682
+ 10031 5
= 408 10032
imp 10033 89
all 10034
imp 10035 89
imp 10036 89
imp 10030 10037
imp 10038 89
imp 10039 427
imp 2674 10040
all 10041
all 10042
imp 10043 89
imp 10014 10044
imp 10045 89
imp 10046 89
all 10047
imp 10048 89
imp 10049 89
all 10050
imp 820 427
imp 5160 10052
all 10053
all 10054
imp 10055 89
imp 5179 10056
imp 10057 89
imp 10058 89
all 10059
imp 10060 89
imp 10061 89
all 10062
imp 10063 89
= 970 939
imp 10065 89
all 10066
imp 10067 89
imp 10068 89
imp 937 10069
imp 10070 89
imp 10071 427
imp 412 10072
all 10073
all 10074
imp 10075 89
imp 465 10076
imp 10077 89
imp 10078 89
all 10079
imp 10080 89
imp 10081 89
all 10082
imp 10083 89
all 10084
all 10085
spec 962 5 2099
spec 10086 1 10087
spec 960 253 10088
spec 10064 3549 10089
* 408 428
s 10091
+ 10092 1
= 10093 5166
imp 10094 89
all 10095
imp 10096 89
+ 5171 10091
= 17 10098
imp 10099 89
all 10100
imp 10101 89
imp 10102 89
imp 10097 10103
imp 10104 89
imp 10105 89
imp 9166 10106
imp 10107 89
imp 10108 89
imp 407 10109
imp 10110 89
imp 10111 89
all 10112
imp 10113 89
imp 10114 89
all 10115
imp 10116 89
imp 7491 2816
all 10118
all 10119
* 811 970
s 10121
+ 10122 1
= 10123 7497
imp 10124 89
all 10125
imp 10126 89
+ 7502 10121
= 17 10128
imp 10129 89
all 10130
imp 10131 89
imp 10132 89
imp 10127 10133
imp 10134 89
imp 10135 89
imp 10120 10136
imp 10137 89
imp 10138 89
imp 407 10139
imp 10140 89
imp 10141 89
all 10142
imp 10143 89
imp 10144 89
all 10145
imp 10146 89
= 112 400
imp 10148 89
all 10149
imp 10150 89
imp 10151 89
imp 398 10152
imp 10153 89
= 232 1396
imp 10155 89
all 10156
imp 10157 89
imp 10158 89
imp 1395 10159
imp 10160 89
imp 9331 10161
imp 5160 10162
all 10163
all 10164
= 112 10098
imp 10166 89
all 10167
imp 10168 89
imp 10169 89
imp 10097 10170
imp 10171 89
imp 10172 89
imp 10165 10173
imp 10174 89
imp 10175 89
imp 10154 10176
imp 10177 89
imp 10178 89
all 10179
imp 10180 89
spec 10145 5 2099
spec 10179 1 2099
= 377 3402
imp 10184 89
all 10185
imp 10186 89
+ 9788 51
= 127 10188
imp 10189 89
all 10190
imp 10191 89
imp 10192 89
imp 10187 10193
imp 10194 89
= 216 1031
imp 10196 89
all 10197
imp 10198 89
= 216 2619
imp 10200 89
all 10201
imp 10202 89
* 51 127
s 10204
= 7 10205
imp 10206 89
all 10207
imp 10208 89
* 1 10205
+ 10210 5
= 232 10211
imp 10212 89
all 10213
imp 10214 89
imp 10215 89
imp 10209 10216
imp 10217 89
imp 10218 9781
imp 10203 10219
spec 10042 0 2099
spec 10220 51 10221
spec 564 232 2099
mp 10199 10222 10223
mp 10195 10224 2099
mp 407 2099 10225
= 5 811
imp 10227 89
* 432 232
s 10229
= 1227 10230
imp 10231 89
all 10232
imp 10233 89
* 1 10230
+ 10235 1225
= 408 10236
imp 10237 89
all 10238
imp 10239 89
imp 10240 89
imp 10234 10241
imp 10242 89
+ 432 1
= 10244 2670
imp 10245 89
all 10246
imp 10247 89
= 1980 4308
imp 10249 89
all 10250
imp 10251 89
* 1979 408
s 10253
= 7 10254
imp 10255 89
all 10256
imp 10257 89
* 1 10254
+ 10259 5
= 811 10260
imp 10261 89
all 10262
imp 10263 89
imp 10264 89
imp 10258 10265
imp 10266 89
* 1979 127
s 10268
= 7 10269
imp 10270 89
all 10271
imp 10272 89
* 1 10269
+ 10274 5
= 232 10275
imp 10276 89
all 10277
imp 10278 89
imp 10279 89
imp 10273 10280
imp 10281 89
imp 10267 10282
imp 10252 10283
* 1 428
imp 946 10039
imp 7491 10286
all 10287
spec 10288 6 2099
spec 10284 10285 10289
= 1980 6
imp 10291 89
all 10292
imp 10293 89
imp 1800 10294
spec 175 6 2099
spec 10295 811 10296
mp 1305 10297 2099
mp 10248 10290 10298
* 253 408
s 10300
= 7 10301
imp 10302 89
all 10303
imp 10304 89
* 1 10301
+ 10306 5
= 811 10307
imp 10308 89
all 10309
imp 10310 89
imp 10311 89
imp 10305 10312
imp 10313 89
= 1391 10254
imp 10315 89
all 10316
imp 10317 89
+ 10259 1389
= 811 10319
imp 10320 89
all 10321
imp 10322 89
imp 10323 89
imp 10318 10324
imp 10325 89
imp 10314 10326
imp 4741 10327
* 432 811
s 10329
= 2803 10330
imp 10331 89
all 10332
imp 10333 89
* 1 10330
+ 10335 2801
= 428 10336
imp 10337 89
all 10338
imp 10339 89
imp 10340 89
imp 10334 10341
imp 10342 89
imp 946 10343
imp 4055 10344
all 10345
spec 10346 5 2099
spec 10328 1 10347
mp 1305 10348 2099
all 10288
imp 7543 980
all 10351
all 10352
= 254 4308
imp 10354 89
all 10355
imp 10356 89
imp 891 10314
imp 10357 10358
imp 10353 10359
s 3030
= 169 10361
imp 10362 89
all 10363
imp 10364 89
* 168 970
s 10366
= 7 10367
imp 10368 89
all 10369
imp 10370 89
* 1 10367
+ 10372 5
= 1388 10373
imp 10374 89
all 10375
imp 10376 89
imp 10377 89
imp 10371 10378
imp 10379 89
imp 10380 946
imp 10365 10381
all 10382
all 10383
imp 10039 946
imp 7491 10385
imp 10384 10386
all 10387
* 168 1388
s 10389
= 7 10390
imp 10391 89
all 10392
imp 10393 89
* 1 10390
+ 10395 5
= 2800 10396
imp 10397 89
all 10398
imp 10399 89
imp 10400 89
imp 10394 10401
imp 10402 89
imp 10403 979
imp 804 10404
all 10405
all 10406
imp 820 979
imp 298 10408
imp 10407 10409
all 10410
all 10411
* 168 2800
s 10413
= 7 10414
imp 10415 89
all 10416
imp 10417 89
* 1 10414
+ 10419 5
= 3030 10420
imp 10421 89
all 10422
imp 10423 89
imp 10424 89
imp 10418 10425
imp 10426 89
= 1388 813
imp 10428 89
all 10429
imp 10430 89
imp 10431 89
imp 810 10432
imp 10433 89
imp 10427 10434
imp 804 10435
all 10436
all 10437
= 428 910
imp 10439 89
all 10440
imp 10441 89
imp 10442 89
imp 908 10443
imp 10444 89
imp 10445 10380
imp 298 10446
imp 10438 10447
all 10448
all 10449
all 10450
* 168 3030
s 10452
= 7 10453
imp 10454 89
all 10455
imp 10456 89
* 1 10453
+ 10458 5
= 5684 10459
imp 10460 89
all 10461
imp 10462 89
imp 10463 89
imp 10457 10464
imp 10465 89
imp 10466 820
imp 804 10467
all 10468
all 10469
imp 990 10403
imp 298 10471
imp 10470 10472
all 10473
all 10474
all 10475
all 10476
= 5767 972
imp 10478 89
all 10479
imp 10480 89
imp 10481 89
imp 969 10482
imp 10483 89
imp 10484 820
imp 804 10485
all 10486
all 10487
= 3030 813
imp 10489 89
all 10490
imp 10491 89
imp 10492 89
imp 810 10493
imp 10494 89
imp 990 10495
imp 298 10496
imp 10488 10497
all 10498
all 10499
all 10500
all 10501
all 10502
spec 999 232 2099
spec 10503 127 10504
spec 10477 112 10505
spec 10451 17 10506
spec 10412 2619 10507
spec 10388 5 10508
spec 10360 1 10509
mp 10350 10510 2099
mp 2674 10511 2099
mp 427 10512 2099
mp 10039 10349 10513
mp 10243 10299 10514
intro 10515
= 25 428
imp 10517 89
all 10518
imp 10519 89
imp 277 1800
imp 121 10521
spec 210 5 2099
spec 10522 811 10523
= 254 6
imp 10525 89
all 10526
imp 10527 89
imp 10528 121
spec 587 5 2099
spec 10529 811 10530
mp 2674 10531 2099
mp 10520 10524 10532
mp 10228 10533 2099
mp 1305 10516 10534
mp 1239 2099 10535
intro 10536
* 17 1388
s 10538
+ 10539 1
* 2398 127
s 10541
= 10540 10542
imp 10543 89
all 10544
imp 10545 89
* 1 10542
+ 10547 10538
= 232 10548
imp 10549 89
all 10550
imp 10551 89
imp 10552 89
imp 10546 10553
imp 10554 89
subst 1500 5 811 2099 2236
* 7547 127
s 10557
= 1391 10558
imp 10559 89
all 10560
imp 10561 89
* 1 10558
+ 10563 1389
= 232 10564
imp 10565 89
all 10566
imp 10567 89
imp 10568 89
imp 10562 10569
imp 10570 89
* 2670 112
s 10572
= 7 10573
imp 10574 89
all 10575
imp 10576 89
* 1 10573
+ 10578 5
= 127 10579
imp 10580 89
all 10581
imp 10582 89
imp 10583 89
imp 10577 10584
imp 10585 89
= 3798 10573
imp 10587 89
all 10588
imp 10589 89
+ 10578 811
= 127 10591
imp 10592 89
all 10593
imp 10594 89
imp 10595 89
imp 10590 10596
imp 10597 89
* 4308 127
s 10599
= 4134 10600
imp 10601 89
all 10602
imp 10603 89
* 1 10600
+ 10605 428
= 232 10606
imp 10607 89
all 10608
imp 10609 89
imp 10610 89
imp 10604 10611
imp 10612 89
= 7 10600
imp 10614 89
all 10615
imp 10616 89
+ 10605 5
= 232 10618
imp 10619 89
all 10620
imp 10621 89
imp 10622 89
imp 10617 10623
imp 10624 89
= 811 1
imp 10625 10626
imp 10613 10627
* 7487 232
s 10629
= 169 10630
imp 10631 89
all 10632
imp 10633 89
* 1 10630
+ 10635 17
= 408 10636
imp 10637 89
all 10638
imp 10639 89
imp 10640 89
imp 10634 10641
imp 10642 89
= 7 10630
imp 10644 89
all 10645
imp 10646 89
+ 10635 5
= 408 10648
imp 10649 89
all 10650
imp 10651 89
imp 10652 89
imp 10647 10653
imp 10654 89
imp 10655 104
imp 10643 10656
all 10657
= 169 10301
imp 10659 89
all 10660
imp 10661 89
+ 10306 17
= 811 10663
imp 10664 89
all 10665
imp 10666 89
imp 10667 89
imp 10662 10668
imp 10669 89
imp 10314 104
imp 10670 10671
all 10672
all 10673
= 428 759
imp 10675 89
all 10676
imp 10677 89
imp 10678 89
imp 757 10679
imp 10680 89
= 428 884
imp 10682 89
all 10683
imp 10684 89
imp 10685 89
imp 883 10686
imp 10687 89
imp 10688 104
imp 10681 10689
all 10690
all 10691
all 10692
spec 897 112 2099
spec 10693 17 10694
spec 10674 811 10695
spec 10658 408 10696
spec 10628 1 10697
* 2670 232
s 10699
= 3798 10700
imp 10701 89
all 10702
imp 10703 89
* 1 10700
+ 10705 811
= 408 10706
imp 10707 89
all 10708
imp 10709 89
imp 10710 89
imp 10704 10711
imp 10712 89
= 4134 2670
imp 10714 89
all 10715
imp 10716 89
= 4356 4308
imp 10718 89
all 10719
imp 10720 89
* 4308 408
s 10722
= 7 10723
imp 10724 89
all 10725
imp 10726 89
* 1 10723
+ 10728 5
= 811 10729
imp 10730 89
all 10731
imp 10732 89
imp 10733 89
imp 10727 10734
imp 10735 89
imp 10736 10625
imp 10721 10737
spec 10288 811 2099
spec 10738 408 10739
spec 92 2619 2099
mp 10717 10740 10741
mp 10713 10742 2099
mp 10598 10698 10743
= 169 722
imp 10745 89
all 10746
imp 10747 89
* 1 722
+ 10749 17
= 232 10750
imp 10751 89
all 10752
imp 10753 89
imp 10754 89
imp 10748 10755
imp 10756 89
subst 10757 5 811 2099 2099
mp 10586 10744 10758
subst 10571 408 1 10759 2099
subst 10555 811 5 10556 10760
mp 1239 2099 10761
intro 10762
mp 10228 10537 10763
intro 10764
dne 10765
intro 10766
intro 10767
gen 10768
gen 10769
mp 9083 2099 10770
mp 10014 10771 2099
intro 10772
mp 10017 10226 10773
intro 10774
mp 10020 10183 10775
intro 10776
mp 10181 10182 10777
intro 10778
intro 10779
mp 10043 2099 2099
intro 10781
intro 10782
mp 10045 2099 10783
intro 10784
dne 10785
mp 10043 10780 10786
intro 10787
mp 10014 2099 2099
intro 10789
intro 10790
mp 10045 2099 10791
intro 10792
dne 10793
mp 10014 10788 10794
intro 10795
mp 10046 10796 2099
mp 10147 2099 10797
intro 10798
gen 10799
mp 10048 2099 10800
intro 10801
dne 10802
mp 10117 2099 10803
intro 10804
gen 10805
mp 10051 10090 10806
intro 10807
dne 10808
intro 10809
mp 465 2099 2099
intro 10811
intro 10812
mp 1020 2099 10813
intro 10814
dne 10815
mp 465 10810 10816
intro 10817
mp 1019 2099 2099
intro 10819
intro 10820
mp 1020 2099 10821
intro 10822
dne 10823
mp 1019 10818 10824
intro 10825
mp 1021 2099 2099
intro 10827
intro 10828
mp 1023 2099 10829
intro 10830
dne 10831
mp 1021 10826 10832
intro 10833
mp 1023 2099 9731
intro 10835
dne 10836
mp 407 10834 10837
intro 10838
mp 1024 10839 2099
mp 10026 2099 10840
intro 10841
gen 10842
mp 1026 2099 10843
intro 10844
dne 10845
mp 9999 2099 10846
intro 10847
gen 10848
mp 1029 2099 10849
intro 10850
dne 10851
intro 10852
gen 10853
gen 10854
gen 10855
mp 1073 9972 10856
intro 10857
* 253 811
s 10859
= 7 10860
imp 10861 89
all 10862
imp 10863 89
* 1 10860
+ 10865 5
= 428 10866
imp 10867 89
all 10868
imp 10869 89
imp 10870 89
imp 10864 10871
imp 10872 89
imp 10873 89
all 10874
imp 979 89
all 10876
imp 10877 89
= 1388 420
imp 10879 89
all 10880
imp 10881 89
imp 10882 89
imp 418 10883
imp 10884 89
imp 10885 89
all 10886
imp 10887 89
all 10888
spec 643 408 2099
spec 10889 232 10890
spec 10878 5 10891
= 169 10860
imp 10893 89
all 10894
imp 10895 89
+ 10865 17
= 428 10897
imp 10898 89
all 10899
imp 10900 89
imp 10901 89
imp 10896 10902
imp 10903 89
* 230 428
s 10905
= 7 10906
imp 10907 89
all 10908
imp 10909 89
* 1 10906
+ 10911 5
= 970 10912
imp 10913 89
all 10914
imp 10915 89
imp 10916 89
imp 10910 10917
imp 10918 89
* 230 408
s 10920
= 169 10921
imp 10922 89
all 10923
imp 10924 89
* 1 10921
+ 10926 17
= 811 10927
imp 10928 89
all 10929
imp 10930 89
imp 10931 89
imp 10925 10932
imp 10933 89
= 7 10921
imp 10935 89
all 10936
imp 10937 89
+ 10926 5
= 811 10939
imp 10940 89
all 10941
imp 10942 89
imp 10943 89
imp 10938 10944
imp 10945 89
imp 10946 104
imp 10934 10947
* 233 811
s 10949
= 169 10950
imp 10951 89
all 10952
imp 10953 89
* 1 10950
+ 10955 17
= 428 10956
imp 10957 89
all 10958
imp 10959 89
imp 10960 89
imp 10954 10961
imp 10962 89
= 7 10950
imp 10964 89
all 10965
imp 10966 89
+ 10955 5
= 428 10968
imp 10969 89
all 10970
imp 10971 89
imp 10972 89
imp 10967 10973
imp 10974 89
imp 10975 104
imp 10963 10976
all 10977
* 253 428
s 10979
= 169 10980
imp 10981 89
all 10982
imp 10983 89
* 1 10980
+ 10985 17
= 970 10986
imp 10987 89
all 10988
imp 10989 89
imp 10990 89
imp 10984 10991
imp 10992 89
= 7 10980
imp 10994 89
all 10995
imp 10996 89
+ 10985 5
= 970 10998
imp 10999 89
all 11000
imp 11001 89
imp 11002 89
imp 10997 11003
imp 11004 89
imp 11005 104
imp 10993 11006
all 11007
all 11008
= 1388 759
imp 11010 89
all 11011
imp 11012 89
imp 11013 89
imp 757 11014
imp 11015 89
= 1388 884
imp 11017 89
all 11018
imp 11019 89
imp 11020 89
imp 883 11021
imp 11022 89
imp 11023 104
imp 11016 11024
all 11025
all 11026
all 11027
spec 897 232 2099
spec 11028 127 11029
spec 11009 17 11030
spec 10978 1 11031
spec 10948 5 11032
= 254 127
imp 11034 89
all 11035
imp 11036 89
= 231 232
imp 11038 89
all 11039
imp 11040 89
imp 10919 10946
imp 11041 11042
imp 412 10381
all 11044
spec 11045 17 2099
spec 11043 1 11046
mp 11037 11047 2099
mp 10873 11048 2099
mp 9449 11033 11049
mp 9623 11050 2099
subst 10919 1 5 11051 2099
mp 10904 2099 11052
intro 11053
gen 11054
mp 10875 10892 11055
intro 11056
dne 11057
intro 11058
intro 11059
intro 11060
gen 11061
gen 11062
gen 11063
gen 11064
gen 11065
gen 11066
gen 11067
mp 1000 10858 11068
intro 11069
imp 669 592
imp 220 11071
all 11072
+ 232 17
+ 11074 1
= 11075 5
imp 11076 89
all 11077
imp 11078 89
imp 11079 89
imp 11073 11080
imp 11081 89
imp 11082 89
imp 220 11083
imp 11084 89
imp 11085 89
all 11086
+ 408 112
+ 11088 1
= 11089 5
imp 11090 89
all 11091
imp 11092 89
imp 11093 89
imp 595 11094
imp 11095 89
imp 11096 89
imp 220 11097
imp 11098 89
imp 11099 89
all 11100
imp 11101 89
spec 605 113 2099
spec 11102 5 11103
imp 979 427
imp 1152 11105
all 11106
all 11107
imp 11108 89
imp 1206 11109
imp 11110 89
imp 11111 89
all 11112
imp 11113 89
imp 11114 89
all 11115
imp 11116 89
imp 946 917
imp 412 11118
all 11119
all 11120
imp 11121 89
all 11122
imp 1435 592
imp 220 11124
all 11125
imp 979 917
imp 1152 11127
all 11128
all 11129
imp 11130 89
all 11131
imp 11132 89
imp 5489 11133
imp 11126 11134
imp 220 11135
= 3024 5
imp 11137 89
all 11138
imp 11139 89
imp 10380 917
imp 804 11141
all 11142
all 11143
imp 11144 89
all 11145
imp 11146 89
imp 11140 11147
imp 595 11148
imp 220 11149
all 11150
= 2800 813
imp 11152 89
all 11153
imp 11154 89
imp 11155 89
imp 810 11156
imp 11157 89
imp 11158 917
imp 804 11159
all 11160
all 11161
imp 11162 89
all 11163
imp 11164 89
imp 9494 11165
imp 595 11166
imp 220 11167
all 11168
all 11169
spec 930 127 2099
spec 11170 112 11171
spec 11151 17 11172
spec 11136 1 11173
mp 220 11174 2099
mp 11073 11175 2099
= 1380 11074
imp 11177 89
all 11178
imp 11179 89
= 2794 11088
imp 11181 89
all 11182
imp 11183 89
imp 11093 5489
imp 11184 11185
= 3024 17
imp 11187 89
all 11188
imp 11189 89
imp 108 11140
imp 11190 11191
all 11192
spec 125 127 2099
spec 11193 6570 11194
spec 11186 1 11195
= 6570 6570
spec 11178 5 2099
refl 6570
law 11199
mp 11197 11198 11200
intro 11201
mp 11180 11196 11202
mp 11079 11203 2099
mp 3832 11176 11204
imp 10380 427
imp 1305 11206
all 11207
all 11208
imp 11209 89
imp 1702 11210
imp 11211 89
imp 11212 89
all 11213
imp 11214 89
imp 11215 89
all 11216
imp 11217 89
s 3480
= 231 11219
imp 11220 89
all 11221
imp 11222 89
* 1 11219
+ 11224 127
= 5 11225
imp 11226 89
all 11227
imp 11228 89
imp 11229 89
imp 11223 11230
imp 11231 89
= 127 10032
imp 11233 89
all 11234
imp 11235 89
imp 11236 89
imp 10030 11237
imp 11238 89
= 112 10032
imp 11240 89
all 11241
imp 11242 89
imp 11243 89
imp 10030 11244
imp 11245 89
imp 11239 11246
imp 1152 11247
all 11248
all 11249
imp 11250 89
imp 11232 11251
imp 11252 89
imp 11253 89
all 11254
imp 1435 717
imp 220 11256
all 11257
imp 4019 790
imp 220 11259
all 11260
* 1031 127
s 11262
= 169 11263
imp 11264 89
all 11265
imp 11266 89
* 1 11263
+ 11268 17
= 5 11269
imp 11270 89
all 11271
imp 11272 89
imp 11273 89
imp 11267 11274
imp 11275 89
= 232 813
imp 11277 89
all 11278
imp 11279 89
imp 11280 89
imp 810 11281
imp 11282 89
imp 11283 827
imp 1305 11284
all 11285
all 11286
imp 11287 89
imp 11276 11288
imp 11289 89
imp 11290 89
all 11291
imp 11292 89
imp 481 11293
imp 11261 11294
imp 294 11295
imp 481 673
imp 220 11297
all 11298
= 5 9616
imp 11300 89
all 11301
imp 11302 89
imp 11303 89
imp 9615 11304
imp 11305 89
= 408 939
imp 11307 89
all 11308
imp 11309 89
imp 11310 89
imp 937 11311
imp 11312 89
= 112 939
imp 11314 89
all 11315
imp 11316 89
imp 11317 89
imp 937 11318
imp 11319 89
imp 11313 11320
imp 804 11321
all 11322
all 11323
imp 11324 89
imp 11306 11325
imp 11326 89
imp 11327 89
all 11328
imp 11329 89
imp 669 11330
imp 11299 11331
imp 665 11332
all 11333
spec 843 1 2099
spec 842 5 11335
spec 11334 112 11336
spec 11296 17 11337
mp 385 11338 2099
mp 11258 11339 2099
= 11089 17
imp 11341 89
all 11342
imp 11343 89
= 113 11088
imp 11345 89
all 11346
imp 11347 89
+ 811 127
= 128 11349
imp 11350 89
all 11351
imp 11352 89
+ 11349 1
= 11354 5
imp 11355 89
all 11356
imp 11357 89
imp 11358 902
imp 11353 11359
spec 5498 11074 5499
spec 11360 5 11361
+ 17 232
= 11363 11074
spec 11346 232 2099
spec 6609 232 6610
mp 11364 11365 11366
intro 11367
mp 11348 11362 11368
mp 11344 11369 2099
mp 117 11340 11370
imp 10403 427
imp 3985 11372
all 11373
all 11374
imp 11375 89
imp 4206 11376
imp 11377 89
imp 11378 89
all 11379
imp 11380 89
imp 11381 89
all 11382
imp 11383 89
spec 11382 1 2099
imp 979 11246
imp 1152 11386
all 11387
all 11388
imp 11389 89
imp 11232 11390
imp 11391 89
spec 11213 17 2099
mp 11232 2099 2099
= 232 10307
imp 11395 89
all 11396
imp 11397 89
imp 11398 89
imp 10305 11399
imp 11400 89
= 127 10307
imp 11402 89
all 11403
imp 11404 89
imp 11405 89
imp 10305 11406
imp 11407 89
imp 11401 11408
imp 4714 11409
= 232 939
imp 11411 89
all 11412
imp 11413 89
imp 11414 89
imp 937 11415
imp 11416 89
imp 11313 11417
imp 3985 11418
all 11419
spec 11420 5 2099
spec 11410 1 11421
mp 1152 11422 2099
* 253 970
s 11424
= 7 11425
imp 11426 89
all 11427
imp 11428 89
* 1 11425
+ 11430 5
= 1388 11431
imp 11432 89
all 11433
imp 11434 89
imp 11435 89
imp 11429 11436
imp 11437 89
imp 11438 11401
imp 4714 11439
imp 10403 11313
imp 3985 11441
all 11442
spec 11443 5 2099
spec 11440 1 11444
mp 1152 11445 2099
mp 979 11446 2099
mp 11239 11423 11447
intro 11448
intro 11449
gen 11450
gen 11451
mp 11389 11394 11452
intro 11453
mp 11392 11393 11454
intro 11455
mp 11215 11385 11456
intro 11457
intro 11458
mp 11250 2099 2099
intro 11460
intro 11461
mp 11252 2099 11462
intro 11463
dne 11464
mp 11250 11459 11465
intro 11466
intro 11394
intro 11468
mp 11252 2099 11469
intro 11470
dne 11471
mp 11232 11467 11472
intro 11473
mp 11253 11474 2099
mp 11384 2099 11475
intro 11476
gen 11477
mp 11255 11371 11478
intro 11479
dne 11480
mp 11218 2099 11481
intro 11482
gen 11483
mp 11123 11205 11484
intro 11485
dne 11486
intro 11487
mp 11079 2099 2099
intro 11489
intro 11490
mp 11081 2099 11491
intro 11492
dne 11493
mp 11079 11488 11494
intro 11495
mp 11073 2099 2099
intro 11497
intro 11498
mp 11081 2099 11499
intro 11500
dne 11501
mp 11073 11496 11502
intro 11503
mp 11082 2099 2099
intro 11505
intro 11506
mp 11084 2099 11507
intro 11508
dne 11509
mp 11082 11504 11510
intro 11511
intro 3913
intro 11513
mp 11084 2099 11514
intro 11515
dne 11516
mp 220 11512 11517
intro 11518
mp 11085 11519 2099
mp 11117 2099 11520
intro 11521
gen 11522
mp 11087 11104 11523
intro 11524
dne 11525
gen 11526
gen 11527
gen 11528
gen 11529
mp 963 11070 11530
intro 11531
imp 946 11246
imp 4910 11533
all 11534
all 11535
imp 11536 89
all 11537
imp 11538 89
imp 481 11539
all 11540
= 25 17
imp 11542 89
all 11543
imp 11544 89
spec 11540 5 2099
spec 92 5 2099
mp 11545 11546 11547
intro 11548
= 169 230
imp 11550 89
all 11551
imp 11552 89
imp 11553 11533
all 11554
all 11555
imp 11556 89
all 11557
imp 11558 89
imp 317 11559
imp 11540 11560
all 11561
= 2 17
imp 11563 89
all 11564
imp 11565 89
imp 528 918
all 11567
all 11568
imp 11569 89
all 11570
imp 11571 89
imp 11566 11572
ind 11540
= 0 420
imp 11575 89
all 11576
imp 11577 89
imp 11578 89
imp 418 11579
imp 11580 89
imp 10039 11581
imp 528 11582
all 11583
all 11584
spec 11570 0 2099
= 169 17
imp 11587 89
all 11588
imp 11589 89
spec 181 5 2099
= 254 0
imp 11592 89
all 11593
imp 11594 89
imp 97 1800
imp 11595 11596
spec 9503 0 9504
spec 11597 5 11598
mp 528 11599 2099
spec 97 5 2099
mp 11566 11600 11601
mp 11590 11591 11602
intro 11603
dne 11604
intro 11605
intro 11606
gen 11607
gen 11608
mp 11585 11586 11609
intro 11610
intro 11611
mp 11573 11574 11612
= 169 233
imp 11614 89
all 11615
imp 11616 89
imp 979 827
imp 11617 11618
all 11619
all 11620
imp 11621 89
all 11622
imp 11623 89
imp 10314 89
all 11625
imp 946 89
all 11627
imp 11628 89
= 970 420
imp 11630 89
all 11631
imp 11632 89
imp 11633 89
imp 418 11634
imp 11635 89
imp 11636 89
all 11637
imp 11638 89
all 11639
spec 643 232 2099
spec 11640 127 11641
spec 11629 5 11642
imp 10380 11320
imp 1035 11644
all 11645
all 11646
imp 11647 89
all 11648
imp 11649 89
* 230 232
s 11651
= 169 11652
imp 11653 89
all 11654
imp 11655 89
* 1 11652
+ 11657 17
= 5 11658
imp 11659 89
all 11660
imp 11661 89
imp 11662 89
imp 11656 11663
imp 11664 89
imp 11417 11320
imp 412 11666
all 11667
all 11668
imp 11669 89
imp 11665 11670
imp 11671 89
imp 11672 89
all 11673
= 59 408
imp 11675 89
all 11676
imp 11677 89
imp 1435 11678
imp 220 11679
all 11680
* 233 408
s 11682
= 169 11683
imp 11684 89
all 11685
imp 11686 89
* 1 11683
+ 11688 17
= 5 11689
imp 11690 89
all 11691
imp 11692 89
imp 11693 89
imp 11687 11694
imp 11695 89
= 408 972
imp 11697 89
all 11698
imp 11699 89
imp 11700 89
imp 969 11701
imp 11702 89
= 112 972
imp 11704 89
all 11705
imp 11706 89
imp 11707 89
imp 969 11708
imp 11709 89
imp 11703 11710
imp 1152 11711
all 11712
all 11713
imp 11714 89
imp 11696 11715
imp 11716 89
imp 11717 89
all 11718
imp 11719 89
imp 1435 11720
imp 11681 11721
imp 1366 11722
= 59 811
imp 11724 89
all 11725
imp 11726 89
imp 481 11727
imp 220 11728
all 11729
= 5 10897
imp 11731 89
all 11732
imp 11733 89
imp 11734 89
imp 10896 11735
imp 11736 89
= 811 10373
imp 11738 89
all 11739
imp 11740 89
imp 11741 89
imp 10371 11742
imp 11743 89
= 112 10373
imp 11745 89
all 11746
imp 11747 89
imp 11748 89
imp 10371 11749
imp 11750 89
imp 11744 11751
imp 804 11752
all 11753
all 11754
imp 11755 89
imp 11737 11756
imp 11757 89
imp 11758 89
all 11759
imp 11760 89
imp 4019 11761
imp 11730 11762
imp 4051 11763
all 11764
= 428 813
imp 11766 89
all 11767
imp 11768 89
imp 11769 89
imp 810 11770
imp 11771 89
imp 11772 827
imp 804 11773
all 11774
all 11775
imp 11776 89
imp 800 11777
imp 11778 89
imp 11779 89
all 11780
imp 11781 89
imp 481 11782
imp 793 11783
imp 294 11784
all 11785
all 11786
spec 843 5 2099
spec 11787 112 11788
spec 11765 17 11789
spec 11723 1 11790
mp 665 11791 2099
imp 4089 11678
imp 220 11793
spec 11794 1 2099
mp 220 11795 2099
imp 3832 108
imp 5667 11797
spec 124 112 3107
spec 11798 232 11799
mp 669 11800 2099
mp 5485 11801 2099
mp 4019 11796 11802
intro 11803
intro 11804
gen 11805
mp 676 11792 11806
= 3024 127
imp 11808 89
all 11809
imp 11810 89
imp 9494 108
imp 10520 11812
spec 124 408 3107
spec 11813 112 11814
* 230 811
s 11816
= 7 11817
imp 11818 89
all 11819
imp 11820 89
* 1 11817
+ 11822 5
= 428 11823
imp 11824 89
all 11825
imp 11826 89
imp 11827 89
imp 11821 11828
imp 11829 89
imp 11830 4133
imp 979 5252
all 11832
= 8 1388
imp 11834 89
all 11835
imp 11836 89
imp 10885 11837
all 11838
all 11839
spec 848 408 2099
spec 11840 232 11841
spec 11833 17 11842
spec 11831 1 11843
mp 10314 11844 2099
mp 4089 11815 11845
mp 11811 11846 2099
mp 669 11807 11847
imp 10403 11710
imp 2623 11849
all 11850
all 11851
imp 11852 89
all 11853
imp 11854 89
spec 11853 1 2099
= 5 232
imp 11857 89
= 254 811
imp 11859 89
all 11860
imp 11861 89
= 408 10998
imp 11863 89
all 11864
imp 11865 89
imp 11866 89
imp 10997 11867
imp 11868 89
= 127 10998
imp 11870 89
all 11871
imp 11872 89
imp 11873 89
imp 10997 11874
imp 11875 89
imp 11869 11876
imp 11862 11877
= 232 10373
imp 11879 89
all 11880
imp 11881 89
imp 11882 89
imp 10371 11883
imp 11884 89
imp 11744 11885
imp 1305 11886
all 11887
spec 11888 5 2099
spec 11878 1 11889
mp 412 11890 2099
* 253 1388
s 11892
= 7 11893
imp 11894 89
all 11895
imp 11896 89
* 1 11893
+ 11898 5
= 2800 11899
imp 11900 89
all 11901
imp 11902 89
imp 11903 89
imp 11897 11904
imp 11905 89
imp 11906 11869
imp 11862 11907
imp 10427 11744
imp 1305 11909
all 11910
spec 11911 5 2099
spec 11908 1 11912
mp 412 11913 2099
mp 10380 11914 2099
mp 11417 11891 11915
intro 11916
spec 10522 232 10523
spec 10529 232 10530
mp 1035 11919 2099
mp 5513 11918 11920
mp 11858 11921 2099
mp 412 11917 11922
mp 11320 2099 11923
intro 11924
* 6 428
s 11926
= 169 11927
imp 11928 89
all 11929
imp 11930 89
* 1 11927
+ 11932 17
= 127 11933
imp 11934 89
all 11935
imp 11936 89
imp 11937 89
imp 11931 11938
imp 11939 89
subst 1500 5 232 2099 2236
* 1031 970
s 11942
= 7 11943
imp 11944 89
all 11945
imp 11946 89
* 1 11943
+ 11948 5
= 1388 11949
imp 11950 89
all 11951
imp 11952 89
imp 11953 89
imp 11947 11954
imp 11955 89
* 2619 428
s 11957
= 7 11958
imp 11959 89
all 11960
imp 11961 89
* 1 11958
+ 11963 5
= 127 11964
imp 11965 89
all 11966
imp 11967 89
imp 11968 89
imp 11962 11969
imp 11970 89
= 231 11943
imp 11972 89
all 11973
imp 11974 89
+ 11948 127
= 1388 11976
imp 11977 89
all 11978
imp 11979 89
imp 11980 89
imp 11975 11981
imp 11982 89
* 2619 1388
s 11984
= 1436 11985
imp 11986 89
all 11987
imp 11988 89
* 1 11985
+ 11990 232
= 2800 11991
imp 11992 89
all 11993
imp 11994 89
imp 11995 89
imp 11989 11996
imp 11997 89
= 7 11985
imp 11999 89
all 12000
imp 12001 89
+ 11990 5
= 2800 12003
imp 12004 89
all 12005
imp 12006 89
imp 12007 89
imp 12002 12008
imp 12009 89
imp 12010 6495
imp 11998 12011
* 2670 2800
s 12013
= 169 12014
imp 12015 89
all 12016
imp 12017 89
* 1 12014
+ 12019 17
= 3030 12020
imp 12021 89
all 12022
imp 12023 89
imp 12024 89
imp 12018 12025
imp 12026 89
= 7 12014
imp 12028 89
all 12029
imp 12030 89
+ 12019 5
= 3030 12032
imp 12033 89
all 12034
imp 12035 89
imp 12036 89
imp 12031 12037
imp 12038 89
imp 12039 104
imp 12027 12040
all 12041
* 253 3030
s 12043
= 169 12044
imp 12045 89
all 12046
imp 12047 89
* 1 12044
+ 12049 17
= 5684 12050
imp 12051 89
all 12052
imp 12053 89
imp 12054 89
imp 12048 12055
imp 12056 89
= 7 12044
imp 12058 89
all 12059
imp 12060 89
+ 12049 5
= 5684 12062
imp 12063 89
all 12064
imp 12065 89
imp 12066 89
imp 12061 12067
imp 12068 89
imp 12069 104
imp 12057 12070
all 12071
all 12072
= 5767 759
imp 12074 89
all 12075
imp 12076 89
imp 12077 89
imp 757 12078
imp 12079 89
= 5767 884
imp 12081 89
all 12082
imp 12083 89
imp 12084 89
imp 883 12085
imp 12086 89
imp 12087 104
imp 12080 12088
all 12089
all 12090
all 12091
spec 897 970 2099
spec 12092 428 12093
spec 12073 232 12094
spec 12042 112 12095
spec 12012 1 12096
mp 11983 12097 2099
mp 11956 12098 2099
subst 11971 112 1 12099 2099
intro 12100
* 6 1388
s 12102
= 169 12103
imp 12104 89
all 12105
imp 12106 89
* 1 12103
+ 12108 17
= 2800 12109
imp 12110 89
all 12111
imp 12112 89
imp 12113 89
imp 12107 12114
imp 12115 89
refl 232
law 12117
subst 6862 232 5 11941 12118
subst 12116 5 232 12119 2099
mp 11956 12101 12120
subst 11940 232 5 11941 12121
mp 11320 2099 12122
intro 12123
mp 11858 11925 12124
intro 12125
dne 12126
intro 12127
intro 12128
gen 12129
gen 12130
mp 11647 11856 12131
intro 12132
intro 12133
mp 11669 2099 2099
intro 12135
intro 12136
mp 11671 2099 12137
intro 12138
dne 12139
mp 11669 12134 12140
intro 12141
mp 11665 2099 2099
intro 12143
intro 12144
mp 11671 2099 12145
intro 12146
dne 12147
mp 11665 12142 12148
intro 12149
mp 11672 12150 2099
mp 11855 2099 12151
intro 12152
gen 12153
mp 11674 11848 12154
intro 12155
dne 12156
mp 11650 2099 12157
intro 12158
gen 12159
mp 11626 11643 12160
intro 12161
dne 12162
mp 11624 2099 12163
intro 12164
gen 12165
mp 11538 3865 12166
intro 12167
dne 12168
intro 12169
= 25 168
imp 12171 89
all 12172
imp 12173 89
imp 186 108
imp 12174 12175
spec 124 193 3107
spec 12176 17 12177
spec 102 1 2099
mp 102 12178 12179
mp 317 12180 2099
mp 481 12170 12181
intro 12182
intro 12183
gen 12184
mp 11562 11613 12185
mp 11541 11549 12186
intro 12187
intro 12188
intro 12189
gen 12190
gen 12191
gen 12192
gen 12193
mp 931 11532 12194
intro 12195
+ 767 5
= 12197 232
imp 12198 89
all 12199
imp 12200 89
imp 12201 89
imp 883 12202
imp 12203 89
+ 767 17
= 12205 232
imp 12206 89
all 12207
imp 12208 89
imp 12209 89
imp 757 12210
imp 12211 89
= 254 11652
imp 12213 89
all 12214
imp 12215 89
* 11652 1
+ 12217 112
= 12218 408
imp 12219 89
all 12220
imp 12221 89
imp 12222 89
imp 12216 12223
imp 12224 89
= 7 11652
imp 12226 89
all 12227
imp 12228 89
+ 12217 5
= 12230 408
imp 12231 89
all 12232
imp 12233 89
imp 12234 89
imp 12229 12235
imp 12236 89
imp 12237 276
imp 12225 12238
* 11683 1
+ 12240 17
= 12241 811
imp 12242 89
all 12243
imp 12244 89
imp 12245 89
imp 11687 12246
imp 12247 89
= 7 11683
imp 12249 89
all 12250
imp 12251 89
+ 12240 5
= 12253 811
imp 12254 89
all 12255
imp 12256 89
imp 12257 89
imp 12252 12258
imp 12259 89
imp 12260 104
imp 12248 12261
all 12262
= 854 428
imp 12264 89
all 12265
imp 12266 89
imp 12267 89
imp 853 12268
imp 12269 89
= 612 428
imp 12271 89
all 12272
imp 12273 89
imp 12274 89
imp 610 12275
imp 12276 89
imp 12277 104
imp 12270 12278
all 12279
all 12280
spec 873 127 2099
spec 12281 413 12282
spec 12263 5 12283
spec 12239 1 12284
+ 11657 5
= 408 12286
imp 12287 89
all 12288
imp 12289 89
imp 12290 89
imp 12229 12291
imp 12292 89
imp 12293 12237
* 806 1
+ 12295 5
= 12296 811
imp 12297 89
all 12298
imp 12299 89
imp 12300 89
imp 810 12301
imp 12302 89
imp 820 12303
all 12304
= 428 420
imp 12306 89
all 12307
imp 12308 89
imp 12309 89
imp 418 12310
imp 12311 89
= 626 428
imp 12313 89
all 12314
imp 12315 89
imp 12316 89
imp 418 12317
imp 12318 89
imp 12312 12319
all 12320
all 12321
spec 878 127 2099
spec 12322 112 12323
spec 12305 17 12324
spec 12294 5 12325
mp 766 12326 2099
mp 12212 12285 12327
spec 12294 1 12325
mp 891 12329 2099
mp 12204 12328 12330
intro 12331
intro 12332
gen 12333
gen 12334
gen 12335
gen 12336
gen 12337
mp 898 12196 12338
intro 12339
mp 418 2099 2099
intro 12341
intro 12342
mp 426 2099 12343
intro 12344
dne 12345
mp 418 2099 12346
mp 424 2099 2099
intro 12348
intro 12349
mp 426 2099 12350
intro 12351
dne 12352
spec 12207 1 2099
* 725 5
+ 12355 17
= 12356 1
subst 6844 127 420 2099 5562
= 12356 42
= 767 758
spec 66 414 2099
spec 12360 1 12361
refl 626
law 12363
subst 12359 625 419 12362 12364
subst 12357 420 127 12358 12365
mp 627 12354 12366
intro 12367
mp 12209 2099 12368
intro 12369
gen 12370
mp 423 12353 12371
intro 12372
dne 12373
mp 630 12347 12374
intro 12375
intro 12376
gen 12377
gen 12378
gen 12379
gen 12380
mp 879 12340 12381
intro 12382
imp 243 89
all 12384
+ 238 17
= 239 12386
= 3733 6608
imp 12388 4679
= 4535 13
imp 12390 4704
all 12391
spec 46 112 2099
spec 12392 17 12393
spec 12389 238 12394
+ 9308 127
= 12396 1
= 408 1
* 233 1
+ 12399 112
+ 9308 112
= 12400 12401
spec 4978 1 4979
= 254 233
imp 12404 89
all 12405
imp 12406 89
= 231 1031
imp 12408 89
all 12409
imp 12410 89
+ 1156 112
= 12412 408
+ 12399 127
= 12414 408
imp 12415 204
imp 12413 12416
imp 12411 12417
= 1436 2619
imp 12419 89
all 12420
imp 12421 89
+ 1309 127
= 12423 811
* 1031 1
+ 12425 232
= 12426 811
imp 12427 204
imp 12424 12428
imp 12422 12429
all 12430
= 3784 2670
imp 12432 89
all 12433
imp 12434 89
+ 3989 232
= 12436 428
* 2619 1
+ 12438 17
= 12439 428
imp 12440 204
imp 12437 12441
imp 12435 12442
all 12443
all 12444
= 231 4308
imp 12446 89
all 12447
imp 12448 89
+ 4059 112
= 12450 970
* 2670 1
+ 12452 17
= 12453 970
imp 12454 204
imp 12451 12455
imp 12449 12456
all 12457
all 12458
all 12459
= 239 1388
= 242 1388
imp 12462 204
imp 12461 12463
imp 237 12464
all 12465
all 12466
all 12467
all 12468
spec 251 232 2099
spec 12469 127 12470
spec 12460 17 12471
spec 12445 112 12472
spec 12431 1 12473
spec 12418 5 12474
mp 12407 12475 2099
mp 243 12476 2099
mp 240 12477 2099
mp 108 12403 12478
= 1436 1031
imp 12480 89
all 12481
imp 12482 89
= 12396 408
= 12400 408
imp 12485 481
imp 12484 12486
imp 12483 12487
= 3784 2619
imp 12489 89
all 12490
imp 12491 89
+ 1309 232
= 12493 811
+ 12425 127
= 12495 811
imp 12496 204
imp 12494 12497
imp 12492 12498
all 12499
= 3798 2670
imp 12501 89
all 12502
imp 12503 89
+ 3989 408
= 12505 428
imp 12506 12441
imp 12504 12507
all 12508
all 12509
spec 12460 112 12471
spec 12510 17 12511
spec 12500 5 12512
spec 12488 1 12513
mp 237 12514 2099
mp 240 12515 2099
mp 243 12516 2099
mp 204 12479 12517
subst 1500 5 1 12518 2236
subst 1726 1 5 12519 2310
refl 12386
law 12521
subst 12402 5 1 12520 12522
= 1 12412
refl 242
law 12525
subst 12524 242 232 2099 12526
subst 12398 242 12386 12523 12527
subst 12397 232 12386 12528 2099
mp 12387 12395 12529
mp 4658 2099 12530
intro 12531
gen 12532
mp 12385 2099 12533
intro 12534
dne 12535
mp 37 2099 12536
intro 12537
gen 12538
mp 857 2099 12539
intro 12540
dne 12541
intro 12542
mp 865 2099 2099
intro 12544
intro 12545
mp 867 2099 12546
intro 12547
dne 12548
mp 865 12543 12549
intro 12550
mp 610 2099 2099
intro 12552
intro 12553
mp 867 2099 12554
intro 12555
dne 12556
mp 610 12551 12557
intro 12558
mp 868 12559 2099
intro 12560
mp 858 2099 2099
intro 12562
intro 12563
mp 860 2099 12564
intro 12565
dne 12566
mp 858 12561 12567
intro 12568
intro 7213
intro 12570
mp 860 2099 12571
intro 12572
dne 12573
mp 853 12569 12574
intro 12575
mp 861 12576 2099
intro 12577
intro 12578
gen 12579
gen 12580
gen 12581
gen 12582
mp 874 12383 12583
intro 12584
+ 5 419
= 12586 127
spec 5665 419 2099
* 5 725
+ 17 12589
= 12590 1
spec 6630 419 6631
subst 12591 420 127 12358 12592
mp 12587 12588 12593
intro 12594
mp 5667 2099 12595
intro 12596
gen 12597
mp 423 12353 12598
intro 12599
dne 12600
intro 12601
gen 12602
gen 12603
gen 12604
gen 12605
mp 849 12585 12606
intro 12607
* 6 232
s 12609
* 12610 1
* 11652 17
s 12612
= 12611 12613
imp 12614 89
all 12615
imp 12616 89
imp 1523 12617
all 12618
imp 12619 89
all 12620
imp 204 673
imp 220 12622
all 12623
* 6 408
s 12625
* 12626 1
* 10301 17
s 12628
= 12627 12629
imp 12630 89
all 12631
imp 12632 89
imp 317 12633
all 12634
imp 12635 89
all 12636
imp 12637 89
imp 12624 12638
imp 665 12639
spec 739 17 2099
spec 12640 5 12641
mp 294 12642 2099
mp 793 12643 2099
+ 11657 112
= 5 12645
imp 12646 89
all 12647
imp 12648 89
imp 12649 89
imp 12216 12650
imp 12651 89
imp 946 11320
imp 412 12653
all 12654
all 12655
imp 12656 89
imp 12652 12657
imp 12658 89
imp 12659 89
all 12660
imp 12661 89
s 12355
* 724 232
+ 12664 17
* 12663 12665
+ 232 12666
= 12667 759
imp 12668 89
all 12669
imp 12670 89
imp 12671 89
imp 757 12672
imp 12673 89
* 11683 112
s 12675
* 11682 811
+ 12677 127
* 12676 12678
+ 811 12679
= 12680 813
imp 12681 89
all 12682
imp 12683 89
imp 12684 89
imp 810 12685
imp 12686 89
imp 820 12687
imp 804 12688
all 12689
all 12690
imp 12691 89
imp 12674 12692
imp 12693 89
s 625
* 413 127
+ 12696 5
* 12695 12697
+ 127 12698
spec 12660 12699 2099
= 25 724
imp 12701 89
all 12702
imp 12703 89
imp 121 10528
spec 175 5 2099
spec 12705 413 12706
= 128 724
imp 12708 89
all 12709
imp 12710 89
= 25 127
imp 12712 89
all 12713
imp 12714 89
imp 3832 121
imp 5438 12716
spec 6032 112 6033
spec 12717 413 12718
mp 12715 12719 2099
+ 10204 1
= 12721 724
imp 12722 89
all 12723
imp 12724 89
= 128 10204
imp 12726 89
all 12727
imp 12728 89
* 51 232
= 1380 12730
imp 12731 89
all 12732
imp 12733 89
+ 12730 1
= 12735 5
imp 12736 89
all 12737
imp 12738 89
imp 12739 3832
imp 12734 12740
= 2794 17
imp 12742 89
all 12743
imp 12744 89
imp 108 5489
imp 12745 12746
all 12747
spec 125 112 2099
spec 12748 3401 12749
spec 12741 413 12750
= 112 3401
imp 6495 3832
spec 110 112 2099
spec 12753 3401 12754
= 1 10204
spec 56 112 2099
refl 3401
law 12758
subst 12756 3401 112 12757 12759
mp 12752 12755 12760
mp 12729 12751 12761
= 216 230
imp 12763 89
all 12764
imp 12765 89
= 12735 238
imp 12767 89
all 12768
imp 12769 89
imp 3832 12770
imp 12766 12771
= 216 233
imp 12773 89
all 12774
imp 12775 89
+ 3321 1
= 12777 1156
imp 12778 89
all 12779
imp 12780 89
imp 108 12781
imp 12776 12782
all 12783
= 12777 148
imp 12785 89
all 12786
imp 12787 89
imp 108 12788
imp 294 12789
all 12790
all 12791
spec 157 51 2099
spec 12792 168 12793
spec 12784 112 12794
spec 12772 112 12795
spec 564 17 2099
mp 2537 12796 12797
mp 5505 12798 5552
mp 12725 12762 12799
mp 12711 12720 12800
mp 12704 12707 12801
mp 757 2099 12802
* 1 12697
+ 12804 127
* 12805 414
+ 12806 5
= 12699 12807
spec 12669 12805 2099
s 767
* 12810 12665
+ 232 12811
* 1 12665
+ 12813 232
* 12814 725
+ 12815 17
= 12812 12816
s 12217
* 11651 408
+ 12819 5
* 12818 12820
+ 408 12821
* 1 12820
+ 12823 408
* 12824 11652
+ 12825 5
= 12822 12826
all 12827
s 12240
* 11682 17
+ 12830 5
* 12829 12831
+ 17 12832
* 1 12831
+ 12834 17
* 12835 11683
+ 12836 5
= 12833 12837
all 12838
all 12839
spec 752 413 2099
spec 12840 127 12841
spec 12828 5 12842
spec 12817 1 12843
mp 12808 12809 12844
intro 12845
mp 12671 12803 12846
intro 12847
mp 12674 2099 12848
= 12295 12679
imp 12850 89
all 12851
imp 12852 89
* 10860 1
= 12854 5
imp 12855 89
all 12856
imp 12857 89
+ 428 5
= 12859 10897
imp 12860 89
all 12861
imp 12862 89
imp 12863 89
imp 10896 12864
imp 12865 89
imp 12858 12866
imp 10904 12867
+ 12819 112
* 12613 12869
= 169 10906
imp 12871 89
all 12872
imp 12873 89
+ 10911 17
= 970 12875
imp 12876 89
all 12877
imp 12878 89
imp 12879 89
imp 12874 12880
imp 12881 89
* 10906 1
= 12883 5
imp 12884 89
all 12885
imp 12886 89
+ 970 5
= 12888 12875
imp 12889 89
all 12890
imp 12891 89
imp 12892 89
imp 12874 12893
imp 12894 89
imp 12887 12895
imp 12882 12896
all 12897
= 169 11425
imp 12899 89
all 12900
imp 12901 89
+ 11430 17
= 1388 12903
imp 12904 89
all 12905
imp 12906 89
imp 12907 89
imp 12902 12908
imp 12909 89
* 11425 1
= 12911 5
imp 12912 89
all 12913
imp 12914 89
+ 1388 5
= 12916 12903
imp 12917 89
all 12918
imp 12919 89
imp 12920 89
imp 12902 12921
imp 12922 89
imp 12915 12923
imp 12910 12924
all 12925
all 12926
= 2800 759
imp 12928 89
all 12929
imp 12930 89
imp 12931 89
imp 757 12932
imp 12933 89
+ 2800 5
= 12935 759
imp 12936 89
all 12937
imp 12938 89
imp 12939 89
imp 757 12940
imp 12941 89
imp 771 12942
imp 12934 12943
all 12944
all 12945
all 12946
spec 785 408 2099
spec 12947 232 12948
spec 12927 5 12949
spec 12898 1 12950
spec 12868 12870 12951
mp 820 12952 2099
= 12295 12676
imp 12954 89
all 12955
imp 12956 89
* 1031 811
s 12958
* 12959 127
s 12960
= 12854 12961
imp 12962 89
all 12963
imp 12964 89
* 12961 5
= 12854 12966
imp 12967 89
all 12968
imp 12969 89
imp 12965 12970
= 12883 17
imp 12972 89
all 12973
imp 12974 89
= 12883 69
imp 12976 89
all 12977
imp 12978 89
imp 12975 12979
all 12980
spec 584 12610 2099
spec 12981 12613 12982
spec 12971 12869 12983
* 6 811
s 12985
* 12986 1
= 12987 12961
imp 12988 89
all 12989
imp 12990 89
imp 4283 12991
spec 12992 5 2099
mp 804 12993 2099
mp 12957 12984 12994
mp 12853 12953 12995
intro 12996
intro 12997
gen 12998
gen 12999
mp 12691 12849 13000
intro 13001
mp 12694 12700 13002
intro 13003
mp 12662 2099 13004
intro 13005
gen 13006
mp 12621 12644 13007
intro 13008
dne 13009
intro 13010
intro 13011
intro 13012
gen 13013
gen 13014
gen 13015
gen 13016
mp 844 12608 13017
intro 13018
mp 757 2099 2099
intro 13020
intro 13021
mp 765 2099 13022
intro 13023
dne 13024
mp 757 2099 13025
mp 763 2099 2099
intro 13027
intro 13028
mp 765 2099 13029
intro 13030
dne 13031
+ 408 17
= 13033 12645
imp 13034 89
all 13035
imp 13036 89
= 12217 17
imp 13038 89
all 13039
+ 811 112
+ 11688 127
= 13041 13042
imp 13043 89
all 13044
imp 13045 89
* 8 11652
+ 13047 112
= 13033 13048
spec 13044 8 2099
* 18 11683
+ 13051 127
= 6608 13052
* 5 11652
+ 13054 112
= 1 811
refl 408
law 13057
subst 13056 408 13055 2099 13058
* 17 11683
+ 13060 127
+ 13061 1
= 13062 13052
* 11683 5
= 1 13064
refl 12217
law 13066
subst 13065 12217 17 2099 13067
subst 312 17 12217 13068 4585
+ 13061 13064
= 13070 1
* 127 232
* 1 13072
* 5 13072
+ 529 112
+ 13074 13075
+ 5 13076
+ 7414 13077
+ 13073 13078
+ 1 13079
= 1 13052
= 13052 1
+ 13074 529
+ 5 13083
+ 7414 13084
+ 13073 13085
+ 1 13086
+ 13087 112
* 232 408
* 5 13089
* 17 13089
+ 13091 9198
+ 17 13092
+ 1079 13093
+ 13090 13094
+ 5 13095
+ 13096 127
= 13097 1
+ 13086 112
+ 1 13099
+ 13095 127
+ 5 13101
= 13102 8
= 13101 1
+ 13085 112
+ 13073 13105
+ 13094 127
+ 13090 13107
+ 13090 1
= 13108 13109
= 13107 1
+ 13084 112
+ 7414 13112
+ 13093 127
+ 1079 13114
= 13115 7397
= 13114 1
+ 13083 112
+ 5 13118
+ 13092 127
+ 17 13120
= 13121 25
+ 13092 1
+ 9198 1
+ 13091 13124
= 13123 13125
* 408 811
* 112 13127
+ 13128 5
+ 13129 1
+ 13128 8
= 13130 13131
all 13132
spec 23 13074 2099
spec 13133 529 13134
spec 13126 112 13135
refl 13119
law 13137
subst 13122 13118 13076 13136 13138
+ 13093 1
+ 17 13123
= 13140 13141
+ 112 8
= 159 13143
all 13144
spec 23 5 2099
spec 13145 13083 13146
spec 13142 112 13147
subst 13117 13119 13077 13139 13148
refl 13113
law 13150
subst 13116 13112 13077 13149 13151
+ 13094 1
+ 1079 13140
= 13153 13154
+ 7402 5
+ 13156 1
+ 7402 8
= 13157 13158
all 13159
spec 23 7414 2099
spec 13160 13084 13161
spec 13155 112 13162
subst 13111 13113 13078 13152 13163
refl 13106
law 13165
subst 13110 13105 13078 13164 13166
+ 13095 1
+ 13090 13153
= 13168 13169
* 17 13127
+ 13171 5
+ 13172 1
+ 13171 8
= 13173 13174
all 13175
spec 23 13073 2099
spec 13176 13085 13177
spec 13170 112 13178
subst 13104 13106 13079 13167 13179
refl 13100
law 13181
subst 13103 13099 13079 13180 13182
+ 13096 1
+ 5 13168
= 13184 13185
spec 23 1 2099
spec 22 13086 13187
spec 13186 112 13188
subst 13098 13100 13080 13183 13189
= 13052 3733
= 13051 1
+ 13072 232
+ 51 13193
* 13 13194
+ 5 17
+ 13089 408
+ 51 13197
* 13196 13198
= 13199 1
+ 13073 7414
+ 1 13201
+ 13202 13084
+ 13090 1079
+ 5 13204
+ 13205 13093
= 13206 1
+ 13201 13084
+ 1 13208
+ 13204 13093
+ 5 13210
= 13211 8
+ 13204 1
+ 13090 7397
= 13213 13214
spec 13176 7414 13177
spec 13215 13084 13216
refl 13209
law 13218
subst 13212 13208 13086 13217 13219
+ 13205 1
+ 5 13213
= 13221 13222
spec 22 13201 13187
spec 13223 13084 13224
subst 13207 13209 13087 13220 13225
* 1 13194
* 5 13194
+ 13227 13228
* 5 13198
* 17 13198
+ 13230 13231
= 13232 1
+ 13202 13228
+ 13205 13231
= 13235 13221
= 13231 1
* 5 51
* 5 13193
+ 13238 13239
* 17 13197
+ 5034 13241
= 13242 1
+ 5 13239
+ 17 13241
= 13245 25
+ 13089 1
* 17 13247
+ 13091 70
= 13248 13249
* 112 8
+ 148 299
= 13251 13252
all 13253
spec 74 5 2099
spec 13254 13072 13255
spec 13250 232 13256
refl 13244
law 13258
subst 13246 13239 13083 13257 13259
+ 1 13241
= 13242 13261
refl 13240
law 13263
subst 13262 13238 5 8476 13264
subst 13243 13244 13084 13260 13265
* 17 216
+ 5034 70
= 13267 13268
spec 13254 51 13255
spec 13269 13193 13270
subst 13237 13240 13084 13266 13271
refl 13234
law 13273
subst 13236 13228 13084 13272 13274
+ 1 13231
= 13232 13276
= 13230 1
* 1 13193
+ 52 13279
* 5 13197
+ 13238 13281
= 13282 1
+ 1 13279
+ 5 13281
= 13285 8
* 5 13247
+ 13090 59
= 13287 13288
spec 74 1 2099
spec 73 13072 13290
spec 13289 232 13291
refl 13284
law 13293
subst 13286 13279 13201 13292 13294
+ 1 13281
= 13282 13296
spec 53 1 2099
refl 13280
law 13299
subst 13297 52 1 13298 13300
subst 13283 13284 13202 13295 13301
* 5 216
+ 13238 59
= 13303 13304
spec 73 51 13290
spec 13305 13193 13306
subst 13278 13280 13202 13302 13307
refl 13229
law 13309
subst 13277 13227 13202 13308 13310
subst 13233 13234 13203 13275 13311
* 13196 1
+ 59 70
= 13313 13314
spec 80 1 2099
spec 79 5 13316
spec 13315 13194 13317
subst 13200 13229 13203 13312 13318
subst 13200 13203 13087 13226 13319
* 13 11652
* 13196 11683
= 13322 13313
= 11683 1
+ 13193 51
+ 13197 51
= 13326 1
+ 51 232
+ 13072 13328
+ 13089 216
+ 51 13247
= 13330 13331
+ 13127 8
+ 13127 1
+ 5 13334
= 13333 13335
all 13336
spec 34 13072 2099
spec 13337 51 13338
spec 13332 232 13339
+ 13072 8783
+ 408 51
+ 13089 13342
= 13343 13247
+ 1 408
= 2794 13345
spec 15 232 2099
spec 13346 51 13347
refl 13341
law 13349
subst 13344 8783 13328 13348 13350
+ 13197 1
+ 13089 2794
= 13352 13353
+ 13127 5
+ 13355 1
= 13356 13333
all 13357
spec 23 13072 2099
spec 13358 232 13359
spec 13354 51 13360
subst 13327 13341 13329 13351 13361
subst 13327 13329 13194 13340 13362
s 13193
= 1 13326
+ 13193 0
s 13366
+ 13197 0
s 13368
= 13369 193
add0 13193
law 13371
refl 13367
law 13373
subst 13370 13366 13193 13372 13374
addS 13193 0
law 13376
subst 13327 13367 13364 13375 13377
refl 13325
law 13379
subst 13365 13325 13364 13378 13380
= 11683 193
= 11682 1
* 3699 232
* 13328 408
= 13385 1
+ 232 13072
spec 13346 13072 13347
+ 12730 13072
* 51 408
+ 13390 13089
+ 1 13089
= 13391 13392
spec 56 232 2099
refl 13389
law 13395
subst 13393 12730 232 13394 13396
* 13328 1
+ 55 6846
= 13398 13399
spec 3725 127 3726
spec 13400 232 13401
subst 13386 13389 13387 13397 13402
subst 13386 13387 13193 13388 13403
= 11682 8533
= 233 1
= 1 8783
= 8783 1
= 8401 193
add0 127
law 13410
refl 3743
law 13412
subst 13409 3742 127 13411 13413
addS 127 0
law 13415
subst 13408 3743 230 13414 13416
refl 3737
law 13418
subst 13407 3737 230 13417 13419
subst 13406 3737 3699 8786 13420
refl 11651
law 13422
subst 13405 230 3699 13421 13423
subst 13383 13384 13193 13404 13424
refl 11652
law 13426
subst 13382 11651 13193 13425 13427
subst 13324 13364 13325 13381 13428
subst 13324 13325 13194 13363 13429
refl 13321
law 13431
subst 13323 11652 13194 13430 13432
= 13051 11688
spec 6630 1 6631
refl 13047
law 13436
subst 13434 8 13 13435 13437
subst 13192 13321 13195 13433 13438
subst 13192 13195 13087 13320 13439
refl 13048
law 13441
subst 13191 13047 13087 13440 13442
subst 13082 13088 13080 13190 13443
subst 13081 13048 13080 13444 13442
+ 13077 13202
+ 9198 127
+ 13091 13447
+ 17 13448
+ 13449 13205
= 13450 1
+ 7414 13076
+ 13073 13452
+ 1 13453
+ 5 13454
+ 1079 13448
+ 13090 13456
+ 5 13457
+ 17 13458
= 13459 1
+ 5 13453
+ 1 13461
+ 17 13457
+ 5 13463
= 13464 8
= 13463 1
+ 5 13452
+ 13073 13467
+ 17 13456
+ 13090 13469
= 13470 13109
+ 17 7397
+ 1079 25
= 13472 13473
+ 5 113
= 13143 13475
all 13476
spec 34 5 2099
spec 13477 7414 13478
spec 13474 13076 13479
refl 13468
law 13481
subst 13471 13467 13078 13480 13482
+ 17 13109
+ 13090 25
= 13484 13485
spec 13477 13073 13478
spec 13486 13452 13487
subst 13466 13468 13079 13483 13488
refl 13462
law 13490
subst 13465 13461 13079 13489 13491
spec 13477 1 13478
spec 32 13453 13493
subst 13460 13462 13080 13492 13494
+ 13076 13202
+ 5 13496
+ 13448 13205
+ 17 13498
= 13499 25
= 13498 1
+ 7414 13075
+ 13073 13502
+ 1 13503
+ 13074 13504
+ 1079 13447
+ 13090 13506
+ 5 13507
+ 13091 13508
= 13509 1
+ 13074 13503
+ 1 13511
+ 13091 13507
+ 5 13513
= 13514 8
= 13513 1
+ 13074 13502
+ 13073 13517
+ 13091 13506
+ 13090 13519
= 13520 13109
+ 13091 7397
+ 13091 1
+ 1079 13523
= 13522 13524
+ 13128 1
+ 5 13526
= 13131 13527
all 13528
spec 34 13074 2099
spec 13529 7414 13530
spec 13525 13075 13531
refl 13518
law 13533
subst 13521 13517 13452 13532 13534
+ 13091 13109
+ 13090 13523
= 13536 13537
spec 13529 13073 13530
spec 13538 13502 13539
subst 13516 13518 13453 13535 13540
refl 13512
law 13542
subst 13515 13511 13453 13541 13543
+ 13091 8
+ 5 13523
= 13545 13546
spec 13529 1 13530
spec 13547 13503 13548
subst 13510 13512 13454 13544 13549
+ 13075 13202
+ 13074 13551
+ 13447 13205
+ 13091 13553
= 13554 13523
= 13553 1
+ 7414 112
+ 13073 13557
+ 1 13558
+ 529 13559
+ 1079 127
+ 13090 13561
+ 5 13562
+ 9198 13563
= 13564 1
+ 529 13558
+ 1 13566
+ 9198 13562
+ 5 13568
= 13569 8
= 13568 1
+ 529 13557
+ 13073 13572
+ 9198 13561
+ 13090 13574
= 13575 13109
+ 9198 7397
+ 1079 13124
= 13577 13578
+ 2859 8
+ 2859 1
+ 5 13581
= 13580 13582
all 13583
spec 34 529 2099
spec 13584 7414 13585
spec 13579 112 13586
refl 13573
law 13588
subst 13576 13572 13502 13587 13589
+ 9198 13109
+ 13090 13124
= 13591 13592
spec 13584 13073 13585
spec 13593 13557 13594
subst 13571 13573 13503 13590 13595
refl 13567
law 13597
subst 13570 13566 13503 13596 13598
+ 9198 8
+ 5 13124
= 13600 13601
spec 13584 1 13585
spec 13602 13558 13603
subst 13565 13567 13504 13599 13604
+ 112 13202
+ 529 13606
+ 127 13205
+ 9198 13608
= 13609 13124
= 13608 1
+ 112 13201
+ 1 13612
+ 127 13204
+ 5 13614
= 13615 8
= 13614 1
+ 112 7414
+ 13073 13618
+ 127 1079
+ 13090 13620
= 13621 13109
spec 3734 7414 3735
refl 13619
law 13624
subst 13622 13618 13557 13623 13625
+ 127 13109
+ 13090 128
= 13627 13628
+ 232 8
+ 5 1380
= 13630 13631
all 13632
spec 34 112 2099
spec 13633 13073 13634
spec 13629 7414 13635
subst 13617 13619 13558 13626 13636
refl 13613
law 13638
subst 13616 13612 13558 13637 13639
spec 13633 1 13634
spec 8777 13201 13641
subst 13611 13613 13559 13640 13642
refl 13607
law 13644
subst 13610 13606 13559 13643 13645
+ 13447 1
+ 9198 128
= 13647 13648
+ 2859 5
+ 13650 1
= 13651 13580
all 13652
spec 23 529 2099
spec 13653 112 13654
spec 13649 13202 13655
subst 13556 13607 13560 13646 13656
subst 13556 13560 13504 13605 13657
refl 13552
law 13659
subst 13555 13551 13504 13658 13660
+ 13448 1
+ 13091 13647
= 13662 13663
spec 13133 13075 13134
spec 13664 13202 13665
subst 13501 13552 13505 13661 13666
subst 13501 13505 13454 13550 13667
refl 13497
law 13669
subst 13500 13496 13454 13668 13670
+ 13449 1
+ 17 13662
= 13672 13673
spec 13145 13076 13146
spec 13674 13202 13675
subst 13451 13497 13455 13671 13676
subst 13451 13455 13080 13495 13677
+ 13077 12217
+ 13449 13064
= 13680 13672
= 13064 1
* 13194 1
* 13198 5
= 13684 1
* 13193 1
+ 55 13686
* 13197 5
+ 393 13688
= 13689 1
+ 1 13686
+ 5 13688
= 13692 8
= 13688 1
* 13072 1
+ 13695 6846
* 13089 5
+ 13697 4698
= 13698 1
+ 13073 6846
+ 13090 4698
= 13701 13109
* 408 1
= 13703 8533
spec 66 232 2099
spec 13704 1 13705
refl 13700
law 13707
subst 13702 6846 7414 13706 13708
+ 1 4698
= 13698 13710
= 13697 1
* 127 7414
* 232 1079
= 13714 1
* 3557 232
* 529 1
* 5 6846
= 13717 13718
spec 85 127 8660
spec 13719 232 13720
* 3556 232
* 3425 408
= 13723 8533
= 6846 7414
spec 66 127 2099
spec 13725 1 13726
refl 13722
law 13728
subst 13724 3556 3557 13727 13729
= 1 13723
* 4698 1
* 408 59
= 13732 13733
all 13734
spec 86 127 2099
spec 13735 1 13736
spec 8674 232 13737
subst 13731 13722 13713 13738 13729
subst 13715 13722 13716 13730 13739
subst 13715 13716 13073 13721 13740
* 127 6846
* 232 4698
= 13743 6846
refl 13742
law 13745
subst 13744 6846 7414 13706 13746
* 13089 1
* 232 13703
= 13748 13749
spec 13735 232 13736
spec 13750 1 13751
subst 13712 13742 13713 13747 13752
subst 13712 13713 13073 13741 13753
refl 13696
law 13755
subst 13711 13695 13073 13754 13756
subst 13699 13700 13201 13709 13757
* 13197 1
+ 13748 13703
= 13759 13760
* 13355 1
* 13127 1
+ 13763 59
= 13762 13764
all 13765
spec 80 13072 2099
spec 13766 232 13767
spec 13761 1 13768
subst 13694 13696 13201 13758 13769
refl 13691
law 13771
subst 13693 13686 13201 13770 13772
+ 1 13688
= 13689 13774
refl 13687
law 13776
subst 13775 55 1 3372 13777
subst 13690 13691 13202 13773 13778
* 13198 1
+ 55 13759
= 13780 13781
spec 3725 13193 3726
spec 13782 1 13783
subst 13685 13687 13202 13779 13784
= 13064 64
subst 13786 11652 13194 13430 13067
subst 13682 13683 13202 13785 13787
refl 13679
law 13789
subst 13681 12217 13202 13788 13790
+ 1 13064
= 13070 13792
= 13061 1
= 13061 3733
= 13060 1
= 13060 70
refl 13054
law 13798
subst 13797 11652 13194 13430 13799
subst 13796 13228 13084 13272 13800
refl 13055
law 13802
subst 13795 13054 13084 13801 13803
subst 13794 13112 13077 13149 13804
+ 13055 12217
refl 13806
law 13807
subst 13793 13055 13077 13805 13808
subst 13071 13679 13446 13791 13809
subst 13071 13446 13080 13678 13810
subst 13071 13080 13048 13445 13811
subst 13063 12217 17 13069 13812
subst 13053 13055 408 13059 13813
mp 13049 13050 13814
intro 13815
mp 13046 2099 13816
intro 13817
gen 13818
mp 13040 2099 13819
intro 13820
dne 13821
mp 13037 2099 13822
intro 13823
gen 13824
mp 762 13032 13825
intro 13826
dne 13827
mp 776 13026 13828
intro 13829
intro 13830
intro 13831
gen 13832
gen 13833
gen 13834
gen 13835
gen 13836
mp 786 13019 13837
intro 13838
* 452 260
+ 112 13840
= 13841 1
* 1 1860
* 1 6506
* 112 112
* 17 13845
* 1 13846
+ 17 6506
+ 5 13848
+ 13847 13849
+ 13844 13850
+ 13843 13851
+ 64 13852
* 5 260
+ 13854 112
* 13855 230
+ 13856 17
= 1 13857
= 13857 1
+ 13847 13848
+ 13844 13860
+ 13843 13861
+ 64 13862
+ 13863 5
* 5 3549
* 112 127
* 5 13866
* 127 127
* 112 13868
* 5 13869
+ 112 13866
+ 13870 13871
+ 13867 13872
+ 13865 13873
+ 2018 13874
+ 13875 17
= 13876 1
+ 13862 5
+ 64 13878
+ 13874 17
+ 2018 13880
= 13881 6505
= 13880 1
+ 13861 5
+ 13843 13884
+ 13873 17
+ 13865 13886
+ 13865 1
= 13887 13888
= 13886 1
+ 13860 5
+ 13844 13891
+ 13872 17
+ 13867 13893
+ 13867 1
= 13894 13895
= 13893 1
+ 13848 5
+ 13847 13898
+ 13871 17
+ 13870 13900
+ 13870 1
= 13901 13902
= 13900 1
+ 5 6506
+ 17 13905
+ 112 25
+ 17 113
= 13907 13908
spec 8778 5 8779
spec 13909 6506 13910
+ 6506 5
+ 17 13912
+ 13866 17
+ 112 13914
= 13915 113
+ 13866 1
+ 1 13866
= 13917 13918
spec 15 6506 2099
spec 13919 5 13920
refl 13913
law 13922
subst 13916 13912 13905 13921 13923
+ 13871 1
+ 112 13917
= 13925 13926
spec 8795 6506 8796
spec 13927 5 13928
subst 13904 13913 13906 13924 13929
subst 13904 13906 13849 13911 13930
refl 13899
law 13932
subst 13903 13898 13849 13931 13933
+ 13872 1
+ 13870 13925
= 13935 13936
* 232 232
* 127 13938
* 17 13939
+ 13940 5
+ 13941 1
+ 13940 8
= 13942 13943
all 13944
spec 23 13847 2099
spec 13945 13848 13946
spec 13937 5 13947
subst 13897 13899 13850 13934 13948
refl 13892
law 13950
subst 13896 13891 13850 13949 13951
+ 13873 1
+ 13867 13935
= 13953 13954
* 17 13072
+ 13956 5
+ 13957 1
+ 13956 8
= 13958 13959
all 13960
spec 23 13844 2099
spec 13961 13860 13962
spec 13955 5 13963
subst 13890 13892 13851 13952 13964
refl 13885
law 13966
subst 13889 13884 13851 13965 13967
+ 13874 1
+ 13865 13953
= 13969 13970
* 17 1039
+ 13972 5
+ 13973 1
+ 13972 8
= 13974 13975
all 13976
spec 23 13843 2099
spec 13977 13861 13978
spec 13971 5 13979
subst 13883 13885 13852 13968 13980
refl 13879
law 13982
subst 13882 13878 13852 13981 13983
+ 13875 1
+ 2018 13969
= 13985 13986
+ 13912 1
+ 6506 8
= 13988 13989
all 13990
spec 23 64 2099
spec 13991 13862 13992
spec 13987 5 13993
subst 13877 13879 13853 13984 13994
= 13857 42
= 13856 1
+ 13844 17
+ 64 13998
* 13999 3697
+ 13867 112
+ 2018 14001
* 14002 3699
= 14003 1
+ 64 13843
+ 14005 13861
+ 2018 13865
+ 14007 1
+ 2018 13888
= 14008 14009
spec 13991 13843 13992
spec 14010 13861 14011
* 64 3697
* 13998 3697
+ 14013 14014
* 2018 3699
* 14001 3699
+ 14016 14017
= 14018 1
+ 14005 14014
+ 14007 14017
= 14021 14008
= 14017 1
+ 13844 13847
+ 14024 13848
+ 13867 13870
+ 14026 1
+ 13867 13902
= 14027 14028
spec 13961 13847 13962
spec 14029 13848 14030
* 13844 3697
* 17 3697
+ 14032 14033
* 13867 3699
* 112 3699
+ 14035 14036
= 14037 1
+ 14024 14033
+ 14026 14036
= 14040 14027
= 14036 1
+ 5034 6506
+ 5036 13866
= 14044 13918
refl 14043
law 14046
subst 14045 5034 17 5042 14047
spec 5054 112 5060
subst 14042 14043 13848 14048 14049
refl 14039
law 14051
subst 14041 14033 13848 14050 14052
+ 1 14036
= 14037 14054
= 14035 1
* 13844 51
* 13844 112
+ 14057 14058
* 13867 51
* 13867 127
+ 14060 14061
= 14062 1
+ 13844 14058
+ 13867 14061
= 14065 13895
= 14061 1
* 6506 112
* 1 14068
* 13866 127
* 5 14070
= 14071 59
* 13866 1
* 112 3556
= 14073 14074
all 8671
spec 86 17 2099
spec 14076 112 14077
spec 14075 112 14078
refl 14069
law 14080
subst 14072 14068 13846 14079 14081
* 13867 1
* 5 14073
= 14083 14084
spec 85 6506 8660
spec 14085 112 14086
subst 14067 14069 13847 14082 14087
refl 14064
law 14089
subst 14066 14058 13847 14088 14090
+ 1 14061
= 14062 14092
spec 53 13844 2099
refl 14059
law 14095
subst 14093 14057 13844 14094 14096
subst 14063 14064 14024 14091 14097
* 13867 216
+ 14060 14083
= 14099 14100
* 13956 8
* 13956 5
* 13956 1
+ 14103 14104
= 14102 14105
all 14106
spec 74 13844 2099
spec 14107 51 14108
spec 14101 112 14109
subst 14056 14059 14024 14098 14110
refl 14034
law 14112
subst 14055 14032 14024 14111 14113
subst 14038 14039 14025 14053 14114
* 14001 1
+ 14083 299
= 14116 14117
* 13957 1
+ 14104 59
= 14119 14120
all 14121
spec 80 13844 2099
spec 14122 17 14123
spec 14118 3697 14124
subst 14023 14034 14025 14115 14125
subst 14023 14025 13861 14031 14126
refl 14020
law 14128
subst 14022 14014 13861 14127 14129
+ 1 14017
= 14018 14131
= 14016 1
* 64 51
* 64 112
+ 14134 14135
* 2018 51
* 2018 127
+ 14137 14138
= 14139 1
+ 64 14135
+ 2018 14138
= 14142 6505
* 2018 1
* 5 70
= 14144 14145
spec 85 5 8660
spec 14146 112 14147
refl 14141
law 14149
subst 14143 14135 13843 14148 14150
+ 1 14138
= 14139 14152
spec 53 64 2099
refl 14136
law 14155
subst 14153 14134 64 14154 14156
subst 14140 14141 14005 14151 14157
* 2018 216
+ 14137 14144
= 14159 14160
* 6506 8
* 6506 5
* 6506 1
+ 14163 14164
= 14162 14165
all 14166
spec 74 64 2099
spec 14167 51 14168
spec 14161 112 14169
subst 14133 14136 14005 14158 14170
refl 14015
law 14172
subst 14132 14013 14005 14171 14173
subst 14019 14020 14006 14130 14174
* 14002 1
+ 14144 14116
= 14176 14177
* 13912 1
+ 14164 59
= 14179 14180
all 14181
spec 80 64 2099
spec 14182 13998 14183
spec 14178 3697 14184
subst 14004 14015 14006 14175 14185
subst 14004 14006 13863 14012 14186
* 13999 253
* 14002 230
= 14189 14176
refl 14188
law 14191
subst 14190 253 3697 3756 14192
* 1 230
= 13856 14194
= 13855 1
+ 64 13844
+ 14197 17
+ 2018 13867
+ 14199 1
+ 2018 13895
= 14200 14201
spec 13991 13844 13992
spec 14202 17 14203
= 13855 6608
= 13854 1
* 1 13905
* 5 25
+ 2018 59
= 14208 14209
spec 73 5 13290
spec 14210 6506 14211
= 13854 59
= 260 1
= 260 42
spec 3558 17 3559
refl 742
law 14217
subst 14215 654 6506 14216 14218
subst 14214 13912 13905 13921 14219
refl 745
law 14221
subst 14213 742 13905 14220 14222
subst 14206 14207 14197 14212 14223
refl 746
law 14225
subst 14205 745 14197 14224 14226
subst 14196 14198 13999 14204 14227
refl 747
law 14229
subst 14195 746 13999 14228 14230
subst 13997 14188 14000 14193 14231
subst 13997 14000 13863 14187 14232
refl 748
law 14234
subst 13996 747 13863 14233 14235
subst 13859 13864 13853 13995 14236
subst 13858 748 13853 14237 14235
+ 13847 13905
+ 13844 14239
+ 13843 14240
+ 64 14241
+ 17 14242
+ 17 13866
+ 13870 14244
+ 13867 14245
+ 13865 14246
+ 2018 14247
+ 112 14248
= 14249 1
+ 17 14241
+ 64 14251
+ 112 14247
+ 2018 14253
= 14254 6505
= 14253 1
+ 17 14240
+ 13843 14257
+ 112 14246
+ 13865 14259
= 14260 13888
= 14259 1
+ 17 14239
+ 13844 14263
+ 112 14245
+ 13867 14265
= 14266 13895
= 14265 1
+ 13847 13906
+ 112 14244
+ 13870 14270
= 14271 13902
refl 14269
law 14273
subst 14272 13906 13849 13911 14274
+ 112 13902
+ 13870 113
= 14276 14277
spec 8778 13847 8779
spec 14278 13905 14279
subst 14268 14269 13850 14275 14280
refl 14264
law 14282
subst 14267 14263 13850 14281 14283
+ 112 13895
+ 13867 113
= 14285 14286
spec 8778 13844 8779
spec 14287 14239 14288
subst 14262 14264 13851 14284 14289
refl 14258
law 14291
subst 14261 14257 13851 14290 14292
+ 112 13888
+ 13865 113
= 14294 14295
spec 8778 13843 8779
spec 14296 14240 14297
subst 14256 14258 13852 14293 14298
refl 14252
law 14300
subst 14255 14251 13852 14299 14301
+ 112 6505
+ 2018 113
= 14303 14304
spec 8778 64 8779
spec 14305 14241 14306
subst 14250 14252 13853 14302 14307
= 13841 113
= 13840 1
+ 1 1183
+ 51 14311
* 14312 13905
+ 5 482
+ 51 14314
* 14315 14244
= 14316 1
+ 13843 14024
+ 64 14318
+ 13905 14319
+ 13865 14026
+ 2018 14321
+ 14244 14322
= 14323 1
+ 13847 6506
+ 13844 14325
+ 13843 14326
+ 64 14327
+ 5 14328
+ 13870 13866
+ 13867 14330
+ 13865 14331
+ 2018 14332
+ 17 14333
= 14334 1
+ 5 14327
+ 64 14336
+ 17 14332
+ 2018 14338
= 14339 6505
= 14338 1
+ 5 14326
+ 13843 14342
+ 17 14331
+ 13865 14344
= 14345 13888
= 14344 1
+ 5 14325
+ 13844 14348
+ 17 14330
+ 13867 14350
= 14351 13895
+ 17 13902
+ 13870 25
= 14353 14354
spec 13477 13847 13478
spec 14355 6506 14356
refl 14349
law 14358
subst 14352 14348 14239 14357 14359
+ 17 13895
+ 13867 25
= 14361 14362
spec 13477 13844 13478
spec 14363 14325 14364
subst 14347 14349 14240 14360 14365
refl 14343
law 14367
subst 14346 14342 14240 14366 14368
+ 17 13888
+ 13865 25
= 14370 14371
spec 13477 13843 13478
spec 14372 14326 14373
subst 14341 14343 14241 14369 14374
refl 14337
law 14376
subst 14340 14336 14241 14375 14377
+ 17 6505
+ 2018 25
= 14379 14380
spec 13477 64 13478
spec 14381 14327 14382
subst 14335 14337 14242 14378 14383
+ 6506 14319
+ 5 14385
+ 13866 14322
+ 17 14387
= 14388 25
= 14387 1
+ 6506 14318
+ 64 14391
+ 13866 14321
+ 2018 14393
= 14394 6505
= 14393 1
+ 6506 14024
+ 13843 14397
+ 13866 14026
+ 13865 14399
= 14400 13888
= 14399 1
+ 6506 13847
+ 13844 14403
+ 13866 13870
+ 13867 14405
= 14406 13895
spec 13919 13847 13920
refl 14404
law 14409
subst 14407 14403 14325 14408 14410
+ 13866 13895
+ 13867 13917
= 14412 14413
+ 13072 8
+ 13072 1
+ 5 14416
= 14415 14417
all 14418
spec 34 6506 2099
spec 14419 13844 14420
spec 14414 13847 14421
subst 14402 14404 14326 14411 14422
refl 14398
law 14424
subst 14401 14397 14326 14423 14425
+ 13866 13888
+ 13865 13917
= 14427 14428
spec 14419 13843 14420
spec 14429 14024 14430
subst 14396 14398 14327 14426 14431
refl 14392
law 14433
subst 14395 14391 14327 14432 14434
+ 13866 6505
+ 2018 13917
= 14436 14437
spec 14419 64 14420
spec 14438 14318 14439
subst 14390 14392 14328 14435 14440
refl 14386
law 14442
subst 14389 14385 14328 14441 14443
+ 14244 1
+ 17 13917
= 14445 14446
spec 13145 6506 13146
spec 14447 14319 14448
subst 14324 14386 14329 14444 14449
subst 14324 14329 14242 14384 14450
* 51 13905
* 14311 13905
+ 14452 14453
* 51 14244
* 14314 14244
+ 14455 14456
= 14457 1
+ 13905 14453
+ 14244 14456
= 14460 14445
= 14456 1
+ 13843 13847
+ 14197 14463
+ 13865 13870
+ 14199 14465
= 14466 1
+ 13844 14463
+ 64 14468
+ 13867 14465
+ 2018 14470
= 14471 6505
+ 13867 13888
+ 13865 13895
= 14473 14474
+ 13956 1
+ 5 14476
= 13959 14477
all 14478
spec 34 13844 2099
spec 14479 13843 14480
spec 14475 13847 14481
refl 14469
law 14483
subst 14472 14468 14318 14482 14484
spec 14202 14463 14203
subst 14467 14469 14319 14485 14486
* 1183 13905
+ 14207 14488
* 5 14244
* 482 14244
+ 14490 14491
= 14492 1
+ 14197 14488
+ 14199 14491
= 14495 14200
= 14491 1
* 1183 5
* 1183 6506
+ 14498 14499
* 482 17
* 482 13866
+ 14501 14502
= 14503 1
+ 13843 14499
+ 13865 14502
= 14506 13888
= 14502 1
* 112 6506
* 1 14509
* 127 13866
* 5 14511
= 14512 59
= 14511 1
* 654 112
* 259 127
= 14516 3557
refl 14515
law 14518
subst 14517 654 6506 14216 14519
= 1 14516
* 259 1
* 127 299
= 14522 14523
spec 8675 17 8676
spec 14524 112 14525
subst 14521 14515 14509 14526 14519
subst 14514 14515 14068 14520 14527
subst 14514 14068 13846 14079 14528
refl 14510
law 14530
subst 14513 14509 13846 14529 14531
spec 8659 6506 8661
subst 14508 14510 13847 14532 14533
refl 14505
law 14535
subst 14507 14499 13847 14534 14536
+ 1 14502
= 14503 14538
= 14501 1
* 1 148
* 5 146
= 14542 59
refl 14541
law 14544
subst 14543 148 1860 3560 14545
spec 8659 5 8661
subst 14540 14541 13843 14546 14547
refl 14500
law 14549
subst 14539 14498 13843 14548 14550
subst 14504 14505 14463 14537 14551
* 482 25
+ 14501 8657
= 14553 14554
* 2732 8
* 2732 5
* 2732 1
+ 14557 14558
= 14556 14559
all 14560
spec 74 1183 2099
spec 14561 5 14562
spec 14555 6506 14563
subst 14497 14500 14463 14552 14564
refl 14494
law 14566
subst 14496 14488 14463 14565 14567
+ 1 14491
= 14492 14569
refl 14489
law 14571
subst 14570 14207 14197 14212 14572
subst 14493 14494 14464 14568 14573
* 14314 1
+ 59 8657
= 14575 14576
spec 79 1183 13316
spec 14577 13905 14578
subst 14462 14489 14464 14574 14579
subst 14462 14464 14319 14487 14580
refl 14459
law 14582
subst 14461 14453 14319 14581 14583
+ 1 14456
= 14457 14585
= 14455 1
* 51 6506
+ 393 14588
* 51 13866
+ 3321 14590
= 14591 1
+ 5 14588
+ 17 14590
= 14594 25
spec 56 6506 2099
refl 14593
law 14597
subst 14595 14588 6506 14596 14598
+ 1 14590
= 14591 14600
refl 14589
law 14602
subst 14601 393 5 3713 14603
subst 14592 14593 13905 14599 14604
* 51 25
+ 3321 55
= 14606 14607
* 51 8
+ 393 55
= 14609 14610
all 14611
spec 74 51 2099
spec 14612 5 14613
spec 14608 6506 14614
subst 14587 14589 13905 14605 14615
refl 14454
law 14617
subst 14586 14452 13905 14616 14618
subst 14458 14459 14320 14584 14619
* 14315 1
+ 55 14575
= 14621 14622
spec 3725 14311 3726
spec 14623 13905 14624
subst 14317 14454 14320 14620 14625
subst 14317 14320 14242 14451 14626
* 14312 742
* 14315 260
= 14629 14621
refl 14628
law 14631
subst 14630 742 13905 14220 14632
* 1 260
= 13840 14634
= 452 1
+ 14311 51
+ 14314 51
= 14638 1
+ 51 1183
+ 1 14640
+ 5 216
+ 51 8
= 14642 14643
spec 34 1 2099
spec 33 51 14645
spec 14644 1183 14646
+ 1183 51
+ 1 14648
+ 482 51
+ 5 14650
= 14651 8
+ 1 482
= 2727 14653
spec 15 1183 2099
spec 14654 51 14655
refl 14649
law 14657
subst 14652 14648 14640 14656 14658
+ 14314 1
+ 5 2727
= 14660 14661
spec 22 1183 13187
spec 14662 51 14663
subst 14639 14649 14641 14659 14664
subst 14639 14641 14312 14647 14665
s 14311
= 1 14638
+ 14311 0
s 14669
+ 14314 0
s 14671
= 14672 193
add0 14311
law 14674
refl 14670
law 14676
subst 14673 14669 14311 14675 14677
addS 14311 0
law 14679
subst 14639 14670 14667 14678 14680
refl 14637
law 14682
subst 14668 14637 14667 14681 14683
= 452 193
= 238 1
* 3697 1
* 3699 5
= 14688 1
+ 55 299
+ 393 269
= 14691 1
+ 1 299
+ 5 269
= 14694 8
refl 14693
law 14696
subst 14695 299 1183 8664 14697
+ 1 269
= 14691 14699
refl 14690
law 14701
subst 14700 55 1 3372 14702
subst 14692 14693 14311 14698 14703
spec 3720 1 3727
subst 14689 14690 14311 14704 14705
= 238 64
refl 611
law 14708
subst 14707 253 3697 3756 14709
subst 14686 14687 14311 14706 14710
refl 741
law 14712
subst 14685 611 14311 14711 14713
subst 14636 14667 14637 14684 14714
subst 14636 14637 14312 14666 14715
refl 743
law 14717
subst 14635 741 14312 14716 14718
subst 14310 14628 14313 14633 14719
subst 14310 14313 14242 14627 14720
refl 744
law 14722
subst 14309 743 14242 14721 14723
subst 13842 14243 13853 14308 14724
subst 13842 13853 748 14238 14725
gen 14726
gen 14727
gen 14728
gen 14729
mp 753 13839 14730
intro 14731
imp 317 12617
all 14733
imp 14734 89
all 14735
imp 14736 89
imp 204 14737
all 14738
spec 14738 1 2099
mp 92 14740 3310
intro 14741
imp 610 12617
all 14743
imp 14744 89
all 14745
imp 14746 89
imp 226 14747
imp 14738 14748
all 14749
= 7 0
imp 14751 89
all 14752
imp 14753 89
imp 14754 731
all 14755
imp 14756 89
all 14757
imp 14758 89
imp 97 14759
ind 14738
* 6 112
s 14762
* 14763 1
* 414 0
s 14765
= 14764 14766
imp 14767 89
all 14768
imp 14769 89
imp 14754 14770
all 14771
spec 14757 0 2099
spec 181 1 2099
imp 97 186
imp 528 14775
spec 3337 0 3339
spec 14776 1 14777
mp 14754 14778 2099
mp 97 14779 4573
mp 180 14774 14780
intro 14781
dne 14782
intro 14783
gen 14784
mp 14772 14773 14785
intro 14786
intro 14787
mp 14760 14761 14788
spec 12176 5 12177
mp 102 14790 12179
mp 226 14791 2099
mp 204 2099 14792
* 11683 17
s 14794
= 12627 14795
imp 14796 89
all 14797
imp 14798 89
imp 7182 14799
all 14800
imp 14801 89
all 14802
imp 14803 89
* 685 5
= 14805 12818
imp 14806 89
all 14807
imp 14808 89
imp 14809 89
all 14810
* 806 5
= 14812 12829
imp 14813 89
all 14814
imp 14815 89
imp 14816 89
all 14817
imp 14818 89
imp 1523 14819
imp 5505 14820
imp 11681 14821
imp 1366 14822
imp 4019 11727
imp 220 14824
all 14825
* 933 5
s 12854
= 14827 14828
imp 14829 89
all 14830
imp 14831 89
imp 14832 89
all 14833
imp 14834 89
imp 226 14835
imp 5667 14836
imp 14826 14837
imp 4051 14838
all 14839
= 59 428
imp 14841 89
all 14842
imp 14843 89
imp 669 14844
imp 220 14845
all 14846
* 965 5
* 10980 1
s 14849
= 14848 14850
imp 14851 89
all 14852
imp 14853 89
imp 14854 89
all 14855
imp 14856 89
imp 226 14857
imp 680 14858
imp 14847 14859
imp 4129 14860
all 14861
all 14862
spec 701 112 2099
spec 14863 17 14864
spec 14840 17 14865
spec 14823 5 14866
mp 665 14867 2099
mp 676 14868 2099
mp 6295 14869 6323
mp 298 14870 2099
* 12959 17
s 14872
= 12987 14873
imp 14874 89
all 14875
imp 14876 89
imp 7197 14877
all 14878
imp 14879 89
all 14880
imp 14881 89
= 7 1031
imp 14883 89
all 14884
imp 14885 89
* 11927 1
* 11958 17
s 14888
= 14887 14889
imp 14890 89
all 14891
imp 14892 89
imp 14886 14893
all 14894
imp 14895 89
all 14896
imp 14897 89
* 127 14873
+ 14899 17
* 12959 14900
s 14901
= 12987 14902
imp 14903 89
all 14904
imp 14905 89
imp 7197 14906
all 14907
* 17 12818
+ 14909 1
spec 14896 14910 2099
* 965 1
= 14912 5
imp 14913 89
all 14914
imp 14915 89
s 13064
* 12676 14917
* 112 14917
+ 14919 5
* 11683 14920
s 14921
= 1 14902
* 12959 1
s 14924
* 127 14925
+ 14926 1
* 12959 14927
s 14928
* 12961 14925
= 14929 14930
* 11958 1
s 14932
* 5 14933
+ 14934 1
* 11958 14935
s 14936
* 11958 5
s 14938
* 14939 14933
= 14937 14940
all 14941
spec 712 11683 2099
spec 14942 112 14943
spec 14931 5 14944
refl 14922
law 14946
subst 14923 14922 14918 14945 14947
imp 6789 89
* 12961 14873
= 12987 14950
imp 14951 89
all 14952
imp 14953 89
* 11958 232
s 14955
= 14912 14956
imp 14957 89
all 14958
imp 14959 89
* 14956 5
= 14912 14961
imp 14962 89
all 14963
imp 14964 89
imp 14960 14965
= 12911 17
imp 14967 89
all 14968
imp 14969 89
= 12911 69
imp 14971 89
all 14972
imp 14973 89
imp 14970 14974
all 14975
* 193 408
s 14977
spec 584 14978 2099
spec 14976 12676 14979
spec 14966 14917 14980
= 14887 14956
imp 14982 89
all 14983
imp 14984 89
imp 4283 14985
spec 14986 1 2099
spec 210 1 2099
spec 209 127 14988
spec 587 1 2099
spec 586 127 14990
mp 7197 14991 2099
mp 1435 14989 14992
mp 14949 14993 2099
mp 268 14987 14994
mp 12991 14981 14995
mp 14954 2099 14996
intro 14997
* 11958 112
s 14999
* 14956 15000
= 14887 15001
imp 15002 89
all 15003
imp 15004 89
subst 1726 1 127 2099 2310
* 1031 428
s 15007
* 15008 1
= 15009 5
imp 15010 89
all 15011
imp 15012 89
* 14917 12676
= 1 14950
* 12961 1
* 1 12961
= 15016 15017
spec 66 12676 2099
spec 15018 14917 15019
refl 14918
law 15021
subst 15015 14918 15014 15020 15022
* 10950 1
= 15024 14873
imp 15025 89
all 15026
imp 15027 89
= 15009 15000
imp 15029 89
all 15030
imp 15031 89
* 15000 5
= 15009 15033
imp 15034 89
all 15035
imp 15036 89
imp 15032 15037
* 2619 970
s 15039
* 15040 1
= 15041 17
imp 15042 89
all 15043
imp 15044 89
= 15041 69
imp 15046 89
all 15047
imp 15048 89
imp 15045 15049
all 15050
spec 584 10921 2099
spec 15051 14917 15052
spec 15038 12676 15053
* 10921 17
= 15055 14917
spec 15026 17 2099
mp 15056 15057 2099
intro 15058
mp 15028 15054 15059
subst 15013 15014 14918 15023 15060
subst 15005 127 1 15006 15061
mp 14954 2099 15062
intro 15063
mp 14949 14998 15064
intro 15065
dne 15066
subst 14916 14918 14922 14948 15067
intro 15068
gen 15069
mp 14908 14911 15070
intro 15071
mp 14898 2099 15072
intro 15073
gen 15074
mp 14808 2099 15075
intro 15076
dne 15077
mp 14882 2099 15078
intro 15079
gen 15080
mp 14811 14871 15081
intro 15082
dne 15083
mp 14804 2099 15084
intro 15085
gen 15086
mp 14736 14793 15087
intro 15088
dne 15089
intro 15090
intro 15091
gen 15092
mp 14750 14789 15093
mp 14739 14742 15094
intro 15095
intro 15096
gen 15097
gen 15098
mp 740 14732 15099
intro 15100
* 17 3511
+ 15102 5
* 112 15103
s 15104
= 15105 1
* 17 17
* 5 15107
* 1 15108
+ 3334 2018
+ 15109 15110
+ 51 15111
s 654
* 15113 3511
= 1 15114
= 15114 1
+ 51 2018
+ 51 3334
* 15117 15118
+ 51 6506
* 15120 3545
= 15121 1
+ 15109 2018
+ 15118 15123
* 5 13846
+ 15125 6506
+ 3545 15126
= 15127 1
+ 3334 15123
+ 51 15129
+ 1860 15126
+ 51 15131
= 15132 216
+ 15125 1
+ 1860 15134
+ 1860 1
+ 15125 15136
= 15135 15137
+ 3549 8
+ 5 3550
= 15139 15140
all 15141
spec 34 3334 2099
spec 15142 15109 15143
spec 15138 2018 15144
refl 15130
law 15146
subst 15133 15129 15111 15145 15147
+ 3545 1
+ 51 15136
= 15149 15150
+ 3721 1
= 15152 14643
all 15153
spec 23 51 2099
spec 15154 3334 15155
spec 15151 15123 15156
subst 15128 15130 15112 15148 15157
* 51 15118
* 2018 15118
+ 15159 15160
* 51 3545
* 6506 3545
+ 15162 15163
= 15164 1
+ 15118 15160
+ 3545 15163
= 15167 15149
= 15163 1
+ 2018 15109
spec 6509 15109 6510
* 2018 3334
+ 14137 15172
* 6506 51
* 6506 1860
+ 15174 15175
= 15176 1
+ 2018 15172
+ 6506 15175
= 15179 6507
= 15175 1
* 1 15107
* 5 15182
* 5 13845
* 17 15184
= 15185 1
* 64 15107
spec 14146 15107 14147
* 59 15107
* 69 13845
* 1 13845
= 15190 15191
spec 66 5 2099
spec 3451 1 15193
refl 15189
law 15195
subst 15192 59 64 15194 15196
= 1 15190
* 148 1
* 112 59
= 15199 15200
all 15201
spec 86 5 2099
spec 15202 1 15203
spec 84 15107 15204
subst 15198 15189 15183 15205 15196
subst 15186 15189 15187 15197 15206
subst 15186 15187 15109 15188 15207
* 17 3334
* 5 15209
* 112 1860
* 17 15211
= 15212 70
= 15211 1
* 3334 17
* 1860 1
* 5 299
= 15216 15217
spec 85 17 8660
spec 15218 17 15219
* 70 17
* 148 112
= 15222 1183
refl 15221
law 15224
subst 15223 70 3334 3458 15225
= 1 15222
spec 14076 1 14077
spec 15201 17 15228
subst 15227 15221 15209 15229 15225
subst 15214 15221 15215 15226 15230
subst 15214 15215 15182 15220 15231
refl 15210
law 15233
subst 15213 15209 15182 15232 15234
* 17 299
= 14164 15236
spec 15202 17 15203
spec 15237 3334 15238
subst 15181 15210 15183 15235 15239
subst 15181 15183 15109 15208 15240
refl 15178
law 15242
subst 15180 15172 15109 15241 15243
+ 1 15175
= 15176 15245
spec 53 2018 2099
refl 15173
law 15248
subst 15246 14137 2018 15247 15249
subst 15177 15178 15170 15244 15250
* 6506 216
+ 15174 14164
= 15252 15253
* 13866 8
* 13866 5
+ 15256 14073
= 15255 15257
all 15258
spec 74 2018 2099
spec 15259 51 15260
spec 15254 3334 15261
subst 15169 15173 15170 15251 15262
subst 15169 15170 15123 15171 15263
refl 15166
law 15265
subst 15168 15160 15123 15264 15266
+ 1 15163
= 15164 15268
= 15162 1
* 51 51
* 51 3334
+ 15271 15272
* 51 1860
+ 15271 15274
= 15275 1
+ 51 15272
+ 51 15274
= 15278 216
spec 56 3334 2099
refl 15277
law 15281
subst 15279 15272 3334 15280 15282
+ 1 15274
= 15275 15284
spec 56 51 2099
refl 15273
law 15287
subst 15285 15271 51 15286 15288
subst 15276 15277 15118 15283 15289
* 51 216
+ 15271 55
= 15291 15292
spec 14612 51 14613
spec 15293 3334 15294
subst 15270 15273 15118 15290 15295
refl 15161
law 15297
subst 15269 15159 15118 15296 15298
subst 15165 15166 15124 15267 15299
* 15120 1
+ 55 14164
= 15301 15302
spec 3725 2018 3726
spec 15303 15118 15304
subst 15122 15161 15124 15300 15305
subst 15122 15124 15112 15158 15306
* 15117 703
* 15120 3511
= 15309 15301
= 3511 1
+ 3334 51
+ 1 1860
= 15136 15313
spec 15 3334 2099
spec 15314 51 15315
s 3334
= 1 3548
= 3548 1
+ 3334 0
s 15320
= 3571 193
add0 3334
law 15323
refl 15321
law 15325
subst 15322 15320 3334 15324 15326
addS 3334 0
law 15328
subst 15319 15321 15317 15327 15329
refl 15312
law 15331
subst 15318 15312 15317 15330 15332
= 3511 193
refl 703
law 15335
subst 15334 70 3334 3458 15336
subst 15311 15317 15312 15333 15337
subst 15311 15312 15118 15316 15338
refl 15308
law 15340
subst 15310 703 15118 15339 15341
* 1 3511
= 15114 15343
= 15113 1
+ 2018 51
spec 6509 51 6510
s 2018
+ 6506 51
= 1 15349
= 15349 1
+ 2018 0
s 15352
+ 6506 0
s 15354
= 15355 193
add0 2018
law 15357
refl 15353
law 15359
subst 15356 15352 2018 15358 15360
addS 2018 0
law 15362
subst 15351 15353 15348 15361 15363
refl 15346
law 15365
subst 15350 15346 15348 15364 15366
= 15113 193
refl 708
law 15369
subst 15368 69 2018 6500 15370
subst 15345 15348 15346 15367 15371
subst 15345 15346 15117 15347 15372
refl 709
law 15374
subst 15344 708 15117 15373 15375
subst 15116 15308 15119 15342 15376
subst 15116 15119 15112 15307 15377
subst 15115 709 15112 15378 15375
+ 15111 51
+ 1860 6506
+ 15125 15381
+ 15382 51
= 15383 1
+ 51 15110
+ 15109 15385
+ 15125 216
+ 51 15134
= 15387 15388
* 17 13869
+ 15390 8
+ 15390 1
+ 5 15392
= 15391 15393
all 15394
spec 34 15109 2099
spec 15395 51 15396
spec 15389 15110 15397
+ 15110 51
+ 15109 15399
+ 15381 51
+ 15125 15401
= 15402 15134
= 15401 1
+ 3334 15117
+ 1860 216
= 15406 15150
spec 15142 51 15143
spec 15407 2018 15408
+ 3334 15346
+ 1860 15349
= 15411 15136
refl 15410
law 15413
subst 15412 15346 15117 15347 15414
+ 15381 1
+ 1860 6507
= 15416 15417
+ 3549 5
+ 15419 1
= 15420 15139
all 15421
spec 23 3334 2099
spec 15422 2018 15423
spec 15418 51 15424
subst 15404 15410 15405 15415 15425
subst 15404 15405 15385 15409 15426
refl 15400
law 15428
subst 15403 15399 15385 15427 15429
+ 15382 1
+ 15125 15416
= 15431 15432
+ 15390 5
+ 15434 1
= 15435 15391
all 15436
spec 23 15109 2099
spec 15437 15110 15438
spec 15433 51 15439
subst 15384 15400 15386 15430 15440
subst 15384 15386 15112 15398 15441
s 15111
= 1 15383
+ 15111 0
s 15445
+ 15382 0
s 15447
= 15448 193
add0 15111
law 15450
refl 15446
law 15452
subst 15449 15445 15111 15451 15453
addS 15111 0
law 15455
subst 15384 15446 15443 15454 15456
refl 15380
law 15458
subst 15444 15380 15443 15457 15459
= 15105 193
= 15104 1
* 1 2018
+ 15463 5
+ 1 15464
* 17 15465
* 5 6506
+ 15467 17
+ 5 15468
* 112 15469
= 15470 1
* 17 15464
+ 70 15472
* 112 15468
+ 148 15474
= 15475 1
+ 3334 15472
+ 1860 15474
= 15478 15136
= 15474 1
* 17 15463
+ 15481 69
* 112 15467
+ 15483 654
= 15484 1
+ 15109 69
+ 15125 654
= 15487 15134
refl 15486
law 15489
subst 15488 69 2018 6500 15490
= 15484 6619
= 15483 1
* 17 2018
* 1 15494
* 5 14509
= 15496 59
= 14509 1
* 2018 17
spec 15237 17 15238
* 69 17
= 14515 1183
refl 15501
law 15503
subst 15502 69 2018 6500 15504
= 1 14515
* 654 1
* 112 70
= 15507 15508
spec 14076 5 14077
spec 15509 17 15510
subst 15506 15501 15494 15511 15504
subst 15498 15501 15499 15505 15512
subst 15498 15499 15108 15500 15513
refl 15495
law 15515
subst 15497 15494 15108 15514 15516
* 3334 2018
spec 15218 2018 15219
* 70 2018
* 148 6506
= 15521 13844
refl 15520
law 15523
subst 15522 70 3334 3458 15524
= 1 15521
spec 15201 2018 15228
subst 15526 15520 15481 15527 15524
subst 15493 15520 15518 15525 15528
subst 15493 15518 15495 15519 15529
subst 15493 15495 15109 15517 15530
refl 15482
law 15532
subst 15492 15481 15109 15531 15533
subst 15485 15486 15123 15491 15534
+ 15467 1
* 112 15536
+ 15483 299
= 15537 15538
spec 5058 15463 5059
spec 15539 5 15540
subst 15480 15482 15123 15535 15541
refl 15477
law 15543
subst 15479 15472 15123 15542 15544
+ 1 15474
= 15475 15546
refl 15473
law 15548
subst 15547 70 3334 3458 15549
subst 15476 15477 15129 15545 15550
spec 5058 1 5059
spec 13253 15464 15552
subst 15471 15473 15129 15551 15553
subst 15471 15129 15111 15145 15554
= 15104 299
= 15103 1
+ 15464 1
+ 15468 5
= 15559 1
+ 15463 13
+ 15467 8
+ 5 15536
= 15562 15563
* 17 13866
+ 15565 8
+ 15565 1
+ 5 15567
= 15566 15568
all 15569
spec 34 15463 2099
spec 15570 1 15571
spec 15564 5 15572
+ 15463 8
+ 15467 18
= 15575 15536
refl 15574
law 15577
subst 15576 8 13 13435 15578
+ 15468 1
+ 15467 25
= 15580 15581
+ 15565 5
+ 15583 1
= 15584 15566
all 15585
spec 23 15463 2099
spec 15586 5 15587
spec 15582 1 15588
subst 15560 15574 15561 15579 15589
subst 15560 15561 15465 15573 15590
= 15103 13
= 15102 1
* 5 15118
* 17 3545
= 15595 1
+ 5 15463
spec 6630 15463 6631
* 5 3334
+ 13238 15599
* 17 1860
+ 5034 15601
= 15602 1
+ 5 15599
+ 17 15601
= 15605 25
= 15601 1
* 64 17
spec 14146 17 14147
* 59 17
* 69 112
= 15611 1183
refl 15610
law 15613
subst 15612 59 64 15194 15614
= 1 15611
spec 84 17 15204
subst 15616 15610 15599 15617 15614
subst 15607 15610 15608 15615 15618
subst 15607 15608 15463 15609 15619
refl 15604
law 15621
subst 15606 15599 15463 15620 15622
+ 1 15601
= 15602 15624
refl 15600
law 15626
subst 15625 13238 5 8476 15627
subst 15603 15604 15597 15623 15628
spec 13269 3334 13270
subst 15596 15600 15597 15629 15630
subst 15596 15597 15464 15598 15631
= 15102 70
refl 704
law 15634
subst 15633 703 15118 15339 15635
subst 15593 15594 15464 15632 15636
refl 705
law 15638
subst 15592 704 15464 15637 15639
subst 15557 15558 15465 15591 15640
refl 706
law 15642
subst 15556 705 15465 15641 15643
subst 15462 15466 15111 15555 15644
refl 707
law 15646
subst 15461 706 15111 15645 15647
subst 15106 15443 15380 15460 15648
subst 15106 15380 15112 15442 15649
subst 15106 15112 709 15379 15650
gen 15651
gen 15652
gen 15653
mp 713 15101 15654
intro 15655
* 10301 5
* 10921 1
s 15658
= 15657 15659
imp 15660 89
all 15661
imp 15662 89
imp 15663 89
all 15664
imp 15665 89
= 58 232
imp 15667 89
all 15668
spec 11680 193 2099
spec 564 1 2099
mp 564 15670 15671
imp 902 186
imp 4910 15673
spec 3337 17 3339
spec 15674 112 15675
+ 193 5
= 15677 17
spec 315 5 2099
+ 6 17
= 15680 1
+ 51 13
+ 168 5
= 1 15683
= 15683 1
+ 6604 5
= 15686 1
+ 51 18
= 15688 216
refl 14643
law 15690
subst 15689 8 13 13435 15691
+ 6604 1
+ 51 25
= 15693 15694
spec 15154 5 15155
spec 15695 1 15696
subst 15687 14643 15682 15692 15697
= 15683 13
refl 7
law 15700
subst 15699 6 3721 6650 15701
subst 15685 15152 15682 15698 15702
subst 15684 7 15682 15703 15701
+ 216 5
spec 15154 1 15155
spec 15153 5 15706
= 15680 42
refl 15677
law 15709
subst 15708 193 216 3379 15710
subst 15681 15705 15682 15707 15711
subst 15681 15682 7 15704 15712
subst 15681 7 17 2099 15713
mp 15678 15679 15714
intro 15715
mp 317 15676 15716
mp 5622 15717 2099
mp 1523 15672 15718
* 11817 5
s 15024
= 15720 15721
imp 15722 89
all 15723
imp 15724 89
imp 15725 89
all 15726
imp 15727 89
* 10301 1
* 10300 10300
* 10300 15730
s 15731
= 15729 15732
imp 15733 89
all 15734
= 216 10300
imp 15736 89
all 15737
imp 15738 89
spec 652 681 2099
= 216 238
imp 15741 89
all 15742
imp 15743 89
imp 220 15744
imp 12766 15745
spec 572 168 2099
spec 15746 232 15747
mp 2537 15748 12797
mp 4051 15749 2099
mp 15739 15740 15750
* 233 428
s 15752
* 15753 5
s 15009
= 15754 15755
imp 15756 89
all 15757
imp 15758 89
imp 15759 89
all 15760
imp 15761 89
* 230 11816
* 3470 15763
+ 15764 5
* 11817 15765
= 15766 15721
imp 15767 89
all 15768
imp 15769 89
* 253 10300
* 3510 15771
+ 15772 1
spec 15760 15773 2099
* 10301 15773
* 10921 15772
s 15776
= 15775 15777
spec 15768 15772 2099
= 15766 1
* 10301 15772
+ 15781 15729
* 11817 15764
+ 15783 15720
= 15784 1
+ 15781 15732
* 11816 11816
* 11816 15787
s 15788
+ 15783 15789
= 15790 1
* 805 15772
s 15792
+ 15781 15793
* 10859 15764
s 15795
+ 15783 15796
= 15797 1
+ 10301 805
* 15799 15772
s 15800
+ 11817 10859
* 15802 15764
s 15803
* 1 15764
s 15805
= 15804 15806
= 1 10950
= 10950 1
+ 253 168
* 15810 408
s 15811
+ 230 253
* 15813 811
s 15814
= 15815 1
+ 10300 805
s 15817
= 1 15802
+ 11817 1
+ 11816 1
s 15821
= 15820 15822
spec 11 10300 2099
spec 15823 805 15824
refl 15799
law 15826
subst 15819 15799 15818 15825 15827
= 15815 193
* 15813 1
+ 241 611
= 15830 15831
+ 233 5
* 15833 1
+ 12399 59
= 15834 15835
all 15836
spec 80 253 2099
spec 15837 168 15838
spec 15832 408 15839
refl 15812
law 15841
subst 15829 15811 15817 15840 15842
subst 15816 15818 15799 15828 15843
s 8556
= 10950 15845
+ 253 17
s 15847
= 1 15813
addS 253 17
law 15850
refl 15810
law 15852
subst 15849 15810 15848 15851 15853
= 233 193
+ 230 112
= 1 15856
refl 15847
law 15858
subst 15857 15847 127 2099 15859
refl 230
law 15861
subst 15855 127 15847 15860 15862
subst 13406 15848 15810 15854 15863
refl 10921
law 15865
subst 15846 230 15810 15864 15866
subst 15809 15812 15799 15844 15867
subst 15808 10921 15799 15868 15866
refl 15801
law 15870
subst 15807 15799 10921 15869 15871
+ 15781 15792
s 15873
+ 15783 15795
s 15875
= 15876 193
= 1 15803
* 15802 1
* 11817 1
* 10859 1
+ 15880 15881
= 15879 15882
+ 15753 5
* 15884 1
* 15753 1
+ 15886 59
= 15885 15887
all 15888
spec 80 10301 2099
spec 15889 805 15890
spec 15883 15772 15891
refl 15800
law 15893
subst 15878 15800 15873 15892 15894
refl 15874
law 15896
subst 15877 15873 15800 15895 15897
addS 15781 15792
law 15899
subst 15798 15874 15801 15898 15900
subst 15798 15801 15777 15872 15901
+ 15783 193
= 15790 15903
= 1 15795
= 15795 1
* 168 3510
* 408 15771
* 15907 15908
* 811 15763
* 1 15910
= 15911 15788
* 253 3470
= 1 15913
= 15913 1
* 168 5
* 253 15916
* 253 17
* 230 15918
= 15919 241
refl 15917
law 15921
subst 15920 15916 408 2099 15922
+ 15467 1860
+ 2018 15924
+ 5 15925
= 1 15919
= 15919 1
+ 5 2018
* 3697 15929
* 3699 13848
= 15931 1
+ 15929 15924
+ 13848 1
+ 17 6507
= 15934 15935
spec 13145 2018 13146
spec 15936 15924 15937
* 51 15929
* 112 15929
+ 15939 15940
* 51 13848
* 127 13848
+ 15942 15943
= 15944 1
+ 15929 15940
+ 13848 15943
= 15947 15934
= 15943 1
+ 1860 15467
spec 3552 15467 3553
* 112 2018
+ 148 15952
* 127 6506
+ 146 15954
= 15955 1
+ 1860 15952
+ 3549 15954
= 15958 3550
= 15954 1
* 5 654
* 17 259
= 15962 70
refl 15961
law 15964
subst 15963 654 6506 14216 15965
* 1860 17
* 3549 1
* 17 3556
= 15968 15969
spec 15202 112 15203
spec 15970 17 15971
* 148 17
* 146 112
= 15974 1183
refl 15973
law 15976
subst 15975 148 1860 3560 15977
= 1 15974
* 146 1
* 127 70
= 15980 15981
spec 8675 5 8676
spec 15982 17 15983
subst 15979 15973 15952 15984 15977
subst 15960 15973 15967 15978 15985
subst 15960 15967 15961 15972 15986
subst 15960 15961 15467 15966 15987
refl 15957
law 15989
subst 15959 15952 15467 15988 15990
+ 1 15954
= 15955 15992
refl 15953
law 15994
subst 15993 148 1860 3560 15995
subst 15956 15957 15950 15991 15996
* 127 25
+ 146 3556
= 15998 15999
* 232 8
+ 3425 6846
= 16001 16002
all 16003
spec 74 112 2099
spec 16004 5 16005
spec 16000 2018 16006
subst 15949 15953 15950 15997 16007
subst 15949 15950 15924 15951 16008
refl 15946
law 16010
subst 15948 15940 15924 16009 16011
+ 1 15943
= 15944 16013
= 15942 1
* 51 2018
+ 393 16016
+ 3321 14588
= 16018 1
+ 5 16016
+ 17 14588
= 16021 25
spec 56 2018 2099
refl 16020
law 16024
subst 16022 16016 2018 16023 16025
+ 1 14588
= 16018 16027
refl 16017
law 16029
subst 16028 393 5 3713 16030
subst 16019 16020 15929 16026 16031
spec 14608 2018 14614
subst 16015 16017 15929 16032 16033
refl 15941
law 16035
subst 16014 15939 15929 16034 16036
subst 15945 15946 15933 16012 16037
spec 3720 15929 3727
subst 15932 15941 15933 16038 16039
subst 15932 15933 15926 15938 16040
* 3697 15916
* 3699 15918
= 16043 3718
= 15918 1
* 6604 5
* 3697 17
= 16047 1
+ 393 69
+ 3321 654
= 16050 1
+ 5 69
+ 17 654
= 16053 25
refl 16052
law 16055
subst 16054 69 2018 6500 16056
= 16050 6619
refl 16049
law 16059
subst 16058 393 5 3713 16060
subst 16051 16052 15929 16057 16061
= 14687 14690
spec 3725 17 3726
spec 16063 5 16064
subst 16048 16049 15929 16062 16065
= 15918 3334
refl 15916
law 16068
subst 16067 168 6604 8761 16069
subst 16045 16046 15929 16066 16070
refl 16042
law 16072
subst 16044 15916 15929 16071 16073
* 1 15918
= 15919 16075
subst 16076 253 3697 3756 15922
subst 15928 16042 15930 16074 16077
subst 15928 15930 15926 16041 16078
subst 15927 15917 15926 16079 15922
* 6604 3694
+ 17 3549
* 3697 16082
= 16083 1
+ 2018 15467
+ 3694 16085
+ 6506 15565
+ 16082 16087
= 16088 1
+ 1860 16085
+ 5 16090
+ 3549 16087
+ 17 16092
= 16093 25
= 16092 1
+ 2018 15950
+ 3549 15565
+ 6506 16097
= 16098 6507
refl 16096
law 16100
subst 16099 15950 15924 15951 16101
+ 3549 6507
+ 6506 3550
= 16103 16104
+ 1039 8
+ 1039 1
+ 5 16107
= 16106 16108
all 16109
spec 34 1860 2099
spec 16110 2018 16111
spec 16105 15467 16112
subst 16095 16096 15925 16102 16113
refl 16091
law 16115
subst 16094 16090 15925 16114 16116
+ 16082 1
+ 17 3550
= 16118 16119
spec 13145 1860 13146
spec 16120 16085 16121
subst 16089 16091 15926 16117 16122
* 51 3694
* 17 3694
+ 16124 16125
* 51 16082
* 112 16082
+ 16127 16128
= 16129 1
+ 3694 16125
+ 16082 16128
= 16132 16118
= 16128 1
+ 69 15601
* 112 3549
+ 654 16136
= 16137 1
+ 2018 15601
+ 6506 16136
= 16140 6507
= 16136 1
* 2018 112
spec 15237 112 15238
* 654 127
= 16145 3557
refl 15611
law 16147
subst 16146 69 2018 6500 16148
= 1 16145
spec 15509 112 15510
subst 16150 15611 15601 16151 16148
subst 16142 15611 16143 16149 16152
subst 16142 16143 15467 16144 16153
refl 16139
law 16155
subst 16141 15601 15467 16154 16156
+ 1 16136
= 16137 16158
refl 16135
law 16160
subst 16159 69 2018 6500 16161
subst 16138 16139 16085 16157 16162
* 112 25
+ 654 299
= 16164 16165
spec 5058 5 5059
spec 16166 1860 16167
subst 16134 16135 16085 16163 16168
refl 16131
law 16170
subst 16133 16125 16085 16169 16171
+ 1 16128
= 16129 16173
= 16127 1
+ 393 15274
* 51 3549
+ 3321 16177
= 16178 1
+ 5 15274
+ 17 16177
= 16181 25
spec 56 1860 2099
refl 16180
law 16184
subst 16182 15274 1860 16183 16185
+ 1 16177
= 16178 16187
refl 16176
law 16189
subst 16188 393 5 3713 16190
subst 16179 16180 3694 16186 16191
spec 14608 1860 14614
subst 16175 16176 3694 16192 16193
refl 16126
law 16195
subst 16174 16124 3694 16194 16196
subst 16130 16131 16086 16172 16197
spec 16063 3694 16064
subst 16084 16126 16086 16198 16199
subst 16084 16086 15926 16123 16200
* 6604 3510
* 3697 3470
= 16203 14687
refl 16202
law 16205
subst 16204 3510 3694 3760 16206
* 1 3470
= 15913 16208
refl 15907
law 16210
subst 16209 168 6604 8761 16211
subst 15915 16202 16081 16207 16212
subst 15915 16081 15926 16201 16213
subst 15915 15926 15917 16080 16214
subst 15915 15917 10300 15923 16215
subst 15914 15907 10300 16216 16211
* 11816 1
= 16218 15788
= 1 15910
= 15910 1
* 408 253
* 16222 10300
* 811 230
* 16224 11816
* 1 11816
= 16225 16226
* 811 1
= 16228 8556
spec 66 408 2099
spec 16229 253 16230
refl 16223
law 16232
subst 16227 16222 10300 16231 16233
= 1 16225
* 16224 1
* 811 241
= 16236 16237
* 4752 1
* 428 59
= 16239 16240
all 16241
spec 86 408 2099
spec 16242 253 16243
spec 16238 10300 16244
subst 16235 16223 15908 16245 16233
subst 16221 16223 15730 16234 16246
refl 15908
law 16248
subst 16220 15908 15730 16247 16249
refl 15731
law 16251
subst 16219 15730 15908 16250 16252
subst 15912 10300 15907 16217 16253
* 3470 1
* 10859 16255
* 15913 16228
= 16256 16257
* 10905 59
* 428 1
* 238 16260
= 16259 16261
all 16262
* 9308 59
* 1156 70
= 16264 16265
all 16266
all 16267
spec 660 168 2099
spec 16268 408 16269
spec 16263 3510 16270
spec 16258 15771 16271
subst 15906 15909 15731 16254 16272
refl 15792
law 16274
subst 15905 15792 15731 16273 16275
refl 15786
law 16277
subst 15904 15731 15792 16276 16278
subst 15791 15794 15777 15902 16279
+ 15783 1
= 15784 16281
refl 15782
law 16283
subst 16282 15729 15732 2099 16284
subst 15785 15786 15777 16280 16285
+ 15764 1
* 11817 16287
+ 15783 15880
= 16288 16289
* 15753 8
+ 15754 15886
= 16291 16292
all 16293
spec 74 10301 2099
spec 16294 15772 16295
spec 16290 1 16296
subst 15780 15782 15777 16286 16297
mp 15778 15779 16298
intro 16299
mp 15770 15774 16300
intro 16301
mp 15762 2099 16302
intro 16303
gen 16304
mp 15735 15751 16305
intro 16306
dne 16307
mp 15728 2099 16308
intro 16309
gen 16310
mp 15669 15719 16311
intro 16312
dne 16313
mp 15666 2099 16314
intro 16315
gen 16316
mp 225 2099 16317
intro 16318
dne 16319
intro 16320
intro 16321
intro 16322
intro 16323
gen 16324
gen 16325
gen 16326
gen 16327
mp 702 15656 16328
intro 16329
* 259 69
= 16331 1
* 112 83
* 112 69
* 127 16334
= 16335 1
* 112 14145
* 146 148
= 1 16338
spec 15982 70 15983
refl 656
law 16341
subst 16339 656 16337 16340 16342
= 16335 3556
= 16334 1
* 17 148
= 1 16346
= 16346 1
= 16346 70
refl 14145
law 16350
subst 16349 70 3334 3458 16351
subst 16348 15599 15463 15620 16352
subst 16347 14145 15463 16353 16351
* 17 64
= 15952 1
* 1 69
= 15961 59
refl 16357
law 16359
subst 16358 69 2018 6500 16360
* 3334 5
spec 15218 5 15219
* 70 5
= 15973 3334
refl 16364
law 16366
subst 16365 70 3334 3458 16367
= 1 15973
spec 15201 5 15228
subst 16369 16364 16355 16370 16367
subst 16356 16364 16362 16368 16371
subst 16356 16362 16357 16363 16372
subst 16356 16357 15463 16361 16373
= 16334 299
refl 83
law 16376
subst 16375 59 64 15194 16377
subst 16345 16355 15463 16374 16378
subst 16345 15463 14145 16354 16379
refl 16333
law 16381
subst 16344 83 14145 16380 16382
subst 16336 16337 656 16343 16383
spec 14524 59 14525
subst 16332 16333 656 16384 16385
gen 16386
gen 16387
gen 16388
gen 16389
mp 661 16330 16390
intro 16391
* 17 15107
s 16393
= 7166 16394
imp 16395 89
all 16396
imp 16397 89
s 59
* 6 16399
= 16400 647
spec 16396 16399 2099
s 64
* 193 16403
* 1 1
* 1 16405
s 16406
= 16404 16407
* 6 5
s 16409
* 2398 16410
= 16411 1
+ 16405 16406
+ 16405 16413
+ 16405 16414
+ 1 16415
+ 1 16416
+ 1 16417
+ 51 16418
+ 51 16419
* 193 193
* 193 16421
s 16422
* 6 6
* 6 16424
s 16425
= 1 16426
= 16426 1
+ 16419 51
+ 645 646
+ 645 16430
+ 645 16431
+ 5 16432
+ 5 16433
+ 5 16434
+ 51 16435
+ 16436 51
= 16437 1
+ 16418 51
+ 51 16439
+ 16435 51
+ 51 16441
= 16442 216
= 16441 1
+ 51 16417
+ 1 16445
spec 14644 16417 14646
+ 16417 51
+ 1 16448
+ 16434 51
+ 5 16450
= 16451 8
= 16450 1
+ 51 16416
+ 1 16454
spec 14644 16416 14646
+ 16416 51
+ 1 16457
+ 16433 51
+ 5 16459
= 16460 8
= 16459 1
+ 51 16415
+ 1 16463
spec 14644 16415 14646
+ 16415 51
+ 1 16466
+ 16432 51
+ 5 16468
= 16469 8
= 16468 1
+ 51 16414
+ 16405 16472
+ 645 216
+ 645 1
+ 51 16475
= 16474 16476
+ 15107 8
+ 15107 1
+ 5 16479
= 16478 16480
all 16481
spec 34 16405 2099
spec 16482 51 16483
spec 16477 16414 16484
+ 16414 51
+ 16405 16486
+ 16431 51
+ 645 16488
= 16489 16475
= 16488 1
+ 51 16413
+ 16405 16492
spec 16477 16413 16484
+ 16413 51
+ 16405 16495
+ 16430 51
+ 645 16497
= 16498 16475
= 16497 1
+ 51 16406
+ 16405 16501
spec 16477 16406 16484
+ 16406 51
+ 16405 16504
+ 646 51
+ 645 16506
= 16507 16475
+ 646 1
+ 1 646
= 16509 16510
spec 15 16406 2099
spec 16511 51 16512
refl 16505
law 16514
subst 16508 16504 16501 16513 16515
+ 16430 1
+ 645 16509
= 16517 16518
+ 15107 5
+ 16520 1
= 16521 16478
all 16522
spec 23 16405 2099
spec 16523 16406 16524
spec 16519 51 16525
subst 16500 16505 16502 16516 16526
subst 16500 16502 16492 16503 16527
refl 16496
law 16529
subst 16499 16495 16492 16528 16530
+ 16431 1
+ 645 16517
= 16532 16533
spec 16523 16413 16524
spec 16534 51 16535
subst 16491 16496 16493 16531 16536
subst 16491 16493 16472 16494 16537
refl 16487
law 16539
subst 16490 16486 16472 16538 16540
+ 16432 1
+ 645 16532
= 16542 16543
spec 16523 16414 16524
spec 16544 51 16545
subst 16471 16487 16473 16541 16546
subst 16471 16473 16463 16485 16547
refl 16467
law 16549
subst 16470 16466 16463 16548 16550
+ 16433 1
+ 5 16542
= 16552 16553
spec 22 16415 13187
spec 16554 51 16555
subst 16462 16467 16464 16551 16556
subst 16462 16464 16454 16465 16557
refl 16458
law 16559
subst 16461 16457 16454 16558 16560
+ 16434 1
+ 5 16552
= 16562 16563
spec 22 16416 13187
spec 16564 51 16565
subst 16453 16458 16455 16561 16566
subst 16453 16455 16445 16456 16567
refl 16449
law 16569
subst 16452 16448 16445 16568 16570
+ 16435 1
+ 5 16562
= 16572 16573
spec 22 16417 13187
spec 16574 51 16575
subst 16444 16449 16446 16571 16576
subst 16444 16446 16419 16447 16577
refl 16440
law 16579
subst 16443 16439 16419 16578 16580
+ 16436 1
+ 51 16572
= 16582 16583
spec 15154 16418 15155
spec 16584 51 16585
subst 16438 16440 16420 16581 16586
s 16419
= 1 16437
+ 16419 0
s 16590
+ 16436 0
s 16592
= 16593 193
add0 16419
law 16595
refl 16591
law 16597
subst 16594 16590 16419 16596 16598
addS 16419 0
law 16600
subst 16438 16591 16588 16599 16601
refl 16429
law 16603
subst 16589 16429 16588 16602 16604
= 16426 193
= 16425 1
+ 1 16405
+ 1 16608
+ 51 16609
* 216 16610
+ 5 645
+ 5 16612
+ 51 16613
* 3721 16614
= 16615 1
+ 1 16414
+ 16610 16617
+ 5 16431
+ 16614 16619
= 16620 1
+ 16609 16617
+ 51 16622
+ 16613 16619
+ 51 16624
= 16625 216
= 16624 1
+ 16608 16617
+ 1 16628
+ 16612 16619
+ 5 16630
= 16631 8
= 16630 1
+ 16405 16617
+ 1 16634
+ 645 16619
+ 5 16636
= 16637 8
+ 645 8
+ 5 16475
= 16639 16640
spec 16482 1 16483
spec 16641 16414 16642
refl 16635
law 16644
subst 16638 16634 16416 16643 16645
+ 16612 1
= 16647 16640
spec 22 16405 13187
spec 16648 16617 16649
subst 16633 16635 16417 16646 16650
refl 16629
law 16652
subst 16632 16628 16417 16651 16653
+ 16613 1
+ 5 16647
= 16655 16656
spec 22 16608 13187
spec 16657 16617 16658
subst 16627 16629 16418 16654 16659
refl 16623
law 16661
subst 16626 16622 16418 16660 16662
+ 16614 1
+ 51 16655
= 16664 16665
spec 15154 16609 15155
spec 16666 16617 16667
subst 16621 16623 16419 16663 16668
* 51 16610
* 1 16610
+ 16670 16671
* 51 16614
* 5 16614
+ 16673 16674
= 16675 1
+ 16610 16671
+ 16614 16674
= 16678 16664
= 16674 1
* 1 16609
+ 52 16681
* 5 16613
+ 13238 16683
= 16684 1
+ 1 16681
+ 5 16683
= 16687 8
= 16683 1
* 1 16608
+ 16405 16690
* 5 16612
+ 645 16692
= 16693 16475
* 5 8
+ 645 59
= 16695 16696
spec 73 1 13290
spec 16697 16405 16698
refl 16691
law 16700
subst 16694 16690 16413 16699 16701
spec 16697 16608 16698
subst 16689 16691 16414 16702 16703
refl 16686
law 16705
subst 16688 16681 16414 16704 16706
+ 1 16683
= 16684 16708
refl 16682
law 16710
subst 16709 52 1 13298 16711
subst 16685 16686 16617 16707 16712
spec 13305 16609 13306
subst 16680 16682 16617 16713 16714
refl 16677
law 16716
subst 16679 16671 16617 16715 16717
+ 1 16674
= 16675 16719
= 16673 1
* 51 16609
+ 15271 16722
* 51 16613
+ 15271 16724
= 16725 1
+ 51 16722
+ 51 16724
= 16728 216
= 16724 1
* 51 16608
+ 55 16731
* 51 16612
+ 393 16733
= 16734 1
+ 1 16731
+ 5 16733
= 16737 8
= 16733 1
* 51 16405
+ 55 16740
* 51 645
+ 393 16742
= 16743 1
+ 1 16740
+ 5 16742
= 16746 8
spec 56 16405 2099
refl 16745
law 16749
subst 16747 16740 16405 16748 16750
+ 1 16742
= 16743 16752
refl 16741
law 16754
subst 16753 55 1 3372 16755
subst 16744 16745 16608 16751 16756
spec 14612 1 14613
spec 14611 16405 16758
subst 16739 16741 16608 16757 16759
refl 16736
law 16761
subst 16738 16731 16608 16760 16762
+ 1 16733
= 16734 16764
refl 16732
law 16766
subst 16765 55 1 3372 16767
subst 16735 16736 16609 16763 16768
spec 14611 16608 16758
subst 16730 16732 16609 16769 16770
refl 16727
law 16772
subst 16729 16722 16609 16771 16773
+ 1 16724
= 16725 16775
refl 16723
law 16777
subst 16776 15271 51 15286 16778
subst 16726 16727 16610 16774 16779
spec 15293 16609 15294
subst 16721 16723 16610 16780 16781
refl 16672
law 16783
subst 16720 16670 16610 16782 16784
subst 16676 16677 16618 16718 16785
spec 3725 1 3726
spec 3724 16610 16787
subst 16616 16672 16618 16786 16788
subst 16616 16618 16419 16669 16789
* 216 16421
* 3721 16424
= 16792 3722
= 16424 1
* 216 216
* 3721 3721
= 16796 1
+ 216 16608
spec 15153 16608 15706
* 1 216
+ 15291 16800
* 51 3721
* 5 3721
+ 16802 16803
= 16804 1
+ 216 16800
+ 3721 16803
= 16807 15152
= 16803 1
+ 52 16405
+ 13238 645
+ 1 645
= 16811 16812
refl 16810
law 16814
subst 16813 52 1 13298 16815
spec 13305 1 13306
subst 16809 16810 16608 16816 16817
refl 16806
law 16819
subst 16808 16800 16608 16818 16820
+ 1 16803
= 16804 16822
= 16802 1
+ 15271 393
= 16825 1
+ 51 55
+ 51 393
= 16828 216
refl 16827
law 16830
subst 16829 55 1 3372 16831
+ 1 393
= 16825 16833
refl 15292
law 16835
subst 16834 15271 51 15286 16836
subst 16826 16827 216 16832 16837
spec 15293 1 15294
subst 16824 15292 216 16838 16839
refl 16801
law 16841
subst 16823 15291 216 16840 16842
subst 16805 16806 16798 16821 16843
spec 3724 216 16787
subst 16797 16801 16798 16844 16845
subst 16797 16798 16610 16799 16846
* 216 193
* 3721 6
= 16849 3722
refl 16848
law 16851
subst 16850 193 216 3379 16852
* 1 6
= 16424 16854
refl 16421
law 16856
subst 16855 193 216 3379 16857
subst 16794 16848 16795 16853 16858
subst 16794 16795 16610 16847 16859
refl 16791
law 16861
subst 16793 16421 16610 16860 16862
* 1 16424
= 16425 16864
refl 16422
law 16866
subst 16865 193 216 3379 16867
subst 16607 16791 16611 16863 16868
subst 16607 16611 16419 16790 16869
refl 16423
law 16871
subst 16606 16422 16419 16870 16872
subst 16428 16588 16429 16605 16873
subst 16428 16429 16420 16587 16874
subst 16427 16423 16420 16875 16872
+ 51 216
+ 51 16608
* 16877 16878
+ 51 3721
+ 51 16612
* 16880 16881
= 16882 1
+ 1 16617
+ 51 16884
+ 16878 16885
+ 5 16619
+ 51 16887
+ 16881 16888
= 16889 1
+ 16608 16885
+ 51 16891
+ 16612 16888
+ 51 16893
= 16894 216
= 16893 1
+ 16405 16885
+ 1 16897
+ 645 16888
+ 5 16899
= 16900 8
= 16899 1
+ 16405 16884
+ 51 16903
+ 645 16887
+ 51 16905
= 16906 216
= 16905 1
spec 16641 16617 16642
subst 16908 16635 16417 16646 16909
refl 16904
law 16911
subst 16907 16903 16417 16910 16912
spec 16477 16884 16484
subst 16902 16904 16445 16913 16914
refl 16898
law 16916
subst 16901 16897 16445 16915 16917
spec 16648 16885 16649
subst 16896 16898 16446 16918 16919
subst 16896 16446 16419 16447 16920
refl 16892
law 16922
subst 16895 16891 16419 16921 16923
+ 16881 1
+ 51 16647
= 16925 16926
spec 15154 16608 15155
spec 16927 16885 16928
subst 16890 16892 16420 16924 16929
* 51 16878
* 216 16878
+ 16931 16932
* 51 16881
* 3721 16881
+ 16934 16935
= 16936 1
+ 16878 16932
+ 16881 16935
= 16939 16925
= 16935 1
+ 1 16413
+ 16878 16942
+ 5 16430
+ 16881 16944
= 16945 1
+ 16608 16942
+ 51 16947
+ 16612 16944
+ 51 16949
= 16950 216
= 16949 1
+ 16405 16942
+ 1 16953
+ 645 16944
+ 5 16955
= 16956 8
spec 16641 16413 16642
refl 16954
law 16959
subst 16957 16953 16617 16958 16960
spec 16648 16942 16649
subst 16952 16954 16884 16961 16962
refl 16948
law 16964
subst 16951 16947 16884 16963 16965
spec 16927 16942 16928
subst 16946 16948 16885 16966 16967
* 1 16878
+ 16931 16969
* 5 16881
+ 16934 16971
= 16972 1
+ 16878 16969
+ 16881 16971
= 16975 16925
= 16971 1
+ 52 16690
+ 13238 16692
= 16979 1
+ 1 16690
+ 5 16692
= 16982 8
refl 16981
law 16984
subst 16983 16690 16413 16699 16985
+ 1 16692
= 16979 16987
refl 16978
law 16989
subst 16988 52 1 13298 16990
subst 16980 16981 16942 16986 16991
spec 13305 16608 13306
subst 16977 16978 16942 16992 16993
refl 16974
law 16995
subst 16976 16969 16942 16994 16996
+ 1 16971
= 16972 16998
= 16934 1
+ 15271 16731
+ 15271 16733
= 17002 1
+ 51 16731
+ 51 16733
= 17005 216
refl 17004
law 17007
subst 17006 16731 16608 16760 17008
= 17002 16764
refl 17001
law 17011
subst 17010 15271 51 15286 17012
subst 17003 17004 16878 17009 17013
spec 15293 16608 15294
subst 17000 17001 16878 17014 17015
refl 16970
law 17017
subst 16999 16931 16878 17016 17018
subst 16973 16974 16943 16997 17019
spec 3724 16878 16787
subst 16941 16970 16943 17020 17021
subst 16941 16943 16885 16968 17022
refl 16938
law 17024
subst 16940 16932 16885 17023 17025
+ 1 16935
= 16936 17027
refl 16933
law 17029
subst 17028 16931 16878 17016 17030
subst 16937 16938 16886 17026 17031
* 16880 1
+ 55 3722
= 17033 17034
spec 3725 216 3726
spec 17035 16878 17036
subst 16883 16933 16886 17032 17037
subst 16883 16886 16420 16930 17038
* 193 1
s 17040
* 16877 17041
* 16880 16410
= 17043 17033
= 16410 1
+ 16608 51
+ 16612 51
= 17047 1
+ 51 16405
+ 1 17049
spec 14644 16405 14646
+ 16405 51
+ 1 17052
+ 645 51
+ 5 17054
= 17055 8
= 16475 16812
spec 15 16405 2099
spec 17057 51 17058
refl 17053
law 17060
subst 17056 17052 17049 17059 17061
spec 16648 51 16649
subst 17048 17053 17050 17062 17063
subst 17048 17050 16878 17051 17064
s 16608
= 1 17047
+ 16608 0
s 17068
+ 16612 0
s 17070
= 17071 193
add0 16608
law 17073
refl 17069
law 17075
subst 17072 17068 16608 17074 17076
addS 16608 0
law 17078
subst 17048 17069 17066 17077 17079
refl 17046
law 17081
subst 17067 17046 17066 17080 17082
= 16410 193
= 16409 1
* 216 1
* 3721 5
= 17087 1
+ 55 16405
+ 393 645
= 17090 16812
refl 17089
law 17092
subst 17091 55 1 3372 17093
spec 3724 1 16787
subst 17088 17089 16608 17094 17095
= 16409 64
refl 17040
law 17098
subst 17097 193 216 3379 17099
subst 17085 17086 16608 17096 17100
refl 17041
law 17102
subst 17084 17040 16608 17101 17103
subst 17045 17066 17046 17083 17104
subst 17045 17046 16878 17065 17105
refl 17042
law 17107
subst 17044 17041 16878 17106 17108
* 1 16410
= 16411 17110
s 193
= 2398 1
+ 216 51
+ 3721 51
= 17115 1
+ 51 3349
+ 51 3352
= 17118 216
refl 17117
law 17120
subst 17119 3349 216 3351 17121
spec 15153 51 15706
subst 17116 17117 16877 17122 17123
s 216
= 1 17115
+ 216 0
s 17127
+ 3721 0
s 17129
= 17130 193
add0 216
law 17132
refl 17128
law 17134
subst 17131 17127 216 17133 17135
addS 216 0
law 17137
subst 17116 17128 17125 17136 17138
refl 17114
law 17140
subst 17126 17114 17125 17139 17141
= 2398 193
refl 17112
law 17144
subst 17143 193 216 3379 17145
subst 17113 17125 17114 17142 17146
subst 17113 17114 16877 17124 17147
* 17112 17041
refl 17149
law 17150
subst 17111 17112 16877 17148 17151
subst 16412 17042 16879 17109 17152
subst 16412 16879 16420 17039 17153
subst 16412 16420 16423 16876 17154
subst 16408 193 5 2237 17155
mp 16401 16402 17156
intro 17157
mp 16398 2099 17158
intro 17159
gen 17160
mp 196 7148 17161
intro 17162
dne 17163
intro 17164
gen 17165
mp 653 16392 17166
intro 17167
imp 633 89
all 17169
= 12197 17
imp 17171 89
all 17172
imp 17173 89
imp 17174 89
imp 883 17175
imp 17176 89
imp 17177 89
all 17178
imp 17179 89
* 193 5
spec 623 17181 2099
spec 17180 17 17182
imp 891 89
all 17184
imp 17185 89
spec 17184 1 2099
imp 12204 891
* 682 1
+ 17189 5
= 17190 408
imp 17191 89
all 17192
imp 17193 89
imp 17194 89
imp 10030 17195
imp 17196 89
imp 17197 10039
all 17198
= 626 811
imp 17200 89
all 17201
imp 17202 89
imp 17203 89
imp 418 17204
imp 17205 89
= 811 420
imp 17207 89
all 17208
imp 17209 89
imp 17210 89
imp 418 17211
imp 17212 89
imp 17206 17213
all 17214
all 17215
spec 637 112 2099
spec 17216 17 17217
spec 17199 5 17218
spec 17188 1 17219
mp 633 17220 2099
mp 427 17187 17221
intro 17222
mp 17186 2099 17223
intro 17224
gen 17225
mp 17170 17183 17226
intro 17227
dne 17228
gen 17229
gen 17230
gen 17231
mp 644 17168 17232
intro 17233
mp 632 2099 12343
intro 17235
dne 17236
mp 418 2099 17237
mp 630 2099 2099
intro 17239
intro 17240
mp 632 2099 17241
intro 17242
dne 17243
spec 761 1 2099
= 1 12356
subst 17246 626 127 2099 12364
subst 5557 626 420 12365 17247
mp 421 17245 17248
intro 17249
mp 763 2099 17250
intro 17251
gen 17252
mp 629 17244 17253
intro 17254
dne 17255
mp 424 17238 17256
intro 17257
intro 17258
gen 17259
gen 17260
gen 17261
gen 17262
mp 638 17234 17263
intro 17264
= 612 168
imp 17266 89
all 17267
imp 17268 89
imp 17269 89
imp 610 17270
imp 17271 89
imp 17272 89
all 17273
imp 17274 89
imp 622 17275
all 17276
= 7167 0
imp 17278 89
all 17279
imp 17280 89
imp 17281 89
imp 7165 17282
imp 17283 89
imp 17284 89
all 17285
imp 17286 89
ind 622
+ 58 0
= 17289 0
imp 17290 89
all 17291
imp 17292 89
imp 17293 89
imp 564 17294
imp 17295 89
spec 17285 0 2099
mp 564 2099 15671
* 193 0
+ 17299 0
= 17300 0
spec 17291 0 2099
* 6 0
+ 17303 0
= 17304 1
mul0 193
law 17306
add0 17299
law 17308
subst 17305 17299 0 17307 17309
mp 17301 17302 17310
intro 17311
mp 17293 17298 17312
intro 17313
mp 17296 17297 17314
intro 17315
mp 17287 17288 17316
+ 241 5
= 17318 253
imp 17319 89
all 17320
imp 17321 89
imp 17322 89
imp 7182 17323
imp 17324 89
imp 17325 89
all 17326
imp 17327 89
mp 616 2099 2099
intro 17329
intro 17330
mp 618 2099 17331
intro 17332
dne 17333
+ 12399 5
= 17335 230
imp 17336 89
all 17337
imp 17338 89
imp 17339 89
imp 7197 17340
imp 17341 89
imp 17342 89
all 17343
imp 17344 89
= 6 253
imp 17346 89
= 10244 230
imp 17348 89
all 17349
imp 17350 89
+ 241 168
= 17352 253
imp 17353 89
all 17354
imp 17355 89
imp 17356 89
imp 17351 17357
imp 17358 89
spec 17343 6 2099
imp 6629 89
= 1980 5
imp 17362 89
all 17363
imp 17364 89
imp 17361 17365
imp 1800 17366
spec 210 6 2099
spec 17367 253 17368
mp 11553 17369 2099
mp 17347 17370 2099
mp 17351 2099 17371
+ 611 6
= 17373 168
spec 17354 1 2099
+ 238 168
= 17376 1
s 612
s 12386
= 17379 193
refl 17378
law 17381
subst 17380 612 17 2099 17382
addS 611 5
law 17384
subst 17377 17378 168 17383 17385
mp 17374 17375 17386
intro 17387
mp 17356 17372 17388
intro 17389
mp 17359 17360 17390
intro 17391
mp 17345 2099 17392
intro 17393
+ 241 0
= 17395 253
imp 17396 89
all 17397
imp 17398 89
imp 17399 89
imp 12766 17400
imp 17401 89
spec 17343 0 2099
spec 564 112 2099
mp 12766 2099 17404
* 253 193
+ 17406 0
= 17407 168
spec 17397 193 2099
* 230 6
+ 17410 0
= 17411 1
+ 611 253
+ 238 230
= 17414 1
+ 64 1
+ 64 168
= 17416 17417
= 1 230
= 1 168
refl 6
law 17421
subst 17420 6 253 2099 17422
subst 17419 253 6 17423 6522
+ 58 6
refl 17425
law 17426
subst 17418 6 253 17424 17427
subst 17415 17373 168 17386 17428
mulS 253 1
law 17430
add0 17406
law 17432
subst 17412 17406 17413 17431 17433
subst 17412 17413 168 17429 17434
mp 17408 17409 17435
intro 17436
mp 17399 17405 17437
intro 17438
mp 17402 17403 17439
intro 17440
mp 17345 2099 17441
intro 17442
mp 17347 17394 17443
intro 17444
dne 17445
mp 17345 2099 17446
intro 17447
gen 17448
mp 615 17334 17449
intro 17450
dne 17451
intro 17452
mp 618 2099 12554
intro 17454
dne 17455
mp 610 17453 17456
mp 17328 2099 17457
intro 17458
gen 17459
mp 621 2099 17460
intro 17461
dne 17462
intro 17463
gen 17464
mp 17277 17317 17465
gen 17466
mp 624 17265 17467
intro 17468
imp 1978 592
imp 220 17470
all 17471
imp 17472 596
imp 17473 89
imp 17474 89
imp 220 17475
imp 17476 89
imp 17477 89
all 17478
imp 17479 89
imp 604 17480
all 17481
imp 1614 592
imp 220 17483
all 17484
imp 17485 200
imp 17486 89
imp 17487 89
imp 220 17488
imp 17489 89
imp 17490 89
all 17491
imp 17492 89
ind 604
= 59 168
imp 17495 89
all 17496
imp 17497 89
imp 1614 17498
imp 220 17499
all 17500
imp 102 89
imp 17501 17502
imp 17503 89
imp 17504 89
imp 564 17505
imp 17506 89
spec 17491 193 2099
spec 2378 0 7362
mp 220 17509 2099
mp 1614 17510 2099
mp 2017 2370 17511
intro 17512
dne 17513
intro 17514
intro 17515
gen 17516
mp 17501 2099 17517
mp 102 17518 12179
intro 17519
mp 17504 17298 17520
intro 17521
mp 17507 17508 17522
intro 17523
mp 17493 17494 17524
imp 2543 592
imp 220 17526
all 17527
imp 17528 2264
imp 17529 89
imp 17530 89
imp 220 17531
imp 17532 89
imp 17533 89
all 17534
imp 17535 89
* 5 168
= 216 17537
imp 17538 89
all 17539
imp 17540 89
* 17 253
= 59 17542
imp 17543 89
all 17544
imp 17545 89
imp 1978 17546
imp 220 17547
all 17548
= 113 17537
imp 17550 89
all 17551
imp 17552 89
imp 17553 89
imp 17549 17554
imp 17555 89
imp 17556 89
imp 17541 17557
imp 17558 89
spec 17534 16854 2099
spec 571 6 7900
mp 220 17561 2099
mp 1974 17562 2577
mp 17541 2099 17563
imp 17420 89
= 70 112
imp 17566 89
all 17567
imp 17568 89
= 70 148
imp 17570 89
all 17571
imp 17572 89
imp 17569 17573
spec 584 1 2099
spec 583 5 17575
spec 17574 168 17576
imp 669 717
imp 220 17578
spec 17579 1 2099
mp 220 17580 2099
spec 586 17 14990
spec 209 168 14988
mp 1978 17583 2099
mp 17565 17584 2099
mp 610 17582 17585
mp 481 17581 17586
mp 592 17577 17587
mp 17546 2099 17588
intro 17589
= 64 17537
spec 17544 5 2099
= 3334 17542
subst 1726 1 168 2099 2310
* 1 253
= 611 17595
spec 66 168 2099
spec 17596 5 17597
subst 17593 168 1 17594 17598
mp 17591 17592 17599
intro 17600
mp 17546 2099 17601
intro 17602
mp 17565 17590 17603
intro 17604
dne 17605
intro 17606
intro 17607
gen 17608
mp 17549 2099 17609
= 8 17537
imp 17611 89
all 17612
imp 17613 89
spec 5498 1 5499
spec 6031 16854 17615
mp 121 17616 2099
spec 515 1 2099
spec 514 6 17618
mp 1974 17619 2577
mp 17614 17617 17620
mp 17553 17610 17621
intro 17622
mp 17556 17564 17623
intro 17624
mp 17559 17560 17625
intro 17626
intro 17627
mp 121 2099 2099
intro 17629
intro 17630
mp 597 2099 17631
intro 17632
dne 17633
mp 121 17628 17634
intro 17635
mp 595 2099 2099
intro 17637
intro 17638
mp 597 2099 17639
intro 17640
dne 17641
mp 595 17636 17642
intro 17643
mp 598 2099 2099
intro 17645
intro 17646
mp 600 2099 17647
intro 17648
dne 17649
mp 598 17644 17650
intro 17651
mp 600 2099 11514
intro 17653
dne 17654
mp 220 17652 17655
intro 17656
mp 601 17657 2099
mp 17536 2099 17658
intro 17659
gen 17660
mp 603 2099 17661
intro 17662
dne 17663
intro 17664
gen 17665
mp 17482 17525 17666
gen 17667
mp 606 17469 17668
intro 17669
+ 6633 1
= 17671 3352
imp 17672 89
all 17673
imp 17674 89
= 8793 18
imp 17676 89
all 17677
imp 17678 89
imp 17679 6029
all 17680
spec 166 5 2099
spec 17681 1 17682
spec 164 51 17683
= 169 3352
imp 17685 89
all 17686
imp 17687 89
= 17671 168
imp 17689 89
all 17690
imp 17691 89
+ 3732 1
= 17693 253
imp 17694 89
all 17695
imp 17696 89
= 17693 5
imp 17698 89
all 17699
imp 17700 89
imp 1800 17701
imp 17697 17702
+ 3737 1
= 17704 17
imp 17705 89
all 17706
imp 17707 89
= 17704 5
imp 17709 89
all 17710
imp 17711 89
imp 108 17712
imp 17708 17713
all 17714
spec 125 3352 2099
spec 17715 6 17716
spec 17703 3349 17717
= 3352 6
imp 6635 17701
spec 110 3352 2099
spec 17720 6 17721
subst 17420 6 3721 6650 17422
subst 6635 3721 6 17723 6632
mp 17719 17722 17724
mp 17692 17718 17725
= 7 3352
imp 17727 89
all 17728
imp 17729 89
= 254 168
imp 17731 89
all 17732
imp 17733 89
imp 186 1800
imp 17734 17735
spec 9503 193 9504
spec 17736 3349 17737
mp 173 17738 2099
= 193 3349
spec 3344 3349 3345
subst 3353 3349 216 3351 3369
subst 3343 216 3349 17742 3379
mp 17740 17741 17743
mp 17730 17739 17744
mp 17688 17726 17745
mp 17675 17684 17746
intro 17747
gen 17748
gen 17749
mp 588 17670 17750
intro 17751
= 3556 654
imp 17753 89
all 17754
imp 17755 89
* 112 64
= 17757 69
spec 17754 64 2099
* 127 2018
= 17760 1
* 299 5
* 269 17
= 17763 3334
refl 17762
law 17765
subst 17764 299 17 2099 17766
= 1 17763
spec 8671 5 8677
subst 17768 17762 17757 17769 17766
subst 17761 17762 69 17767 17770
mp 17758 17759 17771
intro 17772
mp 17756 2099 17773
intro 17774
gen 17775
mp 576 2099 17776
intro 17777
dne 17778
intro 17779
gen 17780
gen 17781
gen 17782
mp 585 17752 17783
intro 17784
+ 15271 1
= 17786 69
imp 17787 89
all 17788
imp 17789 89
= 216 15271
imp 17791 89
all 17792
imp 17793 89
= 17786 5
imp 17795 89
all 17796
imp 17797 89
imp 17798 220
imp 17794 17799
spec 2379 15271 2380
spec 17800 59 17801
= 51 15271
= 51 1
imp 17804 220
spec 110 51 2099
spec 17805 15271 17806
= 1 15271
refl 15271
law 17809
subst 17808 15271 51 15286 17810
mp 17803 17807 17811
mp 17794 17802 17812
= 17786 148
imp 17814 89
all 17815
imp 17816 89
imp 220 17817
imp 294 17818
= 12777 269
imp 17820 89
all 17821
imp 17822 89
imp 108 17823
imp 665 17824
all 17825
spec 12792 5 12793
spec 17826 51 17827
spec 17819 1 17828
mp 385 17829 2099
mp 220 17830 2099
mp 17790 17813 17831
intro 17832
intro 17833
gen 17834
gen 17835
mp 573 17785 17836
intro 17837
gen 4574
mp 565 17838 17839
intro 17840
= 51 400
imp 17842 89
all 17843
imp 17844 89
imp 17845 89
imp 398 17846
imp 17847 89
= 51 420
imp 17849 89
all 17850
imp 17851 89
imp 17852 89
imp 418 17853
imp 17854 89
s 482
+ 17856 1
= 17857 434
imp 17858 89
all 17859
imp 17860 89
+ 439 482
= 51 17862
imp 17863 89
all 17864
imp 17865 89
imp 17866 89
imp 17861 17867
imp 17868 89
imp 17855 17869
imp 528 17870
all 17871
all 17872
imp 17848 89
imp 17873 17874
imp 17875 89
imp 17876 89
imp 17848 17877
imp 17878 89
imp 17879 89
all 17880
imp 17881 89
spec 557 51 2099
s 15271
= 377 17884
imp 17885 89
all 17886
imp 17887 89
* 1 17884
+ 17889 51
= 51 17890
imp 17891 89
all 17892
imp 17893 89
imp 17894 89
imp 17888 17895
imp 17896 89
* 168 51
s 17898
= 7 17899
imp 17900 89
all 17901
imp 17902 89
* 1 17899
+ 17904 5
= 51 17905
imp 17906 89
all 17907
imp 17908 89
imp 17909 89
imp 17903 17910
imp 17911 89
+ 3566 1
* 432 51
s 17914
= 17913 17915
imp 17916 89
all 17917
imp 17918 89
* 1 17915
+ 17920 1860
= 51 17921
imp 17922 89
all 17923
imp 17924 89
imp 17925 89
imp 17919 17926
imp 17927 89
imp 17912 17928
imp 528 17929
all 17930
all 17931
imp 17897 89
imp 17932 17933
imp 17934 89
imp 17935 89
imp 17897 17936
imp 17937 89
spec 17880 51 2099
+ 346 0
= 17940 17884
spec 17886 0 2099
= 17940 1
= 1 17884
= 17884 1
= 17884 193
refl 17884
law 17947
subst 17946 15271 51 15286 17948
subst 17945 346 5030 5079 17949
subst 17944 17884 5030 17950 17948
+ 5030 0
add0 5030
law 17953
= 17940 3355
refl 17940
law 17956
subst 17955 346 5030 5079 17957
subst 17943 17952 5030 17954 17958
subst 17943 5030 17884 17951 17959
mp 17941 17942 17960
intro 17961
mp 17888 2099 17962
* 0 17884
+ 17964 51
= 51 17965
spec 17892 0 2099
= 1 17965
= 17965 1
+ 0 51
spec 3 51 2099
= 17965 3349
= 17964 1
* 0 5030
spec 49 5030 2099
= 17964 48
refl 17964
law 17977
subst 17976 17884 5030 17950 17978
subst 17973 17974 0 17975 17979
refl 17965
law 17981
subst 17972 17964 0 17980 17982
subst 17969 17970 51 17971 17983
subst 17968 17965 51 17984 17982
mp 17966 17967 17985
intro 17986
mp 17894 17963 17987
intro 17988
mp 17897 2099 17989
mp 17932 2099 11609
mp 17897 17991 17989
intro 17992
mp 17935 17990 17993
intro 17994
mp 17938 17939 17995
intro 17996
mp 17882 17883 17997
intro 17998
gen 17999
mp 560 17841 18000
intro 18001
= 1585 17
imp 18003 89
all 18004
imp 18005 89
= 113 148
imp 18007 89
all 18008
imp 18009 89
= 128 146
imp 18011 89
all 18012
imp 18013 89
imp 3398 902
imp 18014 18015
spec 5498 70 5499
spec 18016 5 18017
= 128 269
imp 18019 89
all 18020
imp 18021 89
imp 220 18022
spec 515 17 2099
spec 18023 1 18024
mp 220 18025 7077
mp 18010 18018 18026
spec 3453 5 3454
mp 517 18028 2099
mp 18006 18027 18029
intro 18030
= 148 299
refl 70
law 18033
subst 18032 1 0 2099 18034
subst 3452 4496 0 4538 18035
= 1 148
subst 18037 70 5 2099 18034
subst 276 70 0 18036 18038
mp 391 2099 18039
intro 18040
mp 192 18031 18041
mp 117 2099 18042
intro 18043
gen 18044
mp 519 2099 18045
intro 18046
dne 18047
intro 18048
intro 18049
gen 18050
gen 18051
mp 524 18002 18052
intro 18053
+ 5034 1
= 18055 69
imp 18056 89
all 18057
imp 18058 89
= 25 5034
imp 18060 89
all 18061
imp 18062 89
= 113 5036
imp 18064 89
all 18065
imp 18066 89
= 5417 5
imp 18068 89
all 18069
imp 18070 89
imp 18071 121
imp 18067 18072
spec 6032 13238 6033
spec 18073 59 18074
= 5 13238
imp 276 121
spec 110 5 2099
spec 18077 13238 18078
= 1 5034
refl 13238
law 18081
subst 18080 13238 5 8476 18082
mp 18076 18079 18083
mp 18063 18075 18084
= 5417 148
imp 18086 89
all 18087
imp 18088 89
imp 220 18089
imp 6295 18090
all 6301
= 1380 112
imp 18093 89
all 18094
imp 18095 89
= 4285 148
imp 18097 89
all 18098
imp 18099 89
imp 108 18100
imp 18096 18101
all 18102
all 18103
spec 157 5 2099
spec 18104 5 18105
spec 18092 51 18106
spec 18091 1 18107
mp 11545 18108 11547
mp 220 18109 2099
mp 18059 18085 18110
intro 18111
gen 18112
gen 18113
mp 516 18054 18114
intro 18115
mp 500 2099 2099
intro 18117
intro 18118
mp 502 2099 18119
intro 18120
dne 18121
mp 497 2099 2099
intro 18123
intro 18124
mp 499 18122 18125
intro 18126
dne 18127
mp 381 18128 2099
mp 385 18129 2099
intro 18130
intro 18131
intro 18132
gen 18133
gen 18134
gen 18135
mp 509 18116 18136
intro 18137
mp 186 2099 6436
intro 18139
dne 18140
intro 18141
gen 18142
gen 18143
mp 376 18138 18144
intro 18145
= 51 51
imp 347 18147
+ 358 51
= 18149 51
imp 18150 89
all 18151
imp 18152 89
imp 18153 89
imp 1636 18154
imp 18155 89
imp 353 18156
imp 18157 89
imp 18148 18158
imp 18159 89
imp 347 9756
= 4421 51
imp 18162 89
all 18163
imp 18164 89
imp 18165 89
imp 4420 18166
imp 18167 89
imp 353 18168
imp 18169 89
imp 18161 18170
imp 18171 89
imp 370 104
imp 18172 18173
all 18174
imp 288 9756
= 300 51
imp 18177 89
all 18178
imp 18179 89
imp 18180 89
imp 298 18181
imp 18182 89
imp 294 18183
imp 18184 89
imp 18176 18185
imp 18186 89
imp 288 348
= 318 51
imp 18189 89
all 18190
imp 18191 89
imp 18192 89
imp 317 18193
imp 18194 89
imp 294 18195
imp 18196 89
imp 18188 18197
imp 18198 89
imp 18199 104
imp 18187 18200
all 18201
all 18202
spec 334 51 2099
spec 18203 346 18204
spec 18175 1 18205
spec 18174 51 18206
mp 370 18207 2099
* 346 0
+ 18209 51
= 18210 51
imp 18211 89
imp 1636 18212
imp 18213 89
+ 18209 1
= 18215 51
imp 18216 89
imp 357 18217
imp 18218 89
imp 18219 370
* 346 5
+ 18221 1
= 18222 51
imp 18223 89
imp 357 18224
imp 18225 89
imp 18226 370
all 18227
= 336 51
imp 18229 89
imp 317 18230
imp 18231 89
imp 18232 18199
all 18233
all 18234
spec 344 51 2099
spec 18235 346 18236
spec 18228 0 18237
spec 18220 51 18238
= 377 6
imp 18240 89
all 18241
imp 18242 89
imp 220 18243
spec 175 51 2099
spec 18244 51 18245
mp 2443 18246 7839
mp 1636 2099 18247
= 18210 1
= 18210 3349
= 18209 1
* 5030 0
mul0 5030
law 18253
* 1 0
= 18209 18255
refl 18209
law 18257
subst 18256 346 5030 5079 18258
subst 18251 18252 0 18254 18259
refl 18210
law 18261
subst 18250 18209 0 18260 18262
subst 18249 17970 51 17971 18263
mp 18211 18248 18264
intro 18265
mp 18214 18239 18266
mp 18160 18208 18267
intro 18268
gen 18269
mp 372 18146 18270
intro 18271
mp 313 2099 4590
mp 317 2099 4581
spec 320 5 2099
mp 337 18275 6667
intro 18276
mp 322 18274 18277
intro 18278
intro 18279
mp 326 18273 18280
intro 18281
intro 18282
gen 18283
gen 18284
gen 18285
gen 18286
mp 345 18272 18287
intro 18288
imp 11037 302
imp 18290 89
imp 4658 89
imp 104 18292
+ 269 112
= 18294 232
imp 18295 89
imp 11041 18296
imp 18297 89
= 1436 408
imp 18299 89
all 18300
imp 18301 89
+ 4284 127
= 18303 408
imp 18304 89
imp 18302 18305
imp 18306 89
imp 6495 89
imp 37 18308
imp 18309 89
imp 6980 18310
imp 18307 18311
= 3784 811
imp 18313 89
all 18314
imp 18315 89
+ 7955 232
= 18317 811
imp 18318 89
imp 18316 18319
imp 18320 89
imp 5557 89
imp 275 18322
imp 18323 89
imp 4703 18324
imp 18321 18325
all 18326
+ 7982 17
= 18328 428
imp 18329 89
imp 4714 18330
imp 18331 89
imp 4730 6983
imp 18332 18333
all 18334
all 18335
spec 4762 5 4778
spec 18336 112 18337
spec 18327 1 18338
spec 18312 17 18339
mp 18298 18340 2099
mp 6968 18341 2099
mp 18293 18342 4787
intro 18343
dne 18344
intro 18345
mp 6968 18346 7000
mp 4658 2099 18347
intro 18348
gen 18349
mp 6962 2099 18350
intro 18351
dne 18352
intro 18353
mp 6963 18354 7014
intro 18355
mp 4910 18356 7022
intro 18357
mp 665 7035 4656
mp 6966 18358 18359
intro 18360
mp 11037 2099 2099
mp 301 18362 2099
intro 18363
mp 18291 18361 18364
mp 37 2099 18365
intro 18366
gen 18367
mp 303 2099 18368
intro 18369
dne 18370
intro 18371
mp 304 2099 2099
intro 18373
intro 18374
mp 306 2099 18375
intro 18376
dne 18377
mp 304 18372 18378
intro 18379
mp 298 2099 2099
intro 18381
intro 18382
mp 306 2099 18383
intro 18384
dne 18385
mp 298 18380 18386
intro 18387
mp 308 2099 2099
intro 18389
intro 18390
mp 310 2099 18391
intro 18392
dne 18393
mp 294 18394 4625
mp 307 18388 18395
mp 104 2099 18396
intro 18397
subst 1726 1 112 6929 2310
mp 290 2099 2099
intro 18400
intro 18401
mp 310 2099 18402
intro 18403
dne 18404
mp 288 18405 2099
subst 276 112 1 18399 18406
mp 104 2099 18407
intro 18408
mp 2049 18398 18409
intro 18410
dne 18411
intro 18412
intro 18413
gen 18414
gen 18415
gen 18416
gen 18417
mp 335 18289 18418
intro 18419
= 232 193
imp 18421 89
all 18422
spec 221 127 2099
imp 1465 220
imp 12766 18425
spec 2379 168 2380
spec 18426 127 18427
spec 4570 17 4571
mp 4615 18429 4620
mp 2537 18428 18430
intro 6998
intro 18432
mp 263 2099 18433
intro 18434
dne 18435
mp 258 18431 18436
mp 1366 18424 18437
= 127 17
imp 275 89
imp 18439 18440
imp 18441 89
= 231 6
imp 18443 89
all 18444
imp 18445 89
* 193 127
+ 18447 112
= 18448 408
imp 18449 89
imp 18446 18450
imp 18451 89
* 193 17
+ 18453 5
= 18454 408
imp 18455 89
imp 173 18456
imp 18457 89
imp 4019 5557
imp 5489 18459
spec 214 127 2099
spec 18460 17 18461
+ 14762 17
= 18463 811
+ 58 127
= 18465 811
imp 18466 669
imp 18464 18467
imp 17734 18468
= 231 253
imp 18470 89
all 18471
imp 18472 89
+ 15916 112
= 18474 428
+ 7166 232
= 18476 428
imp 18477 204
imp 18475 18478
imp 18473 18479
all 18480
= 1436 230
imp 18482 89
all 18483
imp 18484 89
+ 3510 127
= 18486 970
= 854 970
imp 18488 204
imp 18487 18489
imp 18485 18490
all 18491
all 18492
= 239 2800
= 242 2800
imp 18495 204
imp 18494 18496
imp 237 18497
all 18498
all 18499
all 18500
all 18501
spec 251 408 2099
spec 18502 1 18503
spec 12468 5 18504
spec 18493 112 18505
spec 18481 17 18506
spec 18469 127 18507
mp 173 18508 2099
mp 18455 18509 2099
mp 18449 18510 2099
mp 18096 18462 18511
= 1436 168
imp 18513 89
all 18514
imp 18515 89
+ 12609 127
= 18517 811
+ 58 17
= 18519 811
imp 18520 4019
imp 18518 18521
imp 18516 18522
= 3784 253
imp 18524 89
all 18525
imp 18526 89
+ 15916 232
= 18528 428
+ 7166 112
= 18530 428
imp 18531 204
imp 18529 18532
imp 18527 18533
all 18534
= 3798 230
imp 18536 89
all 18537
imp 18538 89
+ 3510 408
= 18540 970
imp 18541 18489
imp 18539 18542
all 18543
all 18544
spec 12468 112 18504
spec 18545 5 18546
spec 18535 127 18547
spec 18523 17 18548
mp 18446 18549 2099
mp 18449 18550 2099
mp 18455 18551 2099
mp 5438 18512 18552
mp 18439 2099 18553
+ 18447 5
= 18448 18555
= 3733 42
imp 18557 18439
spec 12392 5 12393
spec 18558 18447 18559
= 18517 1
= 18463 18519
subst 6844 127 17 18553 5562
refl 18454
law 18564
subst 18562 17 127 18563 18565
= 1 18463
subst 18567 18454 408 2099 18565
subst 10626 18454 18555 18566 18568
subst 18561 408 18555 18569 2099
mp 18556 18560 18570
mp 275 18554 18571
intro 18572
intro 18573
mp 18455 2099 2099
intro 18575
intro 18576
mp 18457 2099 18577
intro 18578
dne 18579
mp 18455 18574 18580
intro 18581
mp 173 2099 2099
intro 18583
intro 18584
mp 18457 2099 18585
intro 18586
dne 18587
mp 173 18582 18588
intro 18589
+ 1183 17
= 18591 811
imp 18592 89
imp 1800 18593
imp 18594 89
subst 18595 232 193 2099 2099
mp 18458 18590 18596
intro 18597
mp 18449 2099 2099
intro 18599
intro 18600
mp 18451 2099 18601
intro 18602
dne 18603
mp 18449 18598 18604
intro 18605
mp 18446 2099 2099
intro 18607
intro 18608
mp 18451 2099 18609
intro 18610
dne 18611
mp 18446 18606 18612
intro 18613
+ 7414 127
= 18615 811
imp 18616 89
imp 3948 18617
imp 18618 89
subst 18619 232 193 2099 2099
mp 18452 18614 18620
mp 18442 2099 18621
intro 18622
gen 18623
mp 18423 18438 18624
intro 18625
dne 18626
intro 18627
intro 18628
gen 18629
gen 18630
gen 18631
gen 18632
gen 18633
gen 18634
mp 287 18420 18635
intro 18636
s 12396
+ 18638 1
= 18639 12396
imp 18640 89
all 18641
imp 18642 89
spec 181 239 2099
+ 12412 1
= 18645 12396
imp 18646 89
all 18647
imp 18648 89
= 18639 12412
imp 18650 89
all 18651
imp 18652 89
+ 9657 232
s 18654
+ 18655 1
+ 3789 127
= 18656 18657
imp 18658 89
all 18659
imp 18660 89
+ 18657 1
= 18662 5
imp 18663 89
all 18664
imp 18665 89
= 18656 5
imp 18667 89
all 18668
imp 18669 89
imp 18666 18670
imp 18661 18671
* 2619 127
+ 18673 408
s 18674
+ 18675 1
= 18676 17
imp 18677 89
all 18678
imp 18679 89
= 18676 5
imp 18681 89
all 18682
imp 18683 89
imp 108 18684
imp 18680 18685
all 18686
s 239
spec 125 18688 2099
spec 18687 242 18689
spec 18672 239 18690
+ 9308 233
+ 18692 1
= 18693 12412
imp 18694 89
all 18695
imp 18696 89
= 18639 18692
imp 18698 89
all 18699
imp 18700 89
+ 9657 1031
= 18656 18702
imp 18703 89
all 18704
imp 18705 89
+ 18702 1
= 18707 5
imp 18708 89
all 18709
imp 18710 89
imp 18711 18670
imp 18706 18712
spec 18687 17414 18689
spec 18713 242 18714
+ 9308 230
+ 18716 1
= 18717 18692
imp 18718 89
all 18719
imp 18720 89
= 18639 18716
imp 18722 89
all 18723
imp 18724 89
+ 9657 233
= 18656 18726
imp 18727 89
all 18728
imp 18729 89
+ 18726 1
= 18731 5
imp 18732 89
all 18733
imp 18734 89
imp 18735 18670
imp 18730 18736
+ 238 253
spec 18687 18738 18689
spec 18737 17414 18739
= 18688 18738
= 18638 1
imp 18742 18670
spec 110 18688 2099
spec 18743 18738 18744
= 1 18716
addS 238 112
law 18747
refl 18738
law 18749
subst 18746 18738 18688 18748 18750
mp 18741 18745 18751
mp 18725 18740 18752
+ 9308 1
= 18754 9308
imp 18755 89
all 18756
imp 18757 89
+ 9657 1
= 18759 9657
imp 18760 89
all 18761
imp 18762 89
+ 9657 5
= 18731 18764
imp 18765 89
all 18766
imp 18767 89
imp 3948 18768
imp 18763 18769
+ 18673 1
= 18771 18673
imp 18772 89
all 18773
imp 18774 89
+ 18673 17
+ 18776 1
+ 18673 5
= 18777 18778
imp 18779 89
all 18780
imp 18781 89
imp 108 18782
imp 18775 18783
all 18784
+ 10699 1
= 18786 112
imp 18787 89
all 18788
imp 18789 89
+ 10699 17
+ 18791 1
= 18792 135
imp 18793 89
all 18794
imp 18795 89
imp 108 18796
imp 18790 18797
all 18798
all 18799
spec 144 238 2099
spec 18800 238 18801
spec 18785 253 18802
spec 18770 230 18803
spec 92 238 2099
mp 18758 18804 18805
mp 237 18806 2099
mp 18721 18753 18807
mp 18701 18715 18808
+ 1156 1
= 18810 12412
imp 18811 89
all 18812
imp 18813 89
= 18693 1156
imp 18815 89
all 18816
imp 18817 89
= 18707 3789
imp 18819 89
all 18820
imp 18821 89
= 3790 5
imp 18823 89
all 18824
imp 18825 89
imp 18826 18711
imp 18822 18827
+ 18673 2619
+ 18829 1
= 18830 17
imp 18831 89
all 18832
imp 18833 89
= 18830 5
imp 18835 89
all 18836
imp 18837 89
imp 108 18838
imp 18834 18839
all 18840
spec 125 17414 2099
spec 18841 241 18842
spec 18828 242 18843
* 233 168
+ 18845 1
= 18846 1156
imp 18847 89
all 18848
imp 18849 89
= 18693 18845
imp 18851 89
all 18852
imp 18853 89
* 1031 253
= 18707 18855
imp 18856 89
all 18857
imp 18858 89
+ 18855 1
= 18860 5
imp 18861 89
all 18862
imp 18863 89
imp 18864 18711
imp 18859 18865
spec 18841 17410 18842
spec 18866 241 18867
= 17414 17410
= 18692 1
imp 18870 18711
spec 110 17414 2099
spec 18871 17410 18872
= 1 18845
mulS 230 5
law 18875
refl 17410
law 18877
subst 18874 17410 17414 18876 18878
mp 18869 18873 18879
mp 18854 18868 18880
= 18860 1309
imp 18882 89
all 18883
imp 18884 89
imp 1800 18885
imp 9656 18886
= 3798 2619
imp 18888 89
all 18889
imp 18890 89
= 3804 3989
imp 18892 89
all 18893
imp 18894 89
imp 108 18895
imp 18891 18896
all 18897
* 2670 17
+ 18899 1
= 18900 148
imp 18901 89
all 18902
imp 18903 89
imp 108 18904
imp 4339 18905
all 18906
all 18907
spec 157 230 2099
spec 18908 230 18909
spec 18898 6 18910
spec 18887 1 18911
mp 5156 18912 9690
mp 186 18913 2099
mp 18850 18881 18914
mp 18818 18844 18915
= 242 242
spec 18812 17 2099
mp 18917 18918 12526
intro 18919
mp 18814 18916 18920
mp 18697 18809 18921
mp 18653 18691 18922
= 242 239
= 12412 1
imp 18925 18666
spec 110 242 2099
spec 18926 239 18927
= 1 12396
refl 239
law 18930
subst 18929 239 232 2099 18931
subst 18925 232 239 18932 2099
mp 18924 18928 18933
mp 18649 18923 18934
mp 18643 18644 18935
intro 18936
mp 186 18937 6436
intro 18938
dne 18939
intro 18940
intro 18941
intro 18942
gen 18943
gen 18944
gen 18945
gen 18946
gen 18947
gen 18948
mp 252 18637 18949
intro 18950
imp 1726 89
spec 209 5 14988
imp 596 481
spec 206 5 2099
spec 18954 1 18955
mp 200 18956 2099
mp 204 18953 18957
spec 18077 1 18078
subst 1726 1 5 2099 2310
mp 104 18959 18960
mp 108 2099 18961
intro 18962
mp 18952 18958 18963
intro 18964
gen 18965
gen 18966
mp 229 18951 18967
intro 18968
mp 192 2177 7131
intro 18970
gen 18971
mp 222 18969 18972
intro 18973
spec 9503 1 9504
spec 3336 5 18975
spec 10522 1 10523
mp 108 18977 2099
mp 187 18978 2099
mp 186 18976 18979
mp 204 18980 2099
mp 11590 11591 18981
intro 18982
dne 18983
intro 18984
intro 18985
gen 18986
gen 18987
mp 215 18974 18988
intro 18989
spec 1560 1 2099
+ 230 5
= 18992 1
= 1 133
refl 135
law 18995
subst 18994 135 17 2099 18996
subst 312 17 135 18997 4585
= 18992 128
+ 51 6608
+ 112 193
+ 127 6
= 1 19002
= 19002 1
+ 127 3721
= 19005 1
+ 51 6570
= 19007 216
spec 3734 1 3735
refl 8773
law 19010
subst 19008 113 6608 19009 19011
+ 127 216
+ 51 128
= 19013 19014
spec 13633 51 13634
spec 19015 1 19016
subst 19006 8773 19000 19012 19017
= 19002 128
refl 19001
law 19020
subst 19019 193 216 3379 19021
subst 19004 8772 19000 19018 19022
subst 19003 19001 19000 19023 19021
+ 3697 1
+ 3699 5
= 19026 1
+ 3699 1
= 19028 19014
spec 15154 112 15155
spec 19029 1 19030
subst 19027 8773 19000 19012 19031
= 18992 13
refl 254
law 19034
subst 19033 253 3697 3756 19035
subst 18993 19025 19000 19032 19036
subst 18993 19000 19001 19024 19037
subst 18999 193 5 2237 19038
subst 18993 135 17 18998 19039
mp 1458 18991 19040
intro 19041
mp 1562 2099 19042
intro 19043
gen 19044
mp 196 2178 19045
intro 19046
dne 19047
mp 1461 2099 19048
intro 19049
= 112 113
subst 19051 0 1 2311 8513
subst 3853 25 5 2099 19052
mp 37 2099 19053
intro 19054
dne 19055
mp 1461 2099 19056
intro 19057
mp 192 19050 19058
intro 19059
dne 19060
mp 1461 2099 19061
intro 19062
gen 19063
mp 107 2099 19064
intro 19065
dne 19066
intro 19067
intro 19068
gen 19069
gen 19070
mp 211 18990 19071
intro 19072
= 8 168
imp 19074 89
all 19075
imp 19076 89
imp 373 19077
all 19078
imp 206 19079
all 19080
imp 97 89
imp 19082 1614
all 19083
ind 206
mp 97 2099 4573
intro 19086
dne 19087
intro 19088
gen 19089
mp 19084 19085 19090
= 25 253
imp 19092 89
all 19093
imp 19094 89
spec 175 1 2099
spec 174 17 19096
imp 2264 669
spec 19098 1 2099
imp 902 18446
spec 175 17 2099
spec 19100 1 19101
mp 121 19102 2099
subst 1465 193 5 2237 19103
mp 1461 2099 19104
intro 19105
mp 596 19099 19106
mp 481 19097 19107
subst 2543 193 5 2237 19108
mp 19095 2099 19109
intro 19110
gen 19111
mp 196 2178 19112
intro 19113
dne 19114
mp 19077 2099 19115
intro 19116
spec 97 6 2099
subst 1978 0 1 2311 19118
mp 19077 2099 19119
intro 19120
mp 192 19117 19121
intro 19122
dne 19123
intro 19124
gen 19125
intro 19126
gen 19127
mp 19081 19091 19128
mp 207 19073 19129
intro 19130
= 193 0
imp 19132 89
= 6 193
imp 19134 89
all 19135
imp 19136 89
imp 19133 19137
imp 198 19138
all 19139
imp 1839 89
= 0 193
imp 19142 89
all 19143
imp 19144 89
imp 19141 19145
ind 198
mp 1839 2099 2339
intro 19148
dne 19149
intro 19150
mp 19146 19147 19151
= 193 193
spec 19135 1 2099
refl 193
law 19155
mp 19153 19154 19156
intro 19157
intro 19158
intro 19159
gen 19160
mp 19140 19152 19161
mp 199 19131 19162
intro 19163
mp 186 18976 2099
spec 110 1 2099
spec 109 5 19166
subst 1500 5 1 2099 2236
mp 1726 19167 19168
mp 204 19165 19169
mp 11590 11591 19170
intro 19171
intro 19172
gen 19173
gen 19174
mp 190 19164 19175
intro 19176
nz 1
law 19178
+ 5 193
= 19180 3357
+ 1 6
= 19182 3355
imp 19183 1969
+ 1 168
= 19185 13
= 168 5
imp 19186 19187
all 19188
spec 46 193 2099
spec 19189 0 19190
spec 19184 5 19191
+ 17 6
= 19193 1
= 1 6636
refl 3357
law 19196
subst 19195 3357 5 6640 19197
subst 15685 5 3357 19198 2099
+ 17 3721
= 19200 1
+ 17 216
= 19202 15694
spec 13477 51 13478
spec 19203 1 19204
subst 19201 14643 15682 15692 19205
= 19193 25
refl 19180
law 19208
subst 19207 193 216 3379 19209
subst 19194 14642 15682 19206 19210
subst 19194 15682 7 15704 19211
subst 19194 7 3357 19199 19212
mp 19181 19192 19213
mp 19132 19179 19214
mp 89 2099 19215
intro 19216
gen 19217
mp 179 2099 19218
intro 19219
dne 19220
intro 19221
gen 19222
mp 182 19177 19223
intro 19224
spec 17732 1 2099
= 6727 193
= 1 135
refl 25
law 19229
subst 19228 25 5 2099 19230
subst 1500 5 25 19231 2236
= 6727 1
+ 51 42
s 25
= 1 6728
= 6728 1
+ 42 51
+ 5 112
+ 19239 51
= 19240 1
+ 1 6604
spec 14644 17 14646
+ 1 6633
+ 5 3732
= 19245 8
refl 19244
law 19247
subst 19246 6633 6604 8748 19248
+ 19239 1
= 19250 13475
spec 22 17 13187
spec 19251 51 19252
subst 19241 19244 19242 19249 19253
subst 19241 19242 19234 19243 19254
s 42
= 1 19240
+ 42 0
s 19258
+ 19239 0
s 19260
= 19261 193
add0 42
law 19263
refl 19259
law 19265
subst 19262 19258 42 19264 19266
addS 42 0
law 19268
subst 19241 19259 19256 19267 19269
refl 19238
law 19271
subst 19257 19238 19256 19270 19272
= 6728 193
spec 6609 1 6610
refl 19235
law 19276
subst 19274 25 42 19275 19277
subst 19237 19256 19238 19273 19278
subst 19237 19238 19234 19255 19279
subst 19236 19235 19234 19280 19277
+ 3697 5
= 19282 1
+ 51 135
= 19284 216
refl 15694
law 19286
subst 19285 25 42 19275 19287
= 19025 8773
spec 15154 17 15155
spec 19289 1 19290
subst 19283 15694 19234 19288 19291
= 6727 13
refl 169
law 19294
subst 19293 168 6604 8761 19295
subst 19233 15693 19234 19292 19296
subst 19233 19234 19235 19281 19297
subst 19227 25 5 19232 19298
mp 170 19226 19299
intro 19300
mp 17734 2099 19301
intro 19302
gen 19303
mp 107 2099 19304
intro 19305
dne 19306
intro 19307
gen 19308
gen 19309
mp 176 19225 19310
intro 19311
spec 130 1 2099
+ 113 5
= 19314 18
= 8793 113
= 6570 112
imp 19316 19317
= 11075 8
= 11074 5
imp 19319 19320
all 19321
spec 40 113 2099
spec 19322 17 19323
spec 19318 5 19324
+ 6570 17
= 19326 1
+ 1 19239
+ 133 5
= 1 19329
= 19329 1
+ 8718 5
= 19332 1
+ 5 6608
spec 32 112 13493
+ 17 6570
= 19336 25
refl 13475
law 19338
subst 19337 113 6608 19009 19339
+ 8718 1
+ 17 128
= 19341 19342
spec 13145 112 13146
spec 19343 1 19344
subst 19333 13475 19334 19340 19345
subst 19333 19334 19328 19335 19346
= 19329 13
spec 3734 5 3735
refl 159
law 19350
subst 19348 135 19239 19349 19351
subst 19331 19250 19328 19347 19352
subst 19330 159 19328 19353 19351
+ 6608 5
+ 5 127
+ 19356 17
= 19357 1
+ 1 135
+ 5 133
= 19360 8
refl 19359
law 19362
subst 19361 135 19239 19349 19363
+ 19356 1
= 19365 8776
spec 22 112 13187
spec 19366 5 19367
subst 19358 19359 19328 19364 19368
= 19326 42
refl 19314
law 19371
subst 19370 113 6608 19009 19372
subst 19327 19355 19328 19369 19373
subst 19327 19328 159 19354 19374
subst 19327 159 18 2099 19375
mp 19315 19325 19376
mp 114 19313 19377
intro 19378
mp 132 2099 19379
intro 19380
gen 19381
mp 162 2099 19382
intro 19383
dne 19384
intro 19385
gen 19386
gen 19387
gen 19388
mp 167 19312 19389
intro 19390
= 3638 146
imp 19392 89
all 19393
imp 19394 89
= 3650 1263
imp 19396 89
all 19397
imp 19398 89
+ 1860 3556
+ 1263 19400
= 19401 146
spec 19397 19400 2099
+ 3549 64
+ 3496 19404
= 19405 1183
= 1 13033
refl 772
law 19408
subst 19407 772 127 2099 19409
subst 6844 127 772 19410 5562
* 13033 5
+ 3549 19412
+ 3496 19413
* 13033 1
= 19414 19415
= 1 6570
refl 113
law 19418
subst 19417 113 17 2099 19419
subst 312 17 113 19420 4585
= 19414 1
+ 1860 1039
+ 7414 19423
+ 64 19424
* 772 113
* 13033 6570
= 1 19427
= 19427 1
+ 5 232
* 19430 6608
+ 17 408
* 19432 19356
= 19433 1
+ 64 1860
+ 7414 1039
+ 19435 19436
+ 2018 3549
+ 1079 9973
+ 19438 19439
= 19440 1
+ 1860 19436
+ 64 19442
+ 3549 19439
+ 2018 19444
= 19445 6505
+ 3549 7397
+ 1079 3550
= 19447 19448
spec 16110 7414 16111
spec 19449 1039 19450
refl 19443
law 19452
subst 19446 19442 19424 19451 19453
+ 19438 1
+ 2018 3550
= 19455 19456
spec 13991 1860 13992
spec 19457 19436 19458
subst 19441 19443 19425 19454 19459
* 5 6608
* 232 6608
+ 19461 19462
* 17 19356
* 408 19356
+ 19464 19465
= 19466 1
+ 19435 19462
+ 19438 19465
= 19469 19455
= 19465 1
+ 6846 1263
+ 4698 3496
= 19473 1
+ 7414 1263
+ 1079 3496
= 19476 7397
spec 13704 112 13705
refl 19475
law 19479
subst 19477 1263 1039 19478 19480
+ 1 3496
= 19473 19482
refl 19472
law 19484
subst 19483 6846 7414 13706 19485
subst 19474 19475 19436 19481 19486
* 408 8
+ 4698 13703
= 19488 19489
* 811 8
+ 4725 16228
= 19491 19492
all 19493
spec 74 232 2099
spec 19494 1 19495
spec 19490 112 19496
subst 19471 19472 19436 19487 19497
refl 19468
law 19499
subst 19470 19462 19436 19498 19500
+ 1 19465
= 19466 19502
= 19464 1
+ 59 1860
+ 69 3549
= 19506 3551
refl 19505
law 19508
subst 19507 59 64 15194 19509
spec 13254 1 13255
spec 72 112 19511
subst 19504 19505 19435 19510 19512
refl 19463
law 19514
subst 19503 19461 19435 19513 19515
subst 19467 19468 19437 19501 19516
* 19432 1
+ 70 13703
= 19518 19519
* 135 1
+ 299 59
= 19521 19522
all 19523
spec 80 5 2099
spec 19524 232 19525
spec 19520 6608 19526
subst 19434 19463 19437 19517 19527
subst 19434 19437 19425 19460 19528
* 19430 113
* 19432 6570
= 19531 19518
refl 19530
law 19533
subst 19532 113 6608 19009 19534
* 1 6570
= 19427 19536
spec 13346 5 13347
refl 19426
law 19539
subst 19537 772 19430 19538 19540
subst 19429 19530 19431 19535 19541
subst 19429 19431 19425 19529 19542
subst 19428 19426 19425 19543 19540
+ 7414 1860
+ 64 19545
+ 1039 19546
+ 1079 3549
+ 2018 19548
+ 9973 19549
= 19550 1
+ 1039 19545
+ 64 19552
+ 9973 19548
+ 2018 19554
= 19555 6505
= 19554 1
+ 1039 1860
+ 7414 19558
+ 9973 3549
+ 1079 19560
= 19561 7397
+ 9973 1
+ 1 9973
= 19563 19564
spec 15 1039 2099
spec 19565 1860 19566
refl 19559
law 19568
subst 19562 19558 19423 19567 19569
+ 9973 7397
+ 1079 19563
= 19571 19572
+ 10000 8
+ 10000 1
+ 5 19575
= 19574 19576
all 19577
spec 34 1039 2099
spec 19578 7414 19579
spec 19573 1860 19580
subst 19557 19559 19424 19570 19581
refl 19553
law 19583
subst 19556 19552 19424 19582 19584
+ 9973 6505
+ 2018 19563
= 19586 19587
spec 19578 64 19579
spec 19588 19545 19589
subst 19551 19553 19425 19585 19590
* 772 1
+ 1860 19592
+ 1039 19593
+ 9973 19413
= 19595 19563
= 19413 1
+ 64 7414
+ 1860 19598
+ 2018 1079
+ 3549 19600
= 19601 1
+ 1860 7414
+ 64 19603
+ 3549 1079
+ 2018 19605
= 19606 6505
spec 3552 7414 3553
refl 19604
law 19609
subst 19607 19603 19545 19608 19610
+ 3549 6505
= 19612 19456
spec 16110 64 16111
spec 19613 7414 19614
subst 19602 19604 19546 19611 19615
= 19413 3550
= 19412 1
* 19430 1
* 19432 5
= 19620 1
+ 59 6846
+ 69 4698
= 19623 1
+ 64 6846
+ 2018 4698
= 19626 6505
refl 19625
law 19628
subst 19627 6846 7414 13706 19629
= 19623 13710
refl 19622
law 19632
subst 19631 59 64 15194 19633
subst 19624 19625 19598 19630 19634
spec 19520 1 19526
subst 19621 19622 19598 19635 19636
= 19412 64
refl 19592
law 19639
subst 19638 772 19430 19538 19640
subst 19618 19619 19598 19637 19641
refl 19593
law 19643
subst 19617 19592 19598 19642 19644
subst 19597 19599 19546 19616 19645
refl 19594
law 19647
subst 19596 19593 19546 19646 19648
+ 1 19413
= 19414 19650
+ 1263 19593
refl 19652
law 19653
subst 19651 1263 1039 19478 19654
subst 19422 19594 19547 19649 19655
subst 19422 19547 19425 19591 19656
subst 19422 19425 19426 19544 19657
subst 19416 113 17 19421 19658
subst 19406 772 127 19411 19659
mp 19402 19403 19660
intro 19661
mp 19399 2099 19662
intro 19663
gen 19664
mp 116 2099 19665
intro 19666
dne 19667
mp 19395 2099 19668
intro 19669
gen 19670
mp 131 2099 19671
intro 19672
dne 19673
intro 19674
intro 19675
gen 19676
gen 19677
gen 19678
gen 19679
mp 158 19391 19680
intro 19681
+ 6696 1
= 19683 133
imp 19684 89
all 19685
imp 19686 89
+ 1266 1
= 19688 6696
imp 19689 89
all 19690
imp 19691 89
+ 6696 8
= 19693 133
spec 19690 8 2099
+ 1266 18
= 19696 6608
+ 13033 1
= 19696 19698
= 19696 1
+ 5 8768
+ 1 19701
+ 772 113
+ 13033 6570
= 1 19704
= 19704 1
+ 19430 6608
+ 19432 19356
= 19708 1
+ 1 8768
+ 5 19710
spec 32 8768 13493
+ 232 6608
+ 5 19713
+ 408 19356
+ 17 19715
= 19716 25
= 19715 1
+ 1 6696
+ 5 1266
= 19720 8
spec 13346 112 13347
refl 19719
law 19723
subst 19721 6696 8768 19722 19724
+ 811 8
+ 5 3024
= 19726 19727
all 19728
spec 34 232 2099
spec 19729 1 19730
spec 8740 112 19731
subst 19718 19719 19710 19725 19732
refl 19714
law 19734
subst 19717 19713 19710 19733 19735
+ 19432 1
+ 17 2794
= 19737 19738
spec 13145 232 13146
spec 19739 6608 19740
subst 19709 19714 19711 19736 19741
subst 19709 19711 19702 19712 19742
+ 19430 113
+ 19432 6570
= 19745 19737
refl 19744
law 19747
subst 19746 113 6608 19009 19748
+ 1 6570
= 19704 19750
refl 19703
law 19752
subst 19751 772 19430 19538 19753
subst 19706 19744 19707 19749 19754
subst 19706 19707 19702 19743 19755
subst 19705 19703 19702 19756 19753
+ 8768 13
+ 127 408
+ 19759 13196
= 19760 1
+ 1 19430
+ 112 19762
+ 5 19432
+ 127 19764
= 19765 1
+ 112 19430
+ 1 19767
+ 127 19432
+ 5 19769
= 19770 8
+ 127 25
= 19772 19342
spec 13633 5 13634
spec 19773 232 19774
refl 19768
law 19776
subst 19771 19767 19701 19775 19777
spec 8777 19430 13641
subst 19766 19768 19702 19778 19779
+ 232 13
+ 112 19781
+ 408 13196
+ 127 19783
= 19784 128
= 19783 1
+ 1 772
+ 5 13033
= 19788 8
refl 19787
law 19790
subst 19789 772 19430 19538 19791
spec 8740 5 19731
subst 19786 19787 19762 19792 19793
refl 19782
law 19795
subst 19785 19781 19762 19794 19796
+ 19759 1
+ 127 2794
= 19798 19799
+ 772 1
= 19801 13630
all 19802
spec 23 112 2099
spec 19803 232 19804
spec 19800 13 19805
subst 19761 19782 19763 19797 19806
subst 19761 19763 19702 19780 19807
+ 8768 8
+ 19759 18
= 19810 19798
refl 19809
law 19812
subst 19811 8 13 13435 19813
+ 1 18
= 19696 19815
refl 19693
law 19817
subst 19816 6696 8768 19722 19818
subst 19700 19809 19758 19814 19819
subst 19700 19758 19702 19808 19820
subst 19700 19702 19703 19757 19821
subst 19699 113 17 19421 19822
subst 19697 772 127 19411 19823
mp 19694 19695 19824
intro 19825
mp 19692 2099 19826
intro 19827
gen 19828
mp 116 2099 19829
intro 19830
dne 19831
mp 19687 2099 19832
intro 19833
gen 19834
mp 131 2099 19835
intro 19836
dne 19837
intro 19838
intro 19839
gen 19840
gen 19841
gen 19842
gen 19843
mp 145 19682 19844
intro 19845
= 8775 17
spec 18094 8 2099
+ 232 18
= 19849 1
= 19849 13
= 1 11074
subst 19852 6570 112 2099 11200
refl 112
law 19854
subst 6789 112 6570 19853 19855
+ 1 19356
+ 11074 5
= 1 19858
= 19858 1
+ 11363 5
= 19861 1
+ 5 3733
spec 32 127 13493
+ 17 772
= 19865 25
spec 8729 1 8730
refl 8776
law 19868
subst 19866 128 3733 19867 19869
+ 11363 1
+ 17 1380
= 19871 19872
spec 13145 127 13146
spec 19873 1 19874
subst 19862 8776 19863 19870 19875
subst 19862 19863 19857 19864 19876
= 19858 13
spec 8729 5 8730
refl 8793
law 19880
subst 19878 6570 19356 19879 19881
subst 19860 19365 19857 19877 19882
subst 19859 8793 19857 19883 19881
+ 127 13
+ 232 13196
= 19886 1
+ 5 11074
= 19888 8
refl 19750
law 19890
subst 19889 6570 19356 19879 19891
spec 8741 1 8742
spec 13632 5 19893
subst 19887 19750 19857 19892 19894
= 19849 1380
refl 8775
law 19897
subst 19896 8 13 13435 19898
subst 19850 19885 19857 19895 19899
subst 19850 19857 8793 19884 19900
subst 19851 6570 112 19856 19901
subst 19850 113 17 19421 19902
mp 19847 19848 19903
intro 19904
mp 18096 2099 19905
intro 19906
gen 19907
mp 116 2099 19908
intro 19909
dne 19910
mp 6029 2099 19911
intro 19912
gen 19913
mp 116 2099 19914
intro 19915
dne 19916
intro 19917
intro 19918
gen 19919
gen 19920
gen 19921
mp 126 19846 19922
intro 19923
= 3357 1
spec 106 0 2099
= 6636 1
subst 19927 5 1 2099 6640
mp 19925 19926 19928
intro 19929
intro 19930
gen 19931
gen 19932
mp 111 19924 19933
intro 19934
= 3349 193
spec 100 51 2099
= 1 6
subst 19938 193 216 3379 19156
subst 3354 216 193 19939 3351
mp 19936 19937 19940
intro 19941
gen 19942
mp 103 19935 19943
intro 19944
spec 95 1 2099
mp 3 19946 6930
intro 19947
gen 19948
mp 98 19945 19949
intro 19950
= 3355 1
spec 90 0 2099
mp 19952 19953 3361
intro 19954
gen 19955
mp 93 19951 19956
intro 19957
* 69 193
* 5 193
* 17 19960
= 19959 19961
imp 84 19962
all 19963
* 59 0
* 5 18255
= 19965 19966
ind 84
* 69 0
= 19969 1
= 4496 70
= 1 4947
mul0 1
law 19973
refl 18255
law 19975
subst 19972 18255 0 19974 19976
refl 4947
law 19978
subst 19971 0 18255 19977 19979
= 1 4496
subst 19981 4947 0 4958 19979
subst 4561 4947 19966 19980 19982
mul0 59
law 19984
subst 19970 0 19966 19983 19985
mp 19967 19968 19986
* 654 6
= 19988 1
+ 82 69
* 654 5
+ 19991 654
= 19992 1
+ 83 69
+ 16334 654
= 19995 1
+ 59 5
* 17 19997
+ 69 17
* 112 19999
= 20000 299
= 1 1575
mulS 5 1
law 20003
refl 19960
law 20005
subst 20002 19960 19997 20004 20006
refl 19998
law 20008
subst 20001 19997 19960 20007 20009
= 1 20000
* 112 336
+ 16334 299
= 20012 20013
spec 5058 59 5059
spec 20014 5 20015
subst 20011 19998 19994 20016 20009
subst 19996 19998 19961 20010 20017
= 19992 6619
refl 19990
law 20020
subst 20019 82 83 2099 20021
subst 19993 19994 19961 20018 20022
mulS 69 1
law 20024
subst 19989 19990 19961 20023 20025
intro 20026
gen 20027
mp 19964 19987 20028
gen 20029
gen 20030
mp 87 19958 20031
intro 20032
* 6577 5
= 20034 1
* 1 18
* 5 6577
= 20037 1
+ 3334 64
+ 1860 2018
= 20040 1
+ 70 64
+ 148 2018
= 20043 1585
spec 66 1 2099
spec 65 5 20045
refl 20042
law 20047
subst 20044 64 59 20046 20048
= 20040 6497
spec 65 17 20045
refl 20039
law 20052
subst 20050 3334 70 20051 20053
subst 20041 20042 77 20049 20054
* 5 113
+ 1860 59
= 20056 20057
spec 73 17 13290
spec 20058 5 20059
subst 20038 20039 77 20055 20060
* 6577 1
* 1 6577
= 20062 20063
spec 66 18 2099
spec 20064 1 20065
subst 20035 20036 77 20061 20066
gen 20067
gen 20068
gen 20069
mp 81 20033 20070
intro 20071
* 17 19180
* 17 193
+ 69 20074
= 20073 20075
imp 72 20076
all 20077
* 5 3355
+ 59 4947
= 20079 20080
ind 72
* 17 3357
= 20083 1
= 69 1
+ 59 0
+ 69 0
= 20087 336
refl 20086
law 20089
subst 20088 0 4947 19982 20090
= 1 20087
add0 59
law 20093
subst 20092 20086 59 20094 20090
subst 20085 20086 20080 20091 20095
= 20083 70
refl 20079
law 20098
subst 20097 3355 1 3361 20099
subst 20084 59 20080 20096 20100
mp 20081 20082 20101
* 112 19193
= 20103 1
* 17 9
s 18
* 112 20106
= 20107 1
+ 68 17
* 112 18
+ 20110 112
= 20111 1
+ 71 17
+ 654 148
+ 20114 112
= 20115 1
+ 70 17
+ 69 20117
+ 148 112
+ 654 20119
= 20120 1524
* 112 6
= 1 20122
mulS 17 1
law 20124
refl 20074
law 20126
subst 20123 20074 20117 20125 20127
refl 20118
law 20129
subst 20121 20117 20074 20128 20130
+ 20114 1
+ 654 1585
= 20132 20133
+ 4660 1
+ 259 8
= 20135 20136
all 20137
spec 23 69 2099
spec 20138 70 20139
spec 20134 17 20140
subst 20116 20118 20075 20131 20141
= 20111 6608
refl 20109
law 20144
subst 20143 68 71 2099 20145
subst 20112 20113 20075 20142 20146
mulS 17 8
law 20148
subst 20108 20109 20075 20147 20149
= 20103 299
addS 5 1
law 20152
refl 20073
law 20154
subst 20151 19180 9 20153 20155
subst 20104 20105 20075 20150 20156
intro 20157
gen 20158
mp 20078 20102 20159
gen 20160
gen 20161
mp 75 20072 20162
intro 20163
= 19960 17181
imp 65 20165
all 20166
= 18255 48
ind 65
= 4947 1
= 1 6932
spec 49 1 2099
refl 48
law 20173
subst 20171 48 0 20172 20174
subst 20170 0 48 20175 19974
mp 20168 20169 20176
= 1575 1
= 19999 1
+ 64 5
* 6 17
= 1 20181
spec 62 1 2099
spec 61 5 20183
refl 17181
law 20185
subst 20182 17181 20180 20184 20186
= 19999 42
refl 19997
law 20189
subst 20188 59 64 2099 20190
subst 20179 20180 17181 20187 20191
subst 20178 19997 17181 20192 20004
intro 20193
gen 20194
mp 20167 20177 20195
gen 20196
mp 67 20164 20197
intro 20198
* 6 193
+ 19960 193
= 20200 20201
imp 61 20202
all 20203
+ 18255 0
= 17299 20205
ind 61
= 17303 1
= 1 4948
add0 18255
law 20210
refl 20205
law 20212
subst 20209 20205 18255 20211 20213
subst 4561 18255 20205 20214 19977
subst 20208 0 20205 20215 17307
mp 20206 20207 20216
* 168 6
= 20218 1
+ 15916 168
= 20220 1
+ 60 6
+ 69 5
+ 20223 168
= 20224 1
+ 60 5
s 20226
+ 20223 17
s 20228
= 20229 1
+ 19997 1
s 20231
+ 19999 5
s 20233
= 20234 1
+ 19997 193
+ 19999 6
= 20237 19182
refl 20236
law 20239
subst 20238 19997 19960 20007 20240
= 1 20237
addS 19997 1
law 20243
subst 20242 20236 20232 20244 20240
subst 20235 20236 20201 20241 20245
= 20229 193
+ 20223 1
+ 336 5
= 20248 20249
+ 742 1
+ 1524 5
= 20251 20252
all 20253
spec 29 59 2099
spec 20254 1 20255
spec 20250 5 20256
refl 20227
law 20258
subst 20247 20226 20231 20257 20259
subst 20230 20232 20201 20246 20260
addS 60 5
law 20262
subst 20225 20227 20201 20261 20263
= 20220 19185
subst 20265 58 60 2099 17427
subst 20221 20222 20201 20264 20266
mulS 6 1
law 20268
subst 20219 17425 20201 20267 20269
intro 20270
gen 20271
mp 20204 20217 20272
gen 20273
mp 63 20199 20274
intro 20275
* 51 193
= 20277 193
imp 56 20278
all 20279
* 51 0
= 20281 0
ind 56
mul0 51
law 20284
mp 20282 20283 20285
* 51 6
= 20287 1
+ 55 51
+ 393 51
= 20290 1
+ 55 0
s 20292
+ 393 0
s 20294
= 20295 1
subst 3371 55 1 2099 3374
= 20295 193
add0 55
law 20299
refl 20293
law 20301
subst 20298 20292 55 20300 20302
subst 20296 3338 193 20297 20303
addS 55 0
law 20305
subst 20291 20293 193 20304 20306
mulS 51 1
law 20308
subst 20288 20289 193 20307 20309
intro 20310
gen 20311
mp 20280 20286 20312
mp 57 20276 20313
intro 20314
= 13238 1
+ 18255 1
+ 4947 5
= 20318 1
= 20318 13
refl 20317
law 20321
subst 20320 18255 0 19974 20322
subst 20319 2 1 6930 20323
mulS 1 0
law 20325
subst 20316 20317 1 20324 20326
gen 20327
mp 54 20315 20328
intro 20329
* 0 193
= 20331 0
imp 49 20332
all 20333
* 0 0
= 20335 0
ind 49
mul0 0
law 20338
mp 20336 20337 20339
* 0 6
= 20341 1
+ 48 0
+ 6932 0
= 20344 1
add0 48
law 20346
subst 20345 48 0 2099 20347
mulS 0 1
law 20349
subst 20342 20343 0 20348 20350
intro 20351
gen 20352
mp 20334 20340 20353
mp 50 20330 20354
intro 20355
= 113 25
imp 20357 4658
= 128 8
imp 20359 6981
all 20360
spec 40 17 2099
spec 20361 5 20362
spec 20358 1 20363
= 135 1
= 19239 1
spec 14 5 3350
subst 20366 13 8 20367 2099
subst 20365 42 8 20368 19275
mp 36 20364 20369
intro 20370
gen 20371
gen 20372
gen 20373
mp 47 20356 20374
intro 20375
+ 17 193
= 20377 19180
imp 20378 37
imp 38 20379
all 20380
= 3357 3355
imp 20382 104
ind 38
subst 19927 3355 1 3361 2099
subst 276 3357 1 20385 19198
intro 20386
mp 20383 20384 20387
= 19235 9
inj 25 8
law 20390
+ 112 6
= 20392 1
subst 20393 19180 9 20153 2099
= 1 20392
addS 17 1
law 20396
refl 20377
law 20398
subst 20395 20377 19235 20397 20399
subst 19237 20377 9 20394 20400
mp 20389 20391 20401
mp 36 2099 20402
intro 20403
intro 20404
gen 20405
mp 20381 20388 20406
gen 20407
gen 20408
mp 41 20376 20409
intro 20410
+ 112 18
= 20412 1
+ 6577 5
= 20414 1
+ 13196 1
+ 17 112
+ 20417 1
= 20418 13908
spec 13145 17 13146
spec 20419 1 20420
= 20414 13
spec 6609 5 6610
refl 19
law 20424
subst 20422 18 13196 20423 20425
subst 20415 20416 31 20421 20426
= 1 20414
+ 6577 1
= 20429 13907
spec 8795 5 8796
spec 20430 1 20431
subst 20428 19 20 20432 20425
subst 20413 19 31 20427 20433
gen 20434
gen 20435
gen 20436
mp 35 20411 20437
intro 20438
+ 17 13
+ 135 17
= 1 20441
spec 8795 1 8796
spec 13144 5 20443
refl 26
law 20445
subst 20442 26 20440 20444 20446
= 20412 113
refl 20
law 20449
subst 20448 8 13 13435 20450
subst 20413 20440 26 20447 20451
subst 20415 20 26 20452 20432
gen 20453
gen 20454
gen 20455
mp 30 20439 20456
intro 20457
+ 18 193
+ 17 19180
= 20459 20460
imp 21 20461
all 20462
+ 8 0
+ 5 3355
= 20464 20465
ind 21
+ 18 0
= 20468 1
= 18 25
= 1 3357
refl 3355
law 20472
subst 20471 3355 1 3361 20473
refl 8
law 20475
subst 20470 1 3355 20474 20476
add0 8
law 20478
subst 20469 8 20465 20477 20479
mp 20466 20467 20480
+ 6577 6
= 20482 1
s 19
s 20414
= 20485 1
s 20
s 20412
= 20488 1
+ 17 9
+ 112 20106
= 20491 113
= 1 19193
subst 20493 19180 9 20153 19209
refl 20490
law 20495
subst 20492 9 19180 20494 20496
= 1 20491
addS 17 8
law 20499
subst 20498 20490 20487 20500 20496
subst 20489 20490 20460 20497 20501
= 20485 193
refl 20484
law 20504
subst 20503 19 20 2099 20505
subst 20486 20487 20460 20502 20506
addS 18 1
law 20508
subst 20483 20484 20460 20507 20509
intro 20510
gen 20511
mp 20463 20481 20512
gen 20513
gen 20514
mp 24 20458 20515
intro 20516
= 19180 15677
imp 14 20518
all 20519
= 3355 2
ind 14
+ 0 5
= 1 20523
refl 2
law 20525
subst 20524 2 1 6930 20526
subst 19925 1 2 20527 3361
mp 20521 20522 20528
= 20106 1
s 13
= 1 15680
spec 11 1 2099
spec 10 5 20533
subst 20532 15677 20531 20534 15710
= 20106 193
refl 9
law 20537
subst 20536 8 13 2099 20538
subst 20530 20531 15677 20535 20539
subst 19194 9 15677 20540 20153
intro 20541
gen 20542
mp 20520 20529 20543
gen 20544
mp 16 20517 20545
intro 20546
+ 6 193
s 19180
= 20548 20549
imp 10 20550
all 20551
+ 193 0
= 20553 3356
ind 10
+ 6 0
= 20556 1
subst 19134 1 3355 20474 19156
add0 193
law 20559
subst 20557 193 3356 20558 20560
mp 20554 20555 20561
+ 168 6
= 20563 1
s 7
s 15683
= 20566 1
s 9
s 20106
= 20569 193
refl 20568
law 20571
subst 20570 9 19180 20494 20572
= 20566 193
refl 20565
law 20575
subst 20574 7 9 2099 20576
subst 20567 20568 20549 20573 20577
addS 6 1
law 20579
subst 20564 20565 20549 20578 20580
intro 20581
gen 20582
mp 20552 20562 20583
gen 20584
mp 12 20547 20585
intro 20586
+ 0 193
= 20588 193
imp 3 20589
all 20590
= 4953 0
ind 3
mp 20592 20593 4955
+ 0 6
= 20595 1
s 2
s 20523
= 20598 193
refl 20597
law 20600
subst 20599 2 1 2099 20601
addS 0 1
law 20603
subst 20596 20597 193 20602 20604
intro 20605
gen 20606
mp 20591 20594 20607
mp 4 20587 20608"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 12
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 12
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 4
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 2
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 4
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 7
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 8
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 10
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 10
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 9
theorem result12 : part12.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part12.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 12 result1
    (link Peanis.Theory.pa target part1.rest 12 result2
    (link Peanis.Theory.pa target part2.rest 4 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 4 result7
    (link Peanis.Theory.pa target part7.rest 7 result8
    (link Peanis.Theory.pa target part8.rest 8 result9
    (link Peanis.Theory.pa target part9.rest 10 result10
    (link Peanis.Theory.pa target part10.rest 10 result11
    (link Peanis.Theory.pa target part11.rest 9 result12 bodyOk)))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((n0 = 0) → False) → ((∀ n2 : Nat, ((((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → (((((n0 = 0) → (n2 = 0)) → ((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * (Nat.succ (Nat.succ 0)))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n4 : Nat, (((n3 + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n0) + n4) = (n3 * (Nat.succ (Nat.succ 0)))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → (n2 = n1))) → (((∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n1) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * (Nat.succ (Nat.succ 0)))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n2) + n7) = (Nat.succ ((Nat.succ n1) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n2 = 0) → (n3 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n2) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n2) → False)) → False) → ((((n2 * n3) + n5) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n4 = n3)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n5 : Nat, (((((Nat.succ (Nat.succ 0)) * n5) + n4) = n3) → False)) → False) → False)) → False)) → False)) → False) → (n4 = (Nat.succ 0)))))))) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ n1) + n3) = n2) → False)) → False) → (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * (Nat.succ (Nat.succ 0)))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ n2) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n3 = 0) → (n4 = 0)) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n3) → False)) → False) → ((∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n3) → False)) → False) → ((((n3 * n4) + n6) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n5 = n4)) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n6 : Nat, (((((Nat.succ (Nat.succ 0)) * n6) + n5) = n4) → False)) → False) → False)) → False)) → False)) → False) → (n5 = 0))))))))) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((n0 = 0) → False) → ((∀ n2 : Nat, ((((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ 0))) → (n2 = 0)) ∧ (((n0 = 0) → (n2 = 0)) ∧ ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ (Nat.succ 0)))) → ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n0)) → (∃ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * (Nat.succ (Nat.succ 0)))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) ∧ ((∃ n4 : Nat, ((n3 + n4) = n0)) ∧ (∃ n4 : Nat, (((Nat.succ n0) + n4) = (n3 * (Nat.succ (Nat.succ 0)))))))))))) → (n2 = n1))) → ((∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n1)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * (Nat.succ (Nat.succ 0)))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n2) + n7) = (Nat.succ ((Nat.succ n1) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n2)))))))) → ((((n2 = 0) → (n3 = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n2)) → (∃ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n2)) ∧ (((n2 * n3) + n5) = n0))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n4 = n3)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0)))) → ((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n5 : Nat, ((((Nat.succ (Nat.succ 0)) * n5) + n4) = n3))))) → (n4 = (Nat.succ 0)))))))) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ n1) + n3) = n2)) → (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n2)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * (Nat.succ (Nat.succ 0)))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ n2) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n3)))))))) → ((((n3 = 0) → (n4 = 0)) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n3)) → (∃ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n3)) ∧ (((n3 * n4) + n6) = n0))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n5 = n4)) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ (Nat.succ 0)))) → ((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n6 : Nat, ((((Nat.succ (Nat.succ 0)) * n6) + n5) = n4))))) → (n5 = 0)))))))))))))) :=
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
